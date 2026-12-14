use anyhow::{Result, anyhow};
use hugr_core::Node;
use hugr_core::ops::ExtensionOp;
use hugr_core::ops::{Value, constant::CustomConst};
use hugr_core::std_extensions::arithmetic::float_ops::FloatOps;
use hugr_core::{
    HugrView,
    std_extensions::arithmetic::float_types::{self, ConstF64},
};
use inkwell::{
    types::{BasicType, FloatType},
    values::{BasicValue, BasicValueEnum},
};

use crate::emit::ops::{emit_custom_binary_op, emit_custom_unary_op};
use crate::emit::{EmitOpArgs, func::EmitFuncContext};
use crate::emit::{emit_value, get_intrinsic};

use crate::custom::CodegenExtsBuilder;

/// Emit a float comparison operation.
fn emit_fcmp<'c, H: HugrView<Node = Node>>(
    context: &mut EmitFuncContext<'c, '_, H>,
    args: EmitOpArgs<'c, '_, ExtensionOp, H>,
    pred: inkwell::FloatPredicate,
) -> Result<()> {
    let true_val = emit_value(context, &Value::true_val())?;
    let false_val = emit_value(context, &Value::false_val())?;

    emit_custom_binary_op(context, args, |ctx, (lhs, rhs), _| {
        // get result as an i1
        let r = ctx.builder().build_float_compare(
            pred,
            lhs.into_float_value(),
            rhs.into_float_value(),
            "",
        )?;
        // convert to whatever bool_t is
        Ok(vec![
            ctx.builder().build_select(r, true_val, false_val, "")?,
        ])
    })
}

fn emit_float_op<'c, H: HugrView<Node = Node>>(
    context: &mut EmitFuncContext<'c, '_, H>,
    args: EmitOpArgs<'c, '_, ExtensionOp, H>,
    op: FloatOps,
) -> Result<()> {
    // Match WebAssembly: comparisons with NaN are false, except for inequality.
    #[allow(clippy::wildcard_in_or_patterns)]
    match op {
        FloatOps::feq => emit_fcmp(context, args, inkwell::FloatPredicate::OEQ),
        FloatOps::fne => emit_fcmp(context, args, inkwell::FloatPredicate::UNE),
        FloatOps::flt => emit_fcmp(context, args, inkwell::FloatPredicate::OLT),
        FloatOps::fgt => emit_fcmp(context, args, inkwell::FloatPredicate::OGT),
        FloatOps::fle => emit_fcmp(context, args, inkwell::FloatPredicate::OLE),
        FloatOps::fge => emit_fcmp(context, args, inkwell::FloatPredicate::OGE),
        FloatOps::fadd => emit_custom_binary_op(context, args, |ctx, (lhs, rhs), _| {
            Ok(vec![
                ctx.builder()
                    .build_float_add(lhs.into_float_value(), rhs.into_float_value(), "")?
                    .as_basic_value_enum(),
            ])
        }),
        FloatOps::fsub => emit_custom_binary_op(context, args, |ctx, (lhs, rhs), _| {
            Ok(vec![
                ctx.builder()
                    .build_float_sub(lhs.into_float_value(), rhs.into_float_value(), "")?
                    .as_basic_value_enum(),
            ])
        }),
        FloatOps::fneg => emit_custom_unary_op(context, args, |ctx, v, _| {
            Ok(vec![
                ctx.builder()
                    .build_float_neg(v.into_float_value(), "")?
                    .as_basic_value_enum(),
            ])
        }),
        FloatOps::fmul => emit_custom_binary_op(context, args, |ctx, (lhs, rhs), _| {
            Ok(vec![
                ctx.builder()
                    .build_float_mul(lhs.into_float_value(), rhs.into_float_value(), "")?
                    .as_basic_value_enum(),
            ])
        }),
        FloatOps::fdiv => emit_custom_binary_op(context, args, |ctx, (lhs, rhs), _| {
            Ok(vec![
                ctx.builder()
                    .build_float_div(lhs.into_float_value(), rhs.into_float_value(), "")?
                    .as_basic_value_enum(),
            ])
        }),
        FloatOps::fpow => emit_custom_binary_op(context, args, |ctx, (lhs, rhs), _| {
            let float_ty = ctx.iw_context().f64_type().as_basic_type_enum();
            let func = get_intrinsic(ctx.get_current_module(), "llvm.pow.f64", [float_ty])?;
            Ok(vec![
                ctx.builder()
                    .build_call(func, &[lhs.into(), rhs.into()], "")?
                    .try_as_basic_value()
                    .unwrap_basic()
                    .as_basic_value_enum(),
            ])
        }),
        FloatOps::fabs
        | FloatOps::ffloor
        | FloatOps::fceil
        | FloatOps::fround
        | FloatOps::froundeven => emit_custom_unary_op(context, args, |ctx, v, _| {
            let name = match op {
                FloatOps::fabs => "llvm.fabs.f64",
                FloatOps::ffloor => "llvm.floor.f64",
                FloatOps::fceil => "llvm.ceil.f64",
                FloatOps::fround => "llvm.round.f64",
                FloatOps::froundeven => "llvm.roundeven.f64",
                _ => unreachable!(),
            };
            let float_ty = ctx.iw_context().f64_type().as_basic_type_enum();
            let func = get_intrinsic(ctx.get_current_module(), name, [float_ty])?;
            Ok(vec![
                ctx.builder()
                    .build_call(func, &[v.into()], "")?
                    .try_as_basic_value()
                    .unwrap_basic()
                    .as_basic_value_enum(),
            ])
        }),
        // Missing ops.
        FloatOps::fmax | FloatOps::fmin | FloatOps::ftostring | _ => {
            let name: &str = op.into();
            Err(anyhow!("FloatOpEmitter: unimplemented op: {name}"))
        }
    }
}

fn emit_constf64<'c, H: HugrView<Node = Node>>(
    context: &mut EmitFuncContext<'c, '_, H>,
    k: &ConstF64,
) -> Result<BasicValueEnum<'c>> {
    let ty: FloatType = context.llvm_type(&k.get_type())?.try_into().unwrap();
    Ok(ty.const_float(k.value()).as_basic_value_enum())
}

pub fn add_float_extensions<'a, H: HugrView<Node = Node> + 'a>(
    cem: CodegenExtsBuilder<'a, H>,
) -> CodegenExtsBuilder<'a, H> {
    cem.custom_type(
        (
            float_types::EXTENSION_ID,
            float_types::FLOAT_TYPE_ID.clone(),
        ),
        |ts, _custom_type| Ok(ts.iw_context().f64_type().as_basic_type_enum()),
    )
    .custom_const(emit_constf64)
    .simple_extension_op::<FloatOps>(emit_float_op)
}

impl<'a, H: HugrView<Node = Node> + 'a> CodegenExtsBuilder<'a, H> {
    #[must_use]
    pub fn add_float_extensions(self) -> Self {
        add_float_extensions(self)
    }
}

#[cfg(test)]
mod test {
    use hugr_core::Hugr;
    use hugr_core::builder::DataflowHugr;
    use hugr_core::extension::SignatureFunc;
    use hugr_core::extension::prelude::bool_t;
    use hugr_core::extension::simple_op::MakeOpDef;
    use hugr_core::std_extensions::STD_REG;
    use hugr_core::std_extensions::arithmetic::float_ops::FloatOps;
    use hugr_core::std_extensions::arithmetic::{conversions, int_types::ConstInt};
    use hugr_core::types::TypeRow;
    use hugr_core::{
        builder::Dataflow,
        std_extensions::arithmetic::float_types::{ConstF64, float64_type},
    };
    use itertools::Itertools;
    use rstest::rstest;
    use std::fmt::Debug;

    use super::add_float_extensions;
    use crate::{
        check_emission,
        emit::test::SimpleHugrConfig,
        test::{TestContext, exec_ctx, llvm_ctx},
    };

    fn test_float_op(op: FloatOps) -> Hugr {
        let SignatureFunc::PolyFuncType(poly_sig) = op.signature() else {
            panic!("Expected PolyFuncType");
        };
        let sig = poly_sig.body();
        let inp: TypeRow = sig.input.clone().try_into().unwrap();
        let out: TypeRow = sig.output.clone().try_into().unwrap();

        SimpleHugrConfig::new()
            .with_ins(inp)
            .with_outs(out)
            .with_extensions(STD_REG.to_owned())
            .finish(|mut builder| {
                let outputs = builder
                    .add_dataflow_op(op, builder.input_wires())
                    .unwrap()
                    .outputs();
                builder.finish_hugr_with_outputs(outputs).unwrap()
            })
    }

    #[rstest]
    fn const_float(mut llvm_ctx: TestContext) {
        llvm_ctx.add_extensions(add_float_extensions);
        let mut hugr = SimpleHugrConfig::new()
            .with_outs([float64_type()])
            .with_extensions(STD_REG.to_owned())
            .finish(|mut builder| {
                let c = builder.add_load_value(ConstF64::new(3.12));
                builder.finish_hugr_with_outputs([c]).unwrap()
            });
        check_emission!(hugr, llvm_ctx);
    }

    #[rstest]
    #[case::feq(FloatOps::feq)]
    #[case::fne(FloatOps::fne)]
    #[case::flt(FloatOps::flt)]
    #[case::fgt(FloatOps::fgt)]
    #[case::fle(FloatOps::fle)]
    #[case::fge(FloatOps::fge)]
    #[case::fadd(FloatOps::fadd)]
    #[case::fsub(FloatOps::fsub)]
    #[case::fneg(FloatOps::fneg)]
    #[case::fmul(FloatOps::fmul)]
    #[case::fdiv(FloatOps::fdiv)]
    #[case::fpow(FloatOps::fpow)]
    #[case::fabs(FloatOps::fabs)]
    #[case::ffloor(FloatOps::ffloor)]
    #[case::fceil(FloatOps::fceil)]
    #[case::fround(FloatOps::fround)]
    #[case::froundeven(FloatOps::froundeven)]
    fn float_operations(mut llvm_ctx: TestContext, #[case] op: FloatOps) {
        let name: &str = op.into();
        let mut hugr = test_float_op(op);
        llvm_ctx.add_extensions(add_float_extensions);
        check_emission!(name, hugr, llvm_ctx);
    }

    #[rstest]
    #[case::nan_lhs(f64::NAN, 1.0, true)]
    #[case::nan_rhs(1.0, f64::NAN, true)]
    #[case::nan_both(f64::NAN, f64::NAN, true)]
    #[case::signaling_nan_lhs(f64::from_bits(0x7ff0_0000_0000_0001), 1.0, true)]
    #[case::signaling_nan_rhs(1.0, f64::from_bits(0x7ff0_0000_0000_0001), true)]
    #[case::signed_zeros(-0.0, 0.0, false)]
    fn fne_special_values(
        mut exec_ctx: TestContext,
        #[case] lhs: f64,
        #[case] rhs: f64,
        #[case] expected: bool,
    ) {
        let hugr = SimpleHugrConfig::new()
            .with_outs([bool_t()])
            .with_extensions(STD_REG.to_owned())
            .finish(|mut builder| {
                // Non-finite floats cannot be represented by ConstF64.
                let inputs = [lhs, rhs].map(|f| {
                    let bits = builder.add_load_value(ConstInt::new_u(6, f.to_bits()).unwrap());
                    let cast = conversions::EXTENSION
                        .instantiate_extension_op("bytecast_int64_to_float64", [])
                        .unwrap();
                    builder.add_dataflow_op(cast, [bits]).unwrap().out_wire(0)
                });
                let result = builder.add_dataflow_op(FloatOps::fne, inputs).unwrap();
                builder.finish_hugr_with_outputs(result.outputs()).unwrap()
            });
        exec_ctx.add_extensions(|builder| {
            builder
                .add_float_extensions()
                .add_conversion_extensions()
                .add_default_int_extensions()
                .add_default_prelude_extensions()
        });
        assert_eq!(expected, exec_ctx.exec_hugr::<bool>(hugr, "main"));
    }

    #[rstest]
    #[case::feq_true(FloatOps::feq, &[0.1, 0.1], true)]
    #[case::feq_false(FloatOps::feq, &[0.1, 0.2], false)]
    #[case::fne_true(FloatOps::fne, &[0.1, 0.2], true)]
    #[case::fne_false(FloatOps::fne, &[0.1, 0.1], false)]
    #[case::flt_true(FloatOps::flt, &[0.1, 0.2], true)]
    #[case::flt_false(FloatOps::flt, &[0.1, 0.1], false)]
    #[case::fgt_true(FloatOps::fgt, &[0.2, 0.1], true)]
    #[case::fgt_false(FloatOps::fgt, &[0.1, 0.1], false)]
    #[case::fle_true(FloatOps::fle, &[0.1, 0.1], true)]
    #[case::fle_false(FloatOps::fle, &[0.2, 0.1], false)]
    #[case::fge_true(FloatOps::fge, &[0.1, 0.1], true)]
    #[case::fge_false(FloatOps::fge, &[0.1, 0.2], false)]
    #[case::fadd(FloatOps::fadd, &[0.1, 0.2], 0.30000000000000004)]
    #[case::fsub(FloatOps::fsub, &[1., 2.], -1.)]
    #[case::fneg(FloatOps::fneg, &[42.42], -42.42)]
    #[case::fmul(FloatOps::fmul, &[2., 3.], 6.)]
    #[case::fdiv(FloatOps::fdiv, &[7., 2.], 3.5)]
    #[case::fpow(FloatOps::fpow, &[0.5, 3.], 0.125)]
    #[case::fabs_positive(FloatOps::fabs, &[42.42], 42.42)]
    #[case::fabs_negative(FloatOps::fabs, &[-42.42], 42.42)]
    #[case::fabs_zero(FloatOps::fabs, &[0.], 0.)]
    #[case::ffloor_positive(FloatOps::ffloor, &[42.42], 42.)]
    #[case::ffloor_negative(FloatOps::ffloor, &[-42.42], -43.)]
    #[case::ffloor_integer(FloatOps::ffloor, &[42.], 42.)]
    #[case::fceil_positive(FloatOps::fceil, &[42.42], 43.)]
    #[case::fceil_negative(FloatOps::fceil, &[-42.42], -42.)]
    #[case::fceil_integer(FloatOps::fceil, &[42.], 42.)]
    #[case::fround(FloatOps::fround, &[42.42], 42.)]
    #[case::froundeven_tie_down(FloatOps::froundeven, &[42.5], 42.)]
    #[case::froundeven_tie_up(FloatOps::froundeven, &[43.5], 44.)]
    #[case::froundeven_tie_down_neg(FloatOps::froundeven, &[-43.5], -44.)]
    #[case::froundeven_tie_up_neg(FloatOps::froundeven, &[-42.5], -42.)]
    fn float_operations_exec_f64<T: PartialEq + Debug>(
        mut exec_ctx: TestContext,
        #[case] op: FloatOps,
        #[case] inputs: &[f64],
        #[case] expected: T,
    ) {
        let SignatureFunc::PolyFuncType(poly_sig) = op.signature() else {
            panic!("Expected PolyFuncType");
        };
        let out: TypeRow = poly_sig.body().output.clone().try_into().unwrap();

        let hugr = SimpleHugrConfig::new()
            .with_outs(out)
            .with_extensions(STD_REG.to_owned())
            .finish(|mut builder| {
                let inp = inputs
                    .iter()
                    .map(|&f| builder.add_load_value(ConstF64::new(f)))
                    .collect_vec();
                let outputs = builder.add_dataflow_op(op, inp).unwrap().outputs();
                builder.finish_hugr_with_outputs(outputs).unwrap()
            });
        exec_ctx.add_extensions(add_float_extensions);
        assert_eq!(expected, exec_ctx.exec_hugr::<T>(hugr, "main"))
    }
}
