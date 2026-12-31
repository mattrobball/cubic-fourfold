module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import Mathlib.Topology.VectorBundle.Constructions
import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.borel_trivial_weight_one_euler_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.weight_class_eq_topological
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.complex_integral_class_ulift_coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.«kernel_torsion_evaluation_chern_comparison.integralLineFirstChernClass_spanModel_eq_eulerClass_choose»
import HodgeAtoms.Nodes.Concepts.line_euler_coeff_change
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api

public noncomputable section

namespace HodgeAtoms

open CategoryTheory Bundle

set_option quotPrecheck false

/-- The weight-one class on `ℂℙ²` is minus the complex Euler class of the chosen
complex-orientation Thom class of the weight-one line bundle. -/
private theorem weightOneChernClass_two_eq_neg_eulerClass :
    weightOneChernClass 2 =
      -(Complex.finrank_real_complex ▸
        (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
          (underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) (weightOneLineBundle 2)).Fiber
          (Module.finrank ℝ ℂ)).hom
          (Classical.choose (complexCoeffOrientationThomClass_exists_unique
            (weightOneLineBundle 2)).exists) :
        (TopCat.of (TauCeti.ComplexProjectiveSpace 2)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) := by
  refine (weightOneChernClass_eq_neg_topological 2).trans (congrArg Neg.neg ?_)
  rw [integralLineFirstChernClass_eq, complexIntegralClass_inv_cochainModelComparison_uliftEquiv]
  refine ((complexEulerClass_eq_singularCoefficientChange_lineFirstChernClass
    (weightOneLineBundle 2).Fiber).symm.trans
      (eulerClass_choose_pointIndexedCore_eq_public (weightOneLineBundle 2))).trans ?_
  apply eq_of_heq
  iterate 2 (first | refine HEq.trans (eqRec_heq_self _ _) ?_ | skip)
  refine HEq.symm ?_
  iterate 2 (first | refine HEq.trans (eqRec_heq_self _ _) ?_ | skip)
  exact HEq.rfl

/-- The equivariant first Chern class of the trivial line bundle with the weight-one
lift is the stage-two parameter: the pullback of the weight-one Chern class along
the finite model projective projection. -/
@[blueprint "trivial_weight_one_equivariant_chern_lambda"]
theorem trivialWeightOneEquivariantChernLambda
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y) :
    ∃ (hρ_one : ∀ (y : Y) (v : ℂ),
        (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
          TotalSpace ℂ (fun _ : Y => ℂ)) = ⟨y, v⟩)
      (hρ_mul : ∀ (s t : ℂˣ) (y : Y) (v : ℂ),
        (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
          TotalSpace ℂ (fun _ : Y => ℂ)) =
          ⟨s • t • y, (s : ℂ) • ContinuousLinearMap.id ℂ ℂ
            ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ v)⟩)
      (hρ_cont : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : Y => ℂ) =>
        (⟨q.1 • q.2.1, (q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
          TotalSpace ℂ (fun _ : Y => ℂ)))),
      equivariantFirstChernClass Y (fun _ : Y => ℂ)
          (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) hρ_one hρ_mul hρ_cont =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (finiteModelProjectiveProjection Y 2)) 2).hom
          (weightOneChernClass 2) := by
  have hone : ∀ (y : Y) (v : ℂ),
      (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
        TotalSpace ℂ (fun _ : Y => ℂ)) = ⟨y, v⟩ := by
    refine fun y v => TotalSpace.ext_iff.2 ⟨one_smul ℂˣ y, heq_of_eq ?_⟩
    simp
  have hmul : ∀ (s t : ℂˣ) (y : Y) (v : ℂ),
      (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
        TotalSpace ℂ (fun _ : Y => ℂ)) =
        ⟨s • t • y, (s : ℂ) • ContinuousLinearMap.id ℂ ℂ
          ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ v)⟩ := by
    refine fun s t y v => TotalSpace.ext_iff.2 ⟨mul_smul s t y, heq_of_eq ?_⟩
    simp only [ContinuousLinearMap.id_apply, Units.val_mul, mul_smul]
  have hcts : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : Y => ℂ) =>
      (⟨q.1 • q.2.1, (q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
        TotalSpace ℂ (fun _ : Y => ℂ))) := by
    have hproj : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : Y => ℂ) => q.2.1) :=
      (FiberBundle.continuous_proj ℂ (fun _ : Y => ℂ)).comp continuous_snd
    have hsnd : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : Y => ℂ) => q.2.2) :=
      continuous_snd.comp ((Bundle.Trivial.homeomorphProd Y ℂ).continuous.comp continuous_snd)
    have hval : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : Y => ℂ) => (q.1 : ℂ)) := by
      fun_prop
    have hcont : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : Y => ℂ) =>
        (q.1 • q.2.1, (q.1 : ℂ) * q.2.2)) :=
      (continuous_fst.smul hproj).prodMk (hval.mul hsnd)
    exact (Bundle.Trivial.homeomorphProd Y ℂ).symm.continuous.comp hcont
  refine ⟨hone, hmul, hcts, ?_⟩
  refine (equivariantFirstChernClass_eq_neg_eulerClass_choose Y (fun _ : Y => ℂ)
    (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) hone hmul hcts).trans ?_
  rw [weightOneChernClass_two_eq_neg_eulerClass]
  refine Eq.trans (congrArg Neg.neg ?_) (map_neg _ _).symm
  have hpull := borelTrivialWeightOneEuler_eq_pullback (Y := Y) hone hmul hcts
  refine Eq.trans ?_ (hpull.trans ?_)
  · apply eq_of_heq
    iterate 2 (first | refine HEq.trans (eqRec_heq_self _ _) ?_ | skip)
    refine HEq.symm ?_
    iterate 2 (first | refine HEq.trans (eqRec_heq_self _ _) ?_ | skip)
    exact HEq.rfl
  · refine congrArg _ ?_
    apply eq_of_heq
    iterate 2 (first | refine HEq.trans (eqRec_heq_self _ _) ?_ | skip)
    refine HEq.symm ?_
    iterate 2 (first | refine HEq.trans (eqRec_heq_self _ _) ?_ | skip)
    exact HEq.rfl

end HodgeAtoms
