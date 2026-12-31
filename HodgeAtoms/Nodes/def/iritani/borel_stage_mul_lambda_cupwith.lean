module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
public import HodgeAtoms.Nodes.def.iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin.api

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- In the ordinary cohomology ring of a finite Borel stage, multiplying by the pullback of the
weight-one Chern class is the same as cupping on the right with that class. -/
theorem borelStage_mul_lambda_cupWith
    (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z] (s p : ℕ)
    (x : (borelApproximation Z s).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) p) :
    let lamB : (borelApproximation Z s).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (finiteModelProjectiveProjection Z s)) 2).hom (weightOneChernClass s)
    (DirectSum.of (borelStageFamily Z s) p x *
        DirectSum.of (borelStageFamily Z s) 2 lamB) =
      DirectSum.of (borelStageFamily Z s) (p + 2)
        (borelStageCupWith Z s lamB p x) := by
  intro lamB
  classical
  have hρ : (ρ_ (ModuleCat.of ℂ ℂ)).hom = (λ_ (ModuleCat.of ℂ ℂ)).hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [ModuleCat.MonoidalCategory.rightUnitor_hom_apply,
        ModuleCat.MonoidalCategory.leftUnitor_hom_apply, smul_eq_mul, smul_eq_mul,
        mul_comm]
    | add x y hx hy => simp [hx, hy]
  have hμ : (β_ (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ)).hom ≫
      (λ_ (ModuleCat.of ℂ ℂ)).hom = (λ_ (ModuleCat.of ℂ ℂ)).hom := by
    change (β_ (𝟙_ (ModuleCat.{0} ℂ)) (𝟙_ (ModuleCat.{0} ℂ))).hom ≫
        (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom = (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom
    rw [braiding_tensorUnit_left, Category.assoc, unitors_equal, Iso.inv_hom_id,
      Category.comp_id]
  have hlamunit : (λ_ (ModuleCat.of ℂ ℂ)).inv =
      (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv := rfl
  rw [(HodgeAtoms.singularCohomologyCupAlgebra (borelApproximation Z s) ℂ).1 p 2 x lamB]
  apply congrArg (DirectSum.of (borelStageFamily Z s) (p + 2))
  rw [borelStageCupWith_apply, hρ, ← hlamunit]

end HodgeAtoms
