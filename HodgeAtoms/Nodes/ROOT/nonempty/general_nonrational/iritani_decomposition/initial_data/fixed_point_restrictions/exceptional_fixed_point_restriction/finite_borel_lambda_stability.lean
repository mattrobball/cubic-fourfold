module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection.api
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_stability

public noncomputable section

namespace HodgeAtoms

open CategoryTheory

set_option quotPrecheck false

/-- The stage-two weight-one class pulled back along the finite model projective
projection, transported to any stage `k >= 2` by Borel stability, is the pullback of the
stage-`k` weight-one class. -/
@[blueprint "finite_borel_lambda_stability"]
theorem finiteBorelLambdaStability {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (k : ℕ) (hk : 2 ≤ k) :
    (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y 2 k hk).symm
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (finiteModelProjectiveProjection Y 2)) 2).hom
          (weightOneChernClass 2)) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (finiteModelProjectiveProjection Y k)) 2).hom
        (weightOneChernClass k) := by
  let lamOf : ∀ n : ℕ, (borelApproximation Y n).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) 2 := fun n =>
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom (finiteModelProjectiveProjection Y n)) 2).hom (weightOneChernClass n)
  have hinc_proj_succ : ∀ n : ℕ,
      finiteModelInclusion Y n (n + 1) (Nat.le_succ n) ≫
          TopCat.ofHom (finiteModelProjectiveProjection Y (n + 1)) =
        TopCat.ofHom (finiteModelProjectiveProjection Y n) ≫
          TopCat.ofHom (TauCeti.ComplexProjectiveSpace.inclusion n) := by
    intro n
    ext x
    obtain ⟨⟨e, y⟩, rfl⟩ := Quotient.exists_rep x
    exact finiteModelProjectiveProjection_inclusion_mk n e y
  have hlam_pull : ∀ (a b : ℕ) (hab : a ≤ b),
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (finiteModelInclusion Y a b hab) 2).hom (lamOf b) = lamOf a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base =>
      rw [finiteModelInclusion_self]
      simp only [TopCat.singularCohomologyMap_id]
      rfl
    | succ c hac ih =>
      rw [← finiteModelInclusion_trans Y hac (Nat.le_succ c), TopCat.singularCohomologyMap_comp]
      change (TopCat.singularCohomologyMap (finiteModelInclusion Y a c hac) 2).hom
        ((TopCat.singularCohomologyMap (finiteModelInclusion Y c (c + 1) (Nat.le_succ c)) 2).hom
          (lamOf (c + 1))) = lamOf a
      have hstep : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Y c (c + 1) (Nat.le_succ c)) 2).hom
          (lamOf (c + 1)) = lamOf c := by
        dsimp only [lamOf]
        change ((TopCat.singularCohomologyMap (TopCat.ofHom (finiteModelProjectiveProjection Y (c + 1))) 2 ≫
          TopCat.singularCohomologyMap (finiteModelInclusion Y c (c + 1) (Nat.le_succ c)) 2)).hom
          (weightOneChernClass (c + 1)) = _
        rw [← TopCat.singularCohomologyMap_comp]
        have hps := hinc_proj_succ c
        change (TopCat.singularCohomologyMap
          (finiteModelInclusion Y c (c + 1) (Nat.le_succ c) ≫
            TopCat.ofHom (finiteModelProjectiveProjection Y (c + 1))) 2).hom
          (weightOneChernClass (c + 1)) = _
        rw [hps, TopCat.singularCohomologyMap_comp]
        change (TopCat.singularCohomologyMap (TopCat.ofHom (finiteModelProjectiveProjection Y c)) 2).hom
          ((TopCat.singularCohomologyMap (TopCat.ofHom (TauCeti.ComplexProjectiveSpace.inclusion c)) 2).hom
            (weightOneChernClass (c + 1))) = _
        rw [weightOneChernClass_pullback_succ c]
      rw [hstep]
      exact ih
  apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y 2 k hk).injective
  refine ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y 2 k hk).apply_symm_apply _).trans ?_
  exact (hlam_pull 2 k hk).symm.trans
    (borelStabilityEquiv_apply ℂ (ModuleCat.of ℂ ℂ) Y 2 k hk (lamOf k)).symm

end HodgeAtoms
