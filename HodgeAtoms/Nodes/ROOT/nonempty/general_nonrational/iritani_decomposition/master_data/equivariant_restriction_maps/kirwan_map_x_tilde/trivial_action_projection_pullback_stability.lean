module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_cohomology_stability
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection.api

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

set_option quotPrecheck false

local notation "pull" => fun {A B : TopCat} (f : A ⟶ B) (q : ℕ) =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) f q).hom

/-- If an equivariant map `f` from a trivial-action space `Y0` into a `ℂˣ`-space `Y`
sends a degree-`m` Borel class to a finite-model projection pullback at stage `m`,
the same holds for the inverse stability lift of that class at every stage `s ≥ m`. -/
@[blueprint "trivial_action_projection_pullback_stability"]
theorem trivialActionProjectionPullbackStability
    {Y Y0 : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Y0] [MulAction ℂˣ Y0] [ContinuousSMul ℂˣ Y0]
    (f : C(Y0, Y)) (hf : ∀ (t : ℂˣ) (y : Y0), f (t • y) = t • f y)
    (htriv0 : ∀ (t : ℂˣ) (y : Y0), t • y = y)
    (m s : ℕ) (hms : m ≤ s)
    (a : borelCohomology (ModuleCat.of ℂ ℂ) Y m)
    (α : (TopCat.of Y0).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m)
    (hstage : pull (borelApproximationMap f hf m) m a =
        pull (finiteModelProjection Y0 htriv0 m) m α) :
    pull (borelApproximationMap f hf s) m
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y m s hms).symm a) =
      pull (finiteModelProjection Y0 htriv0 s) m α := by
  apply (finiteBorelCohomologyStability Y0 m s m hms (by omega)).injective
  have hincl : finiteModelInclusion Y0 m s hms ≫ borelApproximationMap f hf s =
      borelApproximationMap f hf m ≫ finiteModelInclusion Y m s hms := by
    ext x
    refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
    change borelApproximationMap f hf s
        (finiteModelInclusion Y0 m s hms (TauCeti.BalancedProduct.mk ℂˣ e y)) =
      finiteModelInclusion Y m s hms
        (borelApproximationMap f hf m (TauCeti.BalancedProduct.mk ℂˣ e y))
    rw [finiteModelInclusion_mk, borelApproximationMap_mk, borelApproximationMap_mk,
      finiteModelInclusion_mk]
  have hproj : finiteModelInclusion Y0 m s hms ≫ finiteModelProjection Y0 htriv0 s =
      finiteModelProjection Y0 htriv0 m := by
    ext x
    refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
    change finiteModelProjection Y0 htriv0 s
        (finiteModelInclusion Y0 m s hms (TauCeti.BalancedProduct.mk ℂˣ e y)) =
      finiteModelProjection Y0 htriv0 m (TauCeti.BalancedProduct.mk ℂˣ e y)
    rw [finiteModelInclusion_mk, finiteModelProjection_mk, finiteModelProjection_mk]
  have hcomp : ∀ {A B C : TopCat} (u : A ⟶ B) (v : B ⟶ C) (n : ℕ)
      (x : C.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n),
      pull u n (pull v n x) = pull (u ≫ v) n x := by
    intro A B C u v n x
    exact (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp u v n) x).symm
  have hrestrict : pull (finiteModelInclusion Y m s hms) m
      ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y m s hms).symm a) = a := by
    rw [← borelStabilityEquiv_apply]
    exact (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y m s hms).apply_symm_apply a
  show pull (finiteModelInclusion Y0 m s hms) m
      (pull (borelApproximationMap f hf s) m
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y m s hms).symm a)) =
    pull (finiteModelInclusion Y0 m s hms) m
      (pull (finiteModelProjection Y0 htriv0 s) m α)
  rw [hcomp, hincl, ← hcomp, hrestrict,
    hcomp (finiteModelInclusion Y0 m s hms) (finiteModelProjection Y0 htriv0 s) m α, hproj]
  exact hstage

end HodgeAtoms
