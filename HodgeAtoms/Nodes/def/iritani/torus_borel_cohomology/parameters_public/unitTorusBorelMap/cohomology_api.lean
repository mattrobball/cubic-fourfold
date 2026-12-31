module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.api
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.padNonzero.api

public section

open CategoryTheory

namespace HodgeAtoms

/-- The comparison maps of finite models commute with the inclusions of finite models. -/
@[blueprint "HodgeAtoms.unitTorusBorel_square"]
theorem unitTorusBorel_square (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] {n m : ℕ} (h : n ≤ m) :
    letI := unitTorusAction Z
    torusBorelInclusion Unit Z h ≫ unitTorusBorelMap Z m =
      unitTorusBorelMap Z n ≫ finiteModelInclusion Z n m h := by
  letI := unitTorusAction Z
  ext p
  induction p using TauCeti.BalancedProduct.ind with
  | h v z =>
    change (unitTorusBorelMap Z m).hom ((torusBorelInclusion Unit Z h).hom
        (TauCeti.BalancedProduct.mk (Unit → ℂˣ) v z)) =
      (finiteModelInclusion Z n m h).hom ((unitTorusBorelMap Z n).hom
        (TauCeti.BalancedProduct.mk (Unit → ℂˣ) v z))
    rw [torusBorelInclusion_mk, unitTorusBorelMap_mk, finiteModelInclusion_mk]
    refine (unitTorusBorelMap_mk Z m (fun i => padNonzero h (v i)) z).trans
      (congrArg (fun u => TauCeti.BalancedProduct.mk ℂˣ u z) ?_)
    apply Subtype.ext
    funext i
    rw [padNonzero_apply]
    change _ = Function.ExtendByZero.continuousLinearMap ℂ ℂ
      (Fin.castLE (Nat.add_le_add_right h 1)) (v ()).1 i
    rw [Function.ExtendByZero.continuousLinearMap_apply]
    split_ifs with hi
    · exact ((Fin.castLE_injective (Nat.add_le_add_right h 1)).extend_apply (v ()).1 0
        (⟨i.val, hi⟩ : Fin (n + 1))).symm
    · rw [Function.extend_apply', Pi.zero_apply]
      rintro ⟨j, rfl⟩
      exact hi j.isLt

/-- Degreewise form of the commuting square of finite models. -/
@[blueprint "HodgeAtoms.unitTorusBorel_square_apply"]
theorem unitTorusBorel_square_apply (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] {n m : ℕ} (h : n ≤ m) (k : ℕ)
    (b : (borelApproximation Z m).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) k) :
    letI := unitTorusAction Z
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (unitTorusBorelMap Z n).hom) k).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z n m h) k).hom b) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (torusBorelInclusion Unit Z h).hom) k).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (unitTorusBorelMap Z m).hom) k).hom b) := by
  letI := unitTorusAction Z
  have hsq := congrArg (fun g => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
    (k := ℂ) (M := ModuleCat.of ℂ ℂ) g k).hom b) (unitTorusBorel_square Z h)
  simp only [TopCat.singularCohomologyMap_comp] at hsq
  exact hsq.symm

/-- The stability equivalences are compatible with the inclusions of finite models. -/
@[blueprint "HodgeAtoms.unitTorusBorel_stab_trans"]
theorem unitTorusBorel_stab_trans (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] {k n m : ℕ} (hkn : k ≤ n) (hnm : n ≤ m)
    (b : (borelApproximation Z m).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) k) :
    borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k n hkn
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z n m hnm) k).hom b) =
      borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k m (hkn.trans hnm) b := by
  rw [borelStabilityEquiv_apply, borelStabilityEquiv_apply,
    ← finiteModelInclusion_trans Z hkn hnm, TopCat.singularCohomologyMap_comp]
  rfl

end HodgeAtoms
