module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.cohomology_api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.padNonzero.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api

public section

open CategoryTheory

namespace HodgeAtoms

open MonoidalCategory

/-- Inverse form of the compatibility of stability with inclusions of finite models. -/
private theorem unitBorel_symm_trans (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] {k a b : ℕ} (hka : k ≤ a) (hab : a ≤ b)
    (x : borelCohomology (ModuleCat.of ℂ ℂ) Z k) :
    (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k a hka).symm x =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z a b hab) k).hom
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k b (hka.trans hab)).symm x) := by
  apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k a hka).injective
  refine (LinearEquiv.apply_symm_apply _ _).trans ?_
  rw [unitTorusBorel_stab_trans Z hka hab]
  exact (LinearEquiv.apply_symm_apply _ _).symm

/-- Maps induced by inclusions of finite models compose. -/
private theorem unitBorel_incl_comp (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] {n a b : ℕ} (hna : n ≤ a) (hab : a ≤ b) (k : ℕ)
    (z : (borelApproximation Z b).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) k) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z n a hna) k).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z a b hab) k).hom z) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z n b (hna.trans hab)) k).hom z := by
  rw [← finiteModelInclusion_trans Z hna hab, TopCat.singularCohomologyMap_comp]
  rfl

/-- The class of degree `k` on the `n`-th finite model attached to a rank-one Borel class:
restriction from the model `n + k`, where stability holds. -/
private noncomputable def unitBorelC (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (k n : ℕ) :
    borelCohomology (ModuleCat.of ℂ ℂ) Z k →ₗ[ℂ]
      (borelApproximation Z n).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k :=
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z n (n + k) (Nat.le_add_right n k)) k).hom ∘ₗ
    (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k (n + k) (Nat.le_add_left k n)).symm.toLinearMap

private theorem unitBorelC_eq (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] {k n b : ℕ} (hnb : n + k ≤ b)
    (x : borelCohomology (ModuleCat.of ℂ ℂ) Z k) :
    unitBorelC Z k n x =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z n b (by omega)) k).hom
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k b (by omega)).symm x) := by
  change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z n (n + k) (Nat.le_add_right n k)) k).hom
    ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k (n + k) (Nat.le_add_left k n)).symm x) = _
  rw [unitBorel_symm_trans Z (Nat.le_add_left k n) hnb x, unitBorel_incl_comp]

private theorem unitBorelC_of_le (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] {k n : ℕ} (hkn : k ≤ n)
    (x : borelCohomology (ModuleCat.of ℂ ℂ) Z k) :
    unitBorelC Z k n x = (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k n hkn).symm x := by
  change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z n (n + k) (Nat.le_add_right n k)) k).hom
    ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k (n + k) (Nat.le_add_left k n)).symm x) = _
  rw [unitBorel_symm_trans Z hkn (Nat.le_add_right n k) x]

private theorem unitBorelC_incl (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] {k n m : ℕ} (hnm : n ≤ m)
    (x : borelCohomology (ModuleCat.of ℂ ℂ) Z k) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z n m hnm) k).hom (unitBorelC Z k m x) = unitBorelC Z k n x := by
  rw [unitBorelC_eq Z (le_refl (m + k)) x, unitBorel_incl_comp,
    unitBorelC_eq Z (show n + k ≤ m + k by omega) x]

/-- The classes `unitBorelC` are multiplicative. -/
private theorem unitBorelC_mul (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (n : ℕ) {p q : ℕ}
    (a : borelCohomology (ModuleCat.of ℂ ℂ) Z p) (b : borelCohomology (ModuleCat.of ℂ ℂ) Z q) :
    unitBorelC Z (p + q) n (GradedMonoid.GMul.mul
        (A := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) a b) =
      (borelApproximation Z n).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
        (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl (unitBorelC Z p n a) (unitBorelC Z q n b) := by
  rw [unitBorelC_eq Z (le_refl (n + (p + q))),
    unitBorelC_eq Z (show n + p ≤ n + (p + q) by omega) a,
    unitBorelC_eq Z (show n + q ≤ n + (p + q) by omega) b,
    TopCat.singularCup_naturality]
  congr 1
  apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z (p + q) (n + (p + q)) (by omega)).injective
  refine (LinearEquiv.apply_symm_apply _ _).trans ?_
  rw [borelStabilityEquiv_apply, ← TopCat.singularCup_naturality,
    ← unitBorel_symm_trans Z (Nat.le_add_right p q) (show p + q ≤ n + (p + q) by omega) a,
    ← unitBorel_symm_trans Z (Nat.le_add_left q p) (show p + q ≤ n + (p + q) by omega) b,
    borelCohomologyGRing_mul, borelCup_apply]

/-- The stable preimage on the `n`-th model of the unit class is the unit class. -/
private theorem unitBorel_symm_one (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (n : ℕ) :
    (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z 0 n (Nat.zero_le n)).symm
        ((borelApproximation Z 0).singularCohomologyZeroOne (k := ℂ)) =
      (borelApproximation Z n).singularCohomologyZeroOne (k := ℂ) := by
  apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z 0 n (Nat.zero_le n)).injective
  refine (LinearEquiv.apply_symm_apply _ _).trans ?_
  rw [borelStabilityEquiv_apply]
  exact (TauCeti.singularCohomologyMap_singularCohomologyZeroOne (k := ℂ)
    (finiteModelInclusion Z 0 n (Nat.zero_le n))).symm

/-- The family of classes defining the comparison on degree `k` is a torus Borel class. -/
private theorem unitBorelPhi_mem (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (k : ℕ) (x : borelCohomology (ModuleCat.of ℂ ℂ) Z k) :
    letI := unitTorusAction Z
    (fun n => ordinaryCohomologyPullback ℂ (unitTorusBorelMap Z n).hom
      (DirectSum.of (fun j => ((borelApproximation Z n).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) k (unitBorelC Z k n x))) ∈
      torusBorelCohomology Unit Z := by
  letI := unitTorusAction Z
  refine (mem_torusBorelCohomology_iff _).mpr ⟨fun n m h => ?_, k, fun n j hj => ?_⟩
  · refine DirectSum.ext fun j => ?_
    simp only [Stack.ordinaryCohomologyPullback_apply, TopCat.ofHom_hom]
    by_cases hjk : j = k
    · subst hjk
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      have hh := unitTorusBorel_square_apply Z h _ (unitBorelC Z _ m x)
      simp only [TopCat.ofHom_hom] at hh
      rw [← hh, unitBorelC_incl]
    · rw [DirectSum.of_eq_of_ne _ _ _ hjk, DirectSum.of_eq_of_ne _ _ _ hjk]
      simp only [map_zero]
  · beta_reduce
    rw [Stack.ordinaryCohomologyPullback_apply, DirectSum.of_eq_of_ne _ _ _ (by omega),
      map_zero]

/-- The comparison on degree `k`. -/
private noncomputable def unitBorelPhi (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (k : ℕ) :
    letI := unitTorusAction Z
    borelCohomology (ModuleCat.of ℂ ℂ) Z k →ₗ[ℂ] torusBorelCohomology Unit Z :=
  letI := unitTorusAction Z
  { toFun := fun x => ⟨_, unitBorelPhi_mem Z k x⟩
    map_add' := fun x y => by
      apply Subtype.ext
      funext n
      change ordinaryCohomologyPullback ℂ (unitTorusBorelMap Z n).hom
          (DirectSum.of _ k (unitBorelC Z k n (x + y))) =
        ordinaryCohomologyPullback ℂ (unitTorusBorelMap Z n).hom
            (DirectSum.of _ k (unitBorelC Z k n x)) +
          ordinaryCohomologyPullback ℂ (unitTorusBorelMap Z n).hom
            (DirectSum.of _ k (unitBorelC Z k n y))
      rw [map_add, map_add, map_add]
    map_smul' := fun c x => by
      apply Subtype.ext
      funext n
      change ordinaryCohomologyPullback ℂ (unitTorusBorelMap Z n).hom
          (DirectSum.of _ k (unitBorelC Z k n (c • x))) =
        c • ordinaryCohomologyPullback ℂ (unitTorusBorelMap Z n).hom
            (DirectSum.of _ k (unitBorelC Z k n x))
      rw [map_smul, ← DirectSum.lof_eq_of ℂ, map_smul, DirectSum.lof_eq_of, map_smul] }

private theorem unitBorelPhi_val (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (k : ℕ) (x : borelCohomology (ModuleCat.of ℂ ℂ) Z k) (n : ℕ) :
    letI := unitTorusAction Z
    (unitBorelPhi Z k x).val n = ordinaryCohomologyPullback ℂ (unitTorusBorelMap Z n).hom
      (DirectSum.of (fun j => ((borelApproximation Z n).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) k (unitBorelC Z k n x)) :=
  rfl


/-- There is a complex algebra homomorphism from rank-one Borel cohomology to the Borel cohomology
of the one-coordinate torus which on each later finite model is the pullback of the stable class. -/
@[blueprint "unit_torus_borel_comparison_exists"]
theorem unitTorusBorelComparison_exists (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] :
    letI := unitTorusAction Z
    ∃ f : BorelCohomologyRing Z ℂ →ₐ[ℂ] torusBorelCohomology Unit Z,
      ∀ (k : ℕ) (x : borelCohomology (ModuleCat.of ℂ ℂ) Z k) (n : ℕ) (h : k ≤ n),
        (f (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) k x)).val n =
          ordinaryCohomologyPullback ℂ (unitTorusBorelMap Z n).hom
            (DirectSum.of (fun k => ((borelApproximation Z n).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) k
              ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k n h).symm x)) := by
  letI := unitTorusAction Z
  classical
  have hone : unitBorelPhi Z 0 (GradedMonoid.GOne.one (A := fun k : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type))) = 1 := by
    apply Subtype.ext
    funext n
    rw [unitBorelPhi_val, OneMemClass.coe_one, Pi.one_apply, unitBorelC_of_le Z (Nat.zero_le n),
      borelCohomologyGRing_one ℂ Z, unitBorel_symm_one Z n,
      ← map_one (ordinaryCohomologyPullback ℂ (unitTorusBorelMap Z n).hom), DirectSum.one_def]
    exact congrArg (fun v => ordinaryCohomologyPullback ℂ (unitTorusBorelMap Z n).hom
      (DirectSum.of (fun j => ((borelApproximation Z n).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) 0 v))
      (singularCohomology_gOne_eq (borelApproximation Z n) ℂ).symm
  have hmul : ∀ {i j : ℕ} (a : borelCohomology (ModuleCat.of ℂ ℂ) Z i)
      (b : borelCohomology (ModuleCat.of ℂ ℂ) Z j),
      unitBorelPhi Z (i + j) (GradedMonoid.GMul.mul
        (A := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) a b) =
        unitBorelPhi Z i a * unitBorelPhi Z j b := by
    intro p q a b
    apply Subtype.ext
    funext n
    rw [unitBorelPhi_val, MulMemClass.coe_mul, Pi.mul_apply, unitBorelPhi_val, unitBorelPhi_val,
      ← map_mul, DirectSum.of_mul_of, singularCohomology_gMul_eq]
    exact congrArg (fun v => ordinaryCohomologyPullback ℂ (unitTorusBorelMap Z n).hom
      (DirectSum.of (fun j => ((borelApproximation Z n).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) (p + q) v))
      (unitBorelC_mul Z n a b)
  refine ⟨DirectSum.toAlgebra ℂ _ (fun k => unitBorelPhi Z k) hone hmul, fun k x n h => ?_⟩
  rw [DirectSum.toAlgebra_apply]
  erw [DirectSum.toSemiring_of]
  rw [LinearMap.toAddMonoidHom_coe, unitBorelPhi_val, unitBorelC_of_le Z h x]


end HodgeAtoms
