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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api

public section

open CategoryTheory

namespace HodgeAtoms

/-- The comparison of finite models induces a bijection on cohomology in every degree. -/
private theorem unitTorusBorel_pu_bijective (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    (n k : ℕ) :
    letI := unitTorusAction Z
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (unitTorusBorelMap Z n).hom) k).hom := by
  letI := unitTorusAction Z
  have : IsIso (TopCat.ofHom (unitTorusBorelMap Z n).hom) := isIso_unitTorusBorelMap Z n
  exact ConcreteCategory.bijective_of_isIso _

/-- Degreewise compatibility of a torus Borel class with the inclusions of finite models. -/
private theorem unitTorusBorel_val_compat (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z] :
    letI := unitTorusAction Z
    ∀ (x : torusBorelCohomology Unit Z) {n m : ℕ} (h : n ≤ m) (k : ℕ),
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (torusBorelInclusion Unit Z h).hom) k).hom ((x.val m) k) =
      (x.val n) k := by
  letI := unitTorusAction Z
  intro x n m h k
  exact (Stack.ordinaryCohomologyPullback_apply ℂ (torusBorelInclusion Unit Z h) (x.val m) k).symm.trans
    (congrArg (fun c => c k) (torusBorelCohomology_pullback_inclusion x h))

/-- On a homogeneous class of degree `j ≤ m`, the `k`-th component on the `m`-th finite model. -/
private theorem unitTorusBorel_of_component (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] :
    letI := unitTorusAction Z
    ∀ (f : BorelCohomologyRing Z ℂ →ₐ[ℂ] torusBorelCohomology Unit Z),
      (∀ (k : ℕ) (x : borelCohomology (ModuleCat.of ℂ ℂ) Z k) (n : ℕ) (h : k ≤ n),
        (f (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) k x)).val n =
          ordinaryCohomologyPullback ℂ (unitTorusBorelMap Z n).hom
            (DirectSum.of (fun k => ((borelApproximation Z n).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) k
              ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k n h).symm x))) →
      ∀ (j m k : ℕ) (hjm : j ≤ m) (x : borelCohomology (ModuleCat.of ℂ ℂ) Z j),
        ((f (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) j x)).val
          m) k = if hjk : j = k then
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (unitTorusBorelMap Z m).hom) k).hom
              ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k m (hjk ▸ hjm)).symm (hjk ▸ x))
          else 0 := by
  letI := unitTorusAction Z
  intro f hf j m k hjm x
  rw [hf j x m hjm, Stack.ordinaryCohomologyPullback_apply]
  simp only [TopCat.ofHom_hom]
  split_ifs with hjk
  · subst hjk
    rw [DirectSum.of_eq_same]
  · rw [DirectSum.of_eq_of_ne j k _ (Ne.symm hjk), map_zero]

/-- The `k`-th component on the `m`-th finite model of the image of a class supported in degrees
at most `m`. -/
private theorem unitTorusBorel_component (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] :
    letI := unitTorusAction Z
    ∀ (f : BorelCohomologyRing Z ℂ →ₐ[ℂ] torusBorelCohomology Unit Z),
      (∀ (k : ℕ) (x : borelCohomology (ModuleCat.of ℂ ℂ) Z k) (n : ℕ) (h : k ≤ n),
        (f (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) k x)).val n =
          ordinaryCohomologyPullback ℂ (unitTorusBorelMap Z n).hom
            (DirectSum.of (fun k => ((borelApproximation Z n).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) k
              ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k n h).symm x))) →
      ∀ (y : BorelCohomologyRing Z ℂ) (m k : ℕ) (hkm : k ≤ m),
        (∀ j, m < j → y j = 0) →
        ((f y).val m) k =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (unitTorusBorelMap Z m).hom) k).hom
            ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k m hkm).symm (y k)) := by
  classical
  letI := unitTorusAction Z
  intro f hf y m k hkm hy
  have e1 : ∀ s : Finset ℕ, ((∑ j ∈ s, f (DirectSum.of (fun k =>
      (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) j (y j))).val m) k =
      ∑ j ∈ s, ((f (DirectSum.of (fun k =>
        (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) j (y j))).val m) k := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl
  conv_lhs => rw [← DirectSum.sum_support_of y, map_sum]
  rw [e1, Finset.sum_eq_single k]
  · rw [unitTorusBorel_of_component Z f hf k m k hkm]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  · intro j hj hjk
    have hjm : j ≤ m := by
      by_contra hc
      exact (DFinsupp.mem_support_iff.mp hj) (hy j (by omega))
    rw [unitTorusBorel_of_component Z f hf j m k hjm]
    split_ifs with h
    · exact absurd h hjk
    · rfl
  · intro hk
    rw [DFinsupp.notMem_support_iff.mp hk, map_zero, map_zero]
    rfl

/-- Every algebra homomorphism from rank-one Borel cohomology to the Borel cohomology of the
one-coordinate torus which on each later finite model is the pullback of the stable class is
bijective. -/
@[blueprint "unit_torus_borel_comparison_bijective"]
theorem unitTorusBorelComparison_bijective (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] :
    letI := unitTorusAction Z
    ∀ f : BorelCohomologyRing Z ℂ →ₐ[ℂ] torusBorelCohomology Unit Z,
      (∀ (k : ℕ) (x : borelCohomology (ModuleCat.of ℂ ℂ) Z k) (n : ℕ) (h : k ≤ n),
        (f (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) k x)).val n =
          ordinaryCohomologyPullback ℂ (unitTorusBorelMap Z n).hom
            (DirectSum.of (fun k => ((borelApproximation Z n).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) k
              ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k n h).symm x))) →
      Function.Bijective f := by
  letI := unitTorusAction Z
  intro f hf
  classical
  have pu := unitTorusBorel_pu_bijective Z
  constructor
  · refine (injective_iff_map_eq_zero f).mpr fun y hy0 => ?_
    refine DirectSum.ext fun k => ?_
    have hyM : ∀ j, k + y.support.sup id < j → y j = 0 := by
      intro j hj
      by_contra hc
      have := Finset.le_sup (f := id) (DFinsupp.mem_support_iff.mpr hc)
      simp only [id] at this
      omega
    have h := unitTorusBorel_component Z f hf y (k + y.support.sup id) k (Nat.le_add_right _ _)
      hyM
    rw [hy0] at h
    have h0 : (0 : (borelApproximation Z (k + y.support.sup id)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) = _ :=
      (pu _ k).1 ((map_zero _).trans h)
    have := congrArg (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k _ (Nat.le_add_right _ _)) h0
    rw [map_zero, LinearEquiv.apply_symm_apply] at this
    exact this.symm
  · intro x
    obtain ⟨N, hN⟩ := ((mem_torusBorelCohomology_iff x.val).mp x.property).2
    let bP : ∀ k : ℕ, (borelApproximation Z (k + N)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) k := fun k =>
      Function.surjInv (pu (k + N) k).2 ((x.val (k + N)) k)
    let yk : ∀ k : ℕ, borelCohomology (ModuleCat.of ℂ ℂ) Z k := fun k =>
      borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k (k + N) (Nat.le_add_right k N) (bP k)
    have hC : ∀ (k M : ℕ) (hk : k ≤ M),
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (unitTorusBorelMap Z M).hom) k).hom
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k M hk).symm (yk k)) = (x.val M) k := by
      intro k M hk
      let Q := max M (k + N)
      have hMQ : M ≤ Q := le_max_left _ _
      have hPQ : k + N ≤ Q := le_max_right _ _
      let bQ := Function.surjInv (pu Q k).2 ((x.val Q) k)
      have hbQ := Function.surjInv_eq (pu Q k).2 ((x.val Q) k)
      have hD : ∀ (n : ℕ) (hnQ : n ≤ Q),
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (unitTorusBorelMap Z n).hom) k).hom
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z n Q hnQ) k).hom bQ) =
            (x.val n) k := by
        intro n hnQ
        rw [unitTorusBorel_square_apply Z hnQ k bQ]
        change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (torusBorelInclusion Unit Z hnQ).hom) k).hom
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (unitTorusBorelMap Z Q).hom) k).hom
                (Function.surjInv (pu Q k).2 ((x.val Q) k))) = _
        rw [hbQ]
        exact unitTorusBorel_val_compat Z x hnQ k
      have hbP : bP k = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z (k + N) Q hPQ) k).hom bQ :=
        (pu (k + N) k).1 ((Function.surjInv_eq (pu (k + N) k).2 _).trans (hD _ hPQ).symm)
      have hyk : yk k = borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k M hk
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z M Q hMQ) k).hom bQ) := by
        change borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k (k + N) (Nat.le_add_right k N)
          (bP k) = _
        rw [hbP, unitTorusBorel_stab_trans Z _ hPQ, unitTorusBorel_stab_trans Z hk hMQ]
      rw [hyk, LinearEquiv.symm_apply_apply]
      exact hD M hMQ
    let y : BorelCohomologyRing Z ℂ := ∑ k ∈ Finset.range (N + 1),
      DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) k (yk k)
    have hy : ∀ j, y j = if j ≤ N then yk j else 0 := by
      intro j
      change (∑ k ∈ Finset.range (N + 1), DirectSum.of
        (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) k (yk k)) j = _
      rw [DFinsupp.finsetSum_apply]
      split_ifs with hj
      · rw [Finset.sum_eq_single j (fun i _ hij => DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij))
          (fun hj' => absurd (Finset.mem_range.mpr (by omega)) hj'), DirectSum.of_eq_same]
      · exact Finset.sum_eq_zero fun i hi =>
          DirectSum.of_eq_of_ne _ _ _ (by have := Finset.mem_range.mp hi; omega)
    refine ⟨y, Subtype.ext (funext fun M => DirectSum.ext fun k => ?_)⟩
    let M' := max (max M N) k
    have hMM' : M ≤ M' := (le_max_left _ _).trans (le_max_left _ _)
    have hNM' : N ≤ M' := (le_max_right _ _).trans (le_max_left _ _)
    have hkM' : k ≤ M' := le_max_right _ _
    rw [← unitTorusBorel_val_compat Z (f y) hMM' k, ← unitTorusBorel_val_compat Z x hMM' k]
    congr 1
    rw [unitTorusBorel_component Z f hf y M' k hkM' (fun j hj => by
      rw [hy j, ite_eq_right (by omega)])]
    by_cases hkN : k ≤ N
    · rw [hy k, ite_eq_left hkN]
      exact hC k M' hkM'
    · rw [hy k, ite_eq_right hkN, map_zero, map_zero, hN M' k (by omega)]

/-- A comparison satisfying the finite-model pullback description sends a class supported in
one degree to a class supported in that degree, componentwise. -/
@[blueprint "unit_torus_borel_mem_degree"]
theorem unitTorusBorel_mem_degree_of_component (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] :
    letI := unitTorusAction Z
    ∀ (f : BorelCohomologyRing Z ℂ →ₐ[ℂ] torusBorelCohomology Unit Z),
      (∀ (k : ℕ) (x : borelCohomology (ModuleCat.of ℂ ℂ) Z k) (n : ℕ) (h : k ≤ n),
        (f (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) k x)).val n =
          ordinaryCohomologyPullback ℂ (unitTorusBorelMap Z n).hom
            (DirectSum.of (fun k => ((borelApproximation Z n).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) k
              ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k n h).symm x))) →
      ∀ {j : ℕ} {y : BorelCohomologyRing Z ℂ}, (∀ k, k ≠ j → y k = 0) →
        ∀ (m k : ℕ), k ≠ j → ((f y).val m) k = 0 := by
  letI := unitTorusAction Z
  intro f hf j y hy m k hk
  have hMk : ((f y).val (max (max m j) k)) k = 0 := by
    rw [unitTorusBorel_component Z f hf y (max (max m j) k) k (le_max_right _ _)
      (fun t ht => hy t (by omega)), hy k hk, map_zero, map_zero]
  have hcompat := unitTorusBorel_val_compat Z (f y)
    (show m ≤ max (max m j) k by omega) k
  rw [hMk, map_zero] at hcompat
  exact hcompat.symm

end HodgeAtoms
