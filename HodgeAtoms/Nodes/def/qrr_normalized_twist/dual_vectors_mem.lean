module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing.api
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.hodge_type_of_pairing_orthogonality

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

variable (F : SmoothProjectiveComplexVariety)

/-- The dual vector `φ^i` to the homogeneous basis element `φ_i` of `H^*(F)` has complementary
degree `2 dim F - deg i`: it lies in the summand of that degree (Poincaré duality). -/
theorem dualVectors_mem_summand {I : Type} [Fintype I] [DecidableEq I]
    (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (i : I) :
    dualVectors F φ i ∈ DirectSum.summand ℂ (cohomologyPart F)
      (2 * TopologicalSpace.dim F.over.left - deg i) := by
  classical
  set B : CohomologyRing F →ₗ[ℂ] CohomologyRing F →ₗ[ℂ] ℂ :=
    tauCetiPoincarePairing (TopologicalSpace.dim F.over.left) F.over with hB
  have hdeg : deg i ≤ 2 * TopologicalSpace.dim F.over.left := by
    by_contra h
    exact φ.ne_zero i (cohomology_eq_zero F (deg i) (by omega) (φ i) (hφ i))
  have hvan : ∀ (a b : ℕ) (u : cohomologyPart F a) (v : cohomologyPart F b),
      a + b ≠ 2 * TopologicalSpace.dim F.over.left →
        B (DirectSum.of (cohomologyPart F) a u) (DirectSum.of (cohomologyPart F) b v) = 0 := by
    intro a b u v h
    rw [hB]
    have h' := (gradedPoincarePairing_nondeg_and_deg F
      (TopologicalSpace.dim F.over.left)).2 a b u v h
    rwa [DirectSum.lof_eq_of ℂ, DirectSum.lof_eq_of ℂ] at h'
  have hSepR : B.SeparatingRight := by
    intro b hb
    set e := (complexBettiToTauCeti (TopCat.of (ComplexPoint F.over))).symm with he
    have h1 : ∀ a', (canonicalPoincarePairing F).1 a' (e b) = 0 := by
      intro a'
      have h2 := tauCetiPoincarePairing_eq_canonical F (e.symm a') b
      rw [LinearEquiv.apply_symm_apply] at h2
      rw [← he] at h2
      rw [← h2]
      exact hb _
    have h3 : e b = 0 := (canonicalPoincarePairing F).2.2 (e b) h1
    exact e.injective (by rw [h3, map_zero])
  have hpair : ∀ y : CohomologyRing F, B y (dualVectors F φ i) = φ.repr y i := by
    intro y
    have hy : B y (dualVectors F φ i) =
        B (∑ j, φ.repr y j • φ j) (dualVectors F φ i) := by rw [φ.sum_repr y]
    rw [hy, map_sum, LinearMap.sum_apply]
    have hδ : ∀ j, B (φ j) (dualVectors F φ i) = if j = i then 1 else 0 := by
      intro j
      rw [hB]
      exact tauCetiPoincarePairing_dualVectors F φ i j
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hδ]
    simp
  set x : CohomologyRing F := dualVectors F φ i with hx
  have hxsum : ∑ n ∈ x.support, DirectSum.of (cohomologyPart F) n (x n) = x :=
    DirectSum.sum_support_of x
  -- a component in a degree other than `2 dim F - deg i` vanishes
  have hzero : ∀ n : ℕ, n ≠ 2 * TopologicalSpace.dim F.over.left - deg i → x n = 0 := by
    intro n hne
    by_contra hxn
    have hnotsep : ¬ (∀ y : CohomologyRing F,
        B y (DirectSum.of (cohomologyPart F) n (x n)) = 0) := by
      intro h
      have h0 : DirectSum.of (cohomologyPart F) n (x n) = 0 := hSepR _ h
      exact hxn (by simpa using congrArg (fun z : CohomologyRing F => z n) h0)
    obtain ⟨y, hy⟩ := not_forall.mp hnotsep
    have hyy : y = ∑ j, φ.repr y j • φ j := (φ.sum_repr y).symm
    have hex : ∃ j, deg j + n = 2 * TopologicalSpace.dim F.over.left ∧
        B (φ j) (DirectSum.of (cohomologyPart F) n (x n)) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hy
      rw [hyy, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hBj : B (φ j) (DirectSum.of (cohomologyPart F) n (x n)) = 0 := by
        by_contra hj
        by_cases hdj : deg j + n = 2 * TopologicalSpace.dim F.over.left
        · exact hj (hcon j hdj)
        · obtain ⟨u, hu⟩ := DirectSum.mem_summand.mp (hφ j)
          exact hj (by rw [← hu]; exact hvan _ _ u _ hdj)
      simp [hBj]
    obtain ⟨j, hdj, hBj⟩ := hex
    have h1 : B (φ j) x = φ.repr (φ j) i := hpair (φ j)
    rw [φ.repr_self, Finsupp.single_apply] at h1
    have h2 : B (φ j) x = B (φ j) (DirectSum.of (cohomologyPart F) n (x n)) := by
      have hxex : B (φ j) x =
          ∑ m ∈ x.support, B (φ j) (DirectSum.of (cohomologyPart F) m (x m)) := by
        conv_lhs => rw [← hxsum]
        rw [map_sum]
      rw [hxex, Finset.sum_eq_single_of_mem n (DFinsupp.mem_support_iff.mpr hxn)
        (fun m _ hmn => ?_)]
      have hdm : deg j + m ≠ 2 * TopologicalSpace.dim F.over.left := by omega
      obtain ⟨u, hu⟩ := DirectSum.mem_summand.mp (hφ j)
      rw [← hu]
      exact hvan _ _ u _ hdm
    have hj_eq : j = i := by
      by_contra hji
      simp [hji] at h1
      exact hBj (h2 ▸ h1)
    rw [hj_eq] at hdj
    exact hne (by omega)
  rw [DirectSum.mem_summand]
  refine ⟨x (2 * TopologicalSpace.dim F.over.left - deg i), ?_⟩
  apply DirectSum.ext
  intro n
  by_cases h : n = 2 * TopologicalSpace.dim F.over.left - deg i
  · subst h
    simp
  · rw [DirectSum.of_eq_of_ne _ _ _ h]
    exact (hzero n h).symm

end HodgeAtoms.QRR
