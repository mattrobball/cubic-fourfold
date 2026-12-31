module

public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.FiberwiseBasis
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.MayerVietoris
import SymplecticGeometry.AlgebraicTopology.Cohomology.LerayHirsch.Bundle
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.FiniteCover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.local_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.fiber_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.lh_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1

public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas

public section

open CategoryTheory Limits AlgebraicTopology AlgebraicTopology.Singular
open scoped BigOperators

namespace HodgeAtoms

/-- Under the local trivialization hypotheses, the coefficient map is surjective in every degree. -/
@[blueprint "local_trivialization_power_basis_surjective"]
theorem local_trivialization_power_basis_surjective
    {TZ TD : TopCat.{0}} (πTop : TD ⟶ TZ) (p : Cohomology ℚ TD 2)
    (r : ℕ) (hr : 2 ≤ r) (F : TopCat.{0}) (m : ℕ) (U : Fin m → Set TZ)
    (hConnected : ConnectedSpace F)
    (hFinite : ∀ d, Module.Finite ℚ (Cohomology ℚ F d))
    (hDim : ∀ d, Module.finrank ℚ (Cohomology ℚ F d) =
        if ∃ a : Fin r, d = 2 * a.val then 1 else 0)
    (hOpen : ∀ i, IsOpen (U i))
    (hCover : (⋃ i, U i) = Set.univ)
    (hTrivial : ∀ i, ∃ e : TopCat.of (πTop.hom ⁻¹' U i) ≅ TopCat.of (U i × F),
        ∀ x, ((e.hom x).1 : TZ) = πTop.hom x.val)
    (hPow :
      let pPow : ∀ t : ℕ, Cohomology ℚ TD (2 * (t + 1)) :=
        fun t => Nat.rec
          (motive := fun t => Cohomology ℚ TD (2 * (t + 1)))
          p
          (fun s prev => rationalCohomologyCupOnHC TD (2 * (s + 1)) 2 prev p)
          t
      ∀ z : TZ, ∀ l : Fin (r - 1),
        cohomologyMap ℚ (2 * (l.val + 1))
          (TopCat.ofHom (ContinuousMap.subtypeVal {x : TD | πTop.hom x = z}))
          (pPow l.val) ≠ 0) :
    let pPow : ∀ t : ℕ, Cohomology ℚ TD (2 * (t + 1)) :=
      fun t => Nat.rec
        (motive := fun t => Cohomology ℚ TD (2 * (t + 1)))
        p
        (fun s prev => rationalCohomologyCupOnHC TD (2 * (s + 1)) 2 prev p)
        t
    ∀ deg : ℕ,
        let qterm (l : Fin (r - 1))
            (βs : Π l : Fin (r - 1),
              if _h : 2 * l.val + 2 ≤ deg then
                (Cohomology ℚ TZ (deg - 2 * l.val - 2) : Type)
              else
                PUnit) : Cohomology ℚ TD deg :=
          if h : 2 * l.val + 2 ≤ deg then
            let d := deg - 2 * l.val - 2
            let β : Cohomology ℚ TZ d := Eq.mp (dite_eq_left h) (βs l)
            let βD : Cohomology ℚ TD d := cohomologyMap ℚ d πTop β
            Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
              (by dsimp [d]; omega : 2 * (l.val + 1) + d = deg))
              (rationalCohomologyCupOnHC TD (2 * (l.val + 1)) d (pPow l.val) βD)
          else
            0
        Function.Surjective (fun c : (Cohomology ℚ TZ deg : Type) ×
            (Π l : Fin (r - 1),
              if _h : 2 * l.val + 2 ≤ deg then
                (Cohomology ℚ TZ (deg - 2 * l.val - 2) : Type)
              else
                PUnit) =>
          cohomologyMap ℚ deg πTop c.1 + ∑ l : Fin (r - 1), qterm l c.2) := by
  classical
  intro pPow deg
  have hFprojective (d : ℕ) : Projective
      (((singularHomologyFunctor (ModuleCat ℚ) d).obj (ModuleCat.of ℚ ℚ)).obj F) := by
    infer_instance
  have hFfinite (d : ℕ) : Module.Finite ℚ
      (((singularHomologyFunctor (ModuleCat ℚ) d).obj (ModuleCat.of ℚ ℚ)).obj F) := by
    haveI := hFprojective d
    have hcoh : Module.Finite ℚ
        (F.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d) := by
      letI : Module.Finite ℚ (Cohomology ℚ F d) := hFinite d
      exact Module.Finite.equiv (cochainModelComparison ℚ F d).toLinearEquiv
    have hdual : Module.Finite ℚ (Module.Dual ℚ
        (((singularHomologyFunctor (ModuleCat ℚ) d).obj (ModuleCat.of ℚ ℚ)).obj F)) := by
      letI : Module.Finite ℚ
          (F.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d) := hcoh
      exact Module.Finite.equiv
        ((F.singularKroneckerEquivOfProjectiveHomology
          (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) d).trans ModuleCat.homLinearEquiv)
    exact (Module.finite_dual_iff (K := ℚ)
      (V := (((singularHomologyFunctor (ModuleCat ℚ) d).obj (ModuleCat.of ℚ ℚ)).obj F))).1 hdual
  let ι : ℕ → Type := fun d =>
    {a : Option (Fin (r - 1)) // d = match a with
      | none => 0
      | some l => 2 * (l.val + 1)}
  let e : ∀ d, ι d → ↑(TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) d) :=
    fun d i => by
      rcases i with ⟨a, ha⟩
      cases a with
      | none =>
          have hd : d = 0 := by simpa using ha
          exact hd.symm ▸ TD.singularCohomologyZeroOne
      | some l =>
          have hd : d = 2 * (l.val + 1) := by simpa using ha
          exact hd.symm ▸
            ((cochainModelComparison ℚ TD (2 * (l.val + 1))).hom (pPow l.val))
  have hNonempty : Nonempty TD ↔ Nonempty (TZ × F) := by
    letI : ConnectedSpace F := hConnected
    obtain ⟨f₀⟩ : Nonempty F := inferInstance
    constructor
    · rintro ⟨d⟩
      exact ⟨(πTop.hom d, f₀)⟩
    · rintro ⟨⟨b, f⟩⟩
      have hb : b ∈ ⋃ i, U i := by rw [hCover]; exact Set.mem_univ b
      rcases Set.mem_iUnion.mp hb with ⟨j, hj⟩
      rcases hTrivial j with ⟨e, -⟩
      exact ⟨(e.inv ⟨⟨b, hj⟩, f⟩).val⟩
  have hChart (i : Fin m) :
      ∃ t : Bundle.Trivialization F πTop.hom, t.baseSet = U i := by
    obtain ⟨e, he⟩ := hTrivial i
    exact local_trivialization_power_basis_surjective_local_chart
      πTop F (U i) (hOpen i) ⟨TopCat.homeoOfIso e, fun x => Subtype.ext (he x)⟩ hNonempty
  let t : Fin m → Bundle.Trivialization F πTop.hom := fun i => Classical.choose (hChart i)
  have ht (i : Fin m) : (t i).baseSet = U i := Classical.choose_spec (hChart i)
  have hPow' : ∀ z : TZ, ∀ l : Fin (r - 1),
      cohomologyMap ℚ (2 * (l.val + 1))
        (TopCat.ofHom (ContinuousMap.subtypeVal {x : TD | πTop.hom x = z}))
        (localTrivRationalCohomologyPowers TD p l.val) ≠ 0 := by
    intro z l
    rw [localTrivRationalCohomologyPowers_apply]
    exact hPow z l
  have hBasis : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ z (hz : z ∈ (t i).baseSet),
      ∀ d ≤ deg,
        LinearIndependent ℚ (fun j : {a : Fin r // d = 2 * a.val} => TopCat.singularCohomologyMap
          ((t i).fiberInclusion hz) d (localTrivLerayHirschClasses TD p r d j)) ∧
        ⊤ ≤ Submodule.span ℚ (Set.range fun j : {a : Fin r // d = 2 * a.val} =>
          TopCat.singularCohomologyMap ((t i).fiberInclusion hz) d
            (localTrivLerayHirschClasses TD p r d j)) := by
    intro i _ z hz d hd
    exact local_trivialization_power_basis_surjective_fiber_basis πTop p r hr F (U i)
      (t i) (ht i) hConnected hFinite hDim (hTrivial i) hPow' deg z hz d hd
  have hcover : (⋃ i ∈ (Finset.univ : Finset (Fin m)), (t i).baseSet) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro z
    have hz : z ∈ ⋃ i, U i := by rw [hCover]; exact Set.mem_univ z
    rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
    simp only [Set.mem_iUnion, Finset.mem_univ, true_and]
    exact ⟨i, by simpa [ht i] using hi⟩
  letI : ∀ d, Projective
      (((singularHomologyFunctor (ModuleCat ℚ) d).obj (ModuleCat.of ℚ ℚ)).obj F) :=
    hFprojective
  have hLH : Function.Bijective (TopCat.lerayHirsch πTop deg
      (localTrivLerayHirschClasses TD p r)) :=
    TopCat.lerayHirsch_bijective_of_trivializations
      (p := πTop) (localTrivLerayHirschClasses TD p r) (Finset.univ : Finset (Fin m)) t hcover deg
      (fun d _ => hFfinite d) hBasis deg le_rfl
  let φ : ∀ d, {a : Fin r // d = 2 * a.val} → ι d := fun d j =>
    match h : j.1.val with
    | 0 => ⟨none, by simpa [h] using j.2⟩
    | k + 1 => ⟨some ⟨k, by have := j.1.isLt; omega⟩, by simpa [h] using j.2⟩
  have hφ : ∀ d (j : {a : Fin r // d = 2 * a.val}),
      e d (φ d j) = localTrivLerayHirschClasses TD p r d j := by
    rintro d ⟨⟨n, hn⟩, rfl⟩
    rw [localTrivLerayHirschClasses_apply]
    cases n with
    | zero =>
      change e 0 ⟨none, rfl⟩ = _
      dsimp only [e]
      rw [TopCat.singularCohomologyZeroOne_def]
      exact (singularCohomologyCupPower TD ((cochainModelComparison ℚ TD 2).hom p)).2.1.symm
    | succ k =>
      have hk : k < r - 1 := by omega
      change e (2 * (k + 1)) ⟨some ⟨k, hk⟩, rfl⟩ = _
      dsimp only [e]
      have hp : pPow k = localTrivRationalCohomologyPowers TD p k :=
        (localTrivRationalCohomologyPowers_apply TD p k).symm
      rw [hp, localTrivRationalCohomologyPowers_eq]
      have hinv : (cochainModelComparison ℚ TD (2 * (k + 1))).hom
          ((cochainModelComparison ℚ TD (2 * (k + 1))).inv
            ((singularCohomologyCupPower TD ((cochainModelComparison ℚ TD 2).hom p)).1 (k + 1))) =
          (singularCohomologyCupPower TD ((cochainModelComparison ℚ TD 2).hom p)).1 (k + 1) := by
        simp
      exact hinv
  let reindex :
      (DirectSum (Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = deg}, {a : Fin r // pq.val.1 = 2 * a.val})
          (fun j => TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j.1.val.2)) →ₗ[ℚ]
      (DirectSum (Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = deg}, ι pq.val.1)
          (fun j => TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j.1.val.2)) :=
    DirectSum.toModule ℚ _ _ fun j =>
      DirectSum.lof ℚ (Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = deg}, ι pq.val.1)
        (fun k => TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k.1.val.2)
        ⟨j.1, φ j.1.val.1 j.2⟩
  have hReindex :
      (TopCat.lerayHirsch πTop deg e).comp reindex =
        TopCat.lerayHirsch πTop deg (localTrivLerayHirschClasses TD p r) := by
    apply DirectSum.linearMap_ext ℚ
    rintro ⟨⟨⟨d, q⟩, hdq⟩, j⟩
    ext v
    simp only [LinearMap.comp_apply, reindex, DirectSum.toModule_lof]
    have h1 := TopCat.lerayHirsch_lof πTop deg e d q hdq (φ d j) v
    have h2 := TopCat.lerayHirsch_lof πTop deg (localTrivLerayHirschClasses TD p r) d q hdq j v
    exact (h1.trans (by rw [hφ d j])).trans h2.symm
  have hRange := local_trivialization_power_basis_surjective_lh_range πTop r deg pPow
  intro qterm
  intro y
  obtain ⟨x, hx⟩ := hLH.2 ((cochainModelComparison ℚ TD deg).hom y)
  obtain ⟨c, hc⟩ := hRange (reindex x)
  refine ⟨c, ?_⟩
  apply (cochainModelComparison ℚ TD deg).toLinearEquiv.injective
  have hx' : TopCat.lerayHirsch πTop deg e (reindex x) = (cochainModelComparison ℚ TD deg).hom y := by
    have := LinearMap.congr_fun hReindex x
    simpa [LinearMap.comp_apply] using this.trans hx
  exact hc.trans hx'

end HodgeAtoms
