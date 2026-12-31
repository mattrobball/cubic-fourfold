module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_algebra
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.map_domain
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.List.Basic

public noncomputable section

open Polynomial

namespace HodgeAtoms

/-- Let `HW` and `Hs` be modules over `Polynomial ℂ` and `ℂ` with perfect pairings `BW` and
`Bs`, let `res : HW →+ Hs` be surjective with `Bs (res x) (res y) = c * (BW x y).coeff s`,
let `ι : DW →+ Ds` be injective with `corS (ι d) k (xs.map res) (res y) =
c * (corW d k xs y).coeff s` for all `d k xs y`. Then `res` carries every level of the
genus-zero fundamental solution over `W` (for the bulk monomial `m.mapDomain e` over an order
embedding `e : J ↪o I`) to the corresponding level over `Ws` (for the monomial `m`). -/
theorem gfs_stage {HW Hs DW Ds J I : Type*} [AddCommGroup HW] [Module (Polynomial ℂ) HW]
    [AddCommGroup Hs] [Module ℂ Hs] [AddMonoid DW] [AddMonoid Ds] [DecidableEq DW]
    [DecidableEq Ds]
    [LinearOrder J] [LinearOrder I] (e : J ↪o I)
    (BW : HW ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) HW)
    (Bs : Hs ≃ₗ[ℂ] Module.Dual ℂ Hs)
    (corW : DW → ℕ → List HW → Module.Dual (Polynomial ℂ) HW)
    (corS : Ds → ℕ → List Hs → Module.Dual ℂ Hs)
    (res : HW →+ Hs) (hsurj : Function.Surjective res) (c : ℂ) (s : ℕ)
    (hP : ∀ x y, Bs (res x) (res y) = c * (BW x y).coeff s)
    (ι : DW →+ Ds) (hι : Function.Injective ι)
    (hC : ∀ d k xs y, corS (ι d) k (xs.map res) (res y) = c * (corW d k xs y).coeff s)
    (bulk : I → HW) (odd : I → Bool) (a : HW) (aOdd : Bool) (d : DW) (m : J →₀ ℕ) (j : ℕ) :
    res (genusZeroFundamentalSolution BW bulk odd corW a aOdd d (m.mapDomain e) j) =
      genusZeroFundamentalSolution Bs (fun x => res (bulk (e x))) (fun x => odd (e x)) corS
        (res a) aOdd (ι d) m j := by
  classical
  have hι0 : (ι d = 0) ↔ (d = 0) := by
    constructor
    · intro h; apply hι; rw [h, map_zero]
    · intro h; rw [h, map_zero]
  have hmap0 : (m.mapDomain e = 0) ↔ m = 0 := by
    constructor
    · intro h
      exact Finsupp.mapDomain_injective e.injective (by rw [h, Finsupp.mapDomain_zero])
    · intro h; subst h; exact Finsupp.mapDomain_zero
  cases j with
  | zero =>
    rw [genusZeroFundamentalSolution_zero, genusZeroFundamentalSolution_zero]
    by_cases h : d = 0 ∧ m = 0
    · have hdmap : d = 0 ∧ m.mapDomain e = 0 := ⟨h.1, hmap0.mpr h.2⟩
      have hi : ι d = 0 ∧ m = 0 := ⟨hι0.mpr h.1, h.2⟩
      rw [ite_eq_left hdmap, ite_eq_left hi]
    · have hdmap : ¬(d = 0 ∧ m.mapDomain e = 0) := fun hh => h ⟨hh.1, hmap0.mp hh.2⟩
      have hi : ¬(ι d = 0 ∧ m = 0) := fun hh => h ⟨hι0.mp hh.1, hh.2⟩
      rw [ite_eq_right hdmap, ite_eq_right hi, map_zero]
  | succ k =>
    rw [genusZeroFundamentalSolution_succ, genusZeroFundamentalSolution_succ]
    by_cases hdm : d = 0 ∧ m = 0
    · have hdmap : d = 0 ∧ m.mapDomain e = 0 := ⟨hdm.1, hmap0.mpr hdm.2⟩
      have hi : ι d = 0 ∧ m = 0 := ⟨hι0.mpr hdm.1, hdm.2⟩
      rw [ite_eq_left hdmap, ite_eq_left hi, map_zero]
    · have hdmap : ¬(d = 0 ∧ m.mapDomain e = 0) := fun hh => hdm ⟨hh.1, hmap0.mp hh.2⟩
      have hi : ¬(ι d = 0 ∧ m = 0) := fun hh => hdm ⟨hι0.mp hh.1, hh.2⟩
      rw [ite_eq_right hdmap, ite_eq_right hi]
      have hcnt : (m.mapDomain e).toMultiset.toList.countP odd =
          m.toMultiset.toList.countP (fun x => odd (e x)) :=
        (toMultiset_toList_countP_eq odd (m.mapDomain e)).trans
          ((toMultiset_countP_mapDomain e odd m).trans
            (toMultiset_toList_countP_eq (fun x => odd (e x)) m).symm)
      have hF : ∀ y, descendantBulkCoefficient (fun x => odd (e x)) m
          (fun word => corS (ι d) k (res a :: word.map fun x => res (bulk (e x)))) (res y) =
        c * ((descendantBulkCoefficient odd (m.mapDomain e)
          (fun word => corW d k (a :: word.map bulk)) y).coeff s) := by
        intro y
        have hdbc' : descendantBulkCoefficient odd (m.mapDomain e)
            (fun word => corW d k (a :: word.map bulk)) =
          descendantBulkCoefficient (odd ∘ e) m
            (fun w => corW d k (a :: (w.map e).map bulk)) :=
          descendantBulkCoefficient_mapDomain_strictMono ⇑e e.strictMono odd m _
        have hmap : ∀ w : List J, (a :: (w.map e).map bulk).map res =
            res a :: w.map (fun x => res (bulk (e x))) := by
          intro w
          simp [List.map_map, Function.comp]
        have h1 := descendantBulkCoefficient_map
          ((LinearMap.applyₗ (R := Polynomial ℂ) (M := HW) (M₂ := Polynomial ℂ) y).restrictScalars ℚ)
          (odd ∘ e) m (fun w => corW d k (a :: (w.map e).map bulk))
        simp only [LinearMap.restrictScalars_apply, LinearMap.applyₗ_apply_apply] at h1
        have h2 := descendantBulkCoefficient_map
          ((Polynomial.lcoeff ℂ s).restrictScalars ℚ)
          (odd ∘ e) m (fun w => corW d k (a :: (w.map e).map bulk) y)
        simp only [LinearMap.restrictScalars_apply, Polynomial.lcoeff_apply] at h2
        have h3 := descendantBulkCoefficient_map
          ((LinearMap.applyₗ (R := ℂ) (M := Hs) (M₂ := ℂ) (res y)).restrictScalars ℚ)
          (odd ∘ e) m (fun w => corS (ι d) k (res a :: w.map fun x => res (bulk (e x))))
        simp only [LinearMap.restrictScalars_apply, LinearMap.applyₗ_apply_apply] at h3
        have h4 := descendantBulkCoefficient_map
          ((LinearMap.mulLeft ℂ c).restrictScalars ℚ)
          (odd ∘ e) m (fun w => (corW d k (a :: (w.map e).map bulk) y).coeff s)
        simp only [LinearMap.restrictScalars_apply, LinearMap.mulLeft_apply] at h4
        have hC' : ∀ (w : List J), corS (ι d) k (res a :: w.map (fun x => res (bulk (e x)))) (res y) =
            c * (corW d k (a :: (w.map e).map bulk) y).coeff s := by
          intro w
          exact hmap w ▸ hC d k (a :: (w.map e).map bulk) y
        rw [hdbc']
        calc descendantBulkCoefficient (odd ∘ e) m
              (fun (w : List J) => corS (ι d) k (res a :: w.map fun x => res (bulk (e x)))) (res y)
            = descendantBulkCoefficient (odd ∘ e) m
              (fun (w : List J) => corS (ι d) k (res a :: w.map fun x => res (bulk (e x))) (res y)) := h3
          _ = descendantBulkCoefficient (odd ∘ e) m
              (fun w => c * (corW d k (a :: (w.map e).map bulk) y).coeff s) := by
              rw [funext hC']
          _ = c * descendantBulkCoefficient (odd ∘ e) m
              (fun w => (corW d k (a :: (w.map e).map bulk) y).coeff s) := h4.symm
          _ = c * (descendantBulkCoefficient (odd ∘ e) m
              (fun w => corW d k (a :: (w.map e).map bulk) y)).coeff s := by rw [← h2]
          _ = c * ((descendantBulkCoefficient (odd ∘ e) m
              (fun w => corW d k (a :: (w.map e).map bulk))) y).coeff s := by rw [← h1]
      have h1a := stage_symm BW Bs res hsurj c s hP _ _ hF
      rw [hcnt]
      by_cases ha : aOdd = true
      · rw [ite_eq_left ha]
        rcases Nat.even_or_odd (m.toMultiset.toList.countP fun x => odd (e x)) with he | ho
        · rw [Even.neg_one_pow he, Even.neg_one_pow he, one_smul, one_smul]
          exact h1a
        · rw [Odd.neg_one_pow ho, Odd.neg_one_pow ho, neg_one_smul, neg_one_smul, map_neg,
            h1a]
      · rw [ite_eq_right ha, pow_zero, pow_zero, one_smul, one_smul]
        exact h1a

end HodgeAtoms
