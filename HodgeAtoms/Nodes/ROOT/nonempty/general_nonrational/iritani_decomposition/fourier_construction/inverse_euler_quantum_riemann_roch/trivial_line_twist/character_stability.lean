module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.PowerSeries.ChernCharacter

public section
namespace HodgeAtoms
open MvPolynomial

/-- Positive character polynomials are unchanged by padding the Chern tuple by zeros.
The target need not be commutative, as the evaluations are given by ring maps. -/
theorem chernCharacterPolynomial_stable_of_le {R : Type*} [Ring R] {n m : ℕ} (hn : n ≤ m)
    (f : MvPolynomial (Fin n) ℚ →+* R) (g : MvPolynomial (Fin m) ℚ →+* R)
    (he : ∀ i : Fin n, f (X i) = g (X (i.castLE hn)))
    (hz : ∀ j : Fin m, n ≤ j.val → g (X j) = 0) {k : ℕ} (hk : k ≠ 0) :
    f (TauCeti.chernCharacterPolynomial n k) = g (TauCeti.chernCharacterPolynomial m k) := by
  induction hn with
  | refl =>
    have h : f = g := MvPolynomial.ringHom_ext
      (fun r => DFunLike.congr_fun (Subsingleton.elim (f.comp C) (g.comp C)) r) he
    rw [h]
  | @step m hm ih =>
    let g' : MvPolynomial (Fin m) ℚ →+* R := g.comp (rename Fin.castSucc).toRingHom
    have hg' (i : Fin m) : g' (X i) = g (X i.castSucc) := by simp [g']
    have hrec := ih g' (fun i => (he i).trans (hg' (i.castLE hm)).symm)
      (fun i hi => (hg' i).trans (hz i.castSucc hi))
    let x : Fin (m + 1) → MvPolynomial (Fin m) ℚ := Fin.snoc X 0
    have hx : g'.comp (aeval x).toRingHom = g := by
      refine MvPolynomial.ringHom_ext ?_ ?_
      · exact fun r => DFunLike.congr_fun
          (Subsingleton.elim ((g'.comp (aeval x).toRingHom).comp C) (g.comp C)) r
      · intro i
        change g' (aeval x (X i)) = g (X i)
        rw [aeval_X]
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [x, Fin.snoc_last, map_zero] using (hz (Fin.last m) hm).symm
        · simpa only [x, Fin.snoc_castSucc] using hg' j
    refine hrec.trans ?_
    have hpoly : aeval x (TauCeti.chernCharacterPolynomial (m + 1) k) =
        TauCeti.chernCharacterPolynomial m k := by
      rw [show x = Fin.snoc (X : Fin m → MvPolynomial (Fin m) ℚ) 0 from rfl,
        TauCeti.aeval_snoc_zero_chernCharacterPolynomial hk, aeval_X_left_apply]
    exact (congrArg g' hpoly).symm.trans (DFunLike.congr_fun hx _)

end HodgeAtoms
