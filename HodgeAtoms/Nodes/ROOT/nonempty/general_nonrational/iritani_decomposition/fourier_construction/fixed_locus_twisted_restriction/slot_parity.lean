module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slot_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_insert
public section
open CategoryTheory
open scoped MonObj
set_option backward.isDefEq.respectTransparency false
namespace HodgeAtoms
local notation "Poly(" X ")" => Polynomial (OrdinaryCohomologyRing X ℂ)
set_option quotPrecheck false in
local notation "θ(" X ")" => (ordinaryCohomologyParity X).toRingEquiv.toRingHom

/-- Moving the occupied entries to the front leaves one test in the common
source ring, independent of the realization and of the chosen homogeneous
entries of the specified parities. -/
theorem bigJFixed_slot_parity {R : Type} [TopologicalSpace R] {n s : ℕ}
    (u : Fin n ↪ Fin s) (d : Fin n → ℕ) (free : Fin s → Poly(R)) :
    ∃ z : Poly(R), ∀ {H : Type} [TopologicalSpace H] (F : Poly(R) →+* Poly(H))
      (A : Fin n → Poly(H)) (w : Fin s → Poly(H)),
      (∀ p, F (p.map θ(R)) = (F p).map θ(H)) →
      (∀ i, (A i).map θ(H) = (-1 : ℂ)^d i • A i) →
      (∀ i, w (u i) = A i) →
      (∀ j, j ∉ Set.range u → w j = F (free j)) →
      (List.ofFn w).prod = (List.ofFn A).prod * F z := by
  let t (X : Type) [TopologicalSpace X] (i : Fin n) : Poly(X) →+* Poly(X) :=
    if Even (d i) then RingHom.id _ else Polynomial.mapRingHom θ(X)
  let ε (i j : Fin n) : ℤ := if Even (d i) then 1 else (-1)^d j
  obtain ⟨z,hz⟩ := bigJFixed_slot_factor u (t R) ε (fun _ => 1) free
  refine ⟨z,?_⟩
  intro H _ F A w hf ha hw hfree
  refine hz F (t H) A w ?_ ?_ ?_ (fun i => (hw i).trans (one_smul ℤ _).symm) hfree
  · intro i p
    unfold t
    split
    · rfl
    · exact (hf p).symm
  · intro i p
    rw [bigJFixed_polynomial_comm H (A i) (t H i p) (d i) (ha i)]
    unfold t
    split
    · rfl
    · change p * A i = (p.map θ(H)).map θ(H) * A i
      rw [Polynomial.map_map]
      have inv : (θ(H)).comp θ(H) = RingHom.id _ := by
        apply RingHom.ext
        intro x
        change ordinaryCohomologyParity H (ordinaryCohomologyParity H x) = x
        induction x using DirectSum.induction_on with
        | zero => simp
        | add a b h₁ h₂ => rw [map_add,map_add,h₁,h₂]
        | of n a =>
          rw [ordinaryCohomologyParity_of,map_smul,ordinaryCohomologyParity_of]
          rcases Nat.even_or_odd n with hn | hn
          · rw [hn.neg_one_pow,one_smul,one_smul]
          · rw [hn.neg_one_pow,neg_one_smul,neg_one_smul,neg_neg]
      rw [inv,Polynomial.map_id]
  · intro i j
    unfold t ε
    split
    · exact (one_smul ℤ _).symm
    · change (A j).map θ(H) = _
      rw [ha]
      rcases Nat.even_or_odd (d j) with h | h
      · rw [h.neg_one_pow,h.neg_one_pow,one_smul,one_smul]
      · rw [h.neg_one_pow,h.neg_one_pow,neg_one_smul,neg_one_smul]
end HodgeAtoms
