module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

namespace HodgeAtoms

/-- For additive `φ : N → A` and `e : N → ℤ`, the formula `x ↦ (φ x, 0, -e x, e x)` is an
additive map into `A ⊕ ℤ³`, injective when `x ↦ (φ x, e x)` is, with its two splittings. It lands in
`Q + ℕ(0, 0, 1, -1) + ℕ(0, 0, 0, 1)` when `(φ x, 0, -e x, 0) ∈ Q` for `e x ≥ 0` and
`(φ x, 0) ∈ Q` for `e x < 0`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.exceptional_cone_coordinates"]
theorem exceptionalConeCoordinates
    {A N : Type} [AddCommGroup A] [AddCommGroup N]
    (Q : AddSubmonoid (A × (Fin 3 → ℤ))) (φ : N →+ A) (e : N →+ ℤ) :
    ∃ j : N →+ A × (Fin 3 → ℤ),
      (∀ x, j x = (φ x, ![0, -e x, e x])) ∧
      (Function.Injective (fun x => (φ x, e x)) → Function.Injective j) ∧
      (∀ x, j x = (φ x, ![0, -e x, 0]) + (0, ![0, 0, e x])) ∧
      (∀ x, j x = (φ x, 0) + (0, ![0, -e x, e x])) ∧
      ∀ x, ((0 ≤ e x → (φ x, ![0, -e x, 0]) ∈ Q) ∧ (e x < 0 → (φ x, (0 : Fin 3 → ℤ)) ∈ Q)) →
        j x ∈ Q ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔
          AddSubmonoid.closure {(0, ![0, 0, 1])} := by
  let j : N →+ A × (Fin 3 → ℤ) :=
    { toFun := fun x => (φ x, ![0, -e x, e x])
      map_zero' := Prod.ext (map_zero φ) (by
        funext i
        fin_cases i <;> simp)
      map_add' := fun a b => Prod.ext (map_add φ _ _) (by
        funext i
        fin_cases i <;> simp
        ring) }
  have h0 : ∀ x, j x = (φ x, ![0, -e x, 0]) + (0, ![0, 0, e x]) := by
    intro x
    refine Prod.ext (by simp [j]) ?_
    funext i
    fin_cases i <;> simp [j]
  have h1 : ∀ x, j x = (φ x, 0) + (0, ![0, -e x, e x]) := by
    intro x
    refine Prod.ext (by simp [j]) ?_
    funext i
    fin_cases i <;> simp [j]
  have hinj : Function.Injective (fun x => (φ x, e x)) → Function.Injective j := by
    intro hp a b h
    have h1' : φ a = φ b := congrArg Prod.fst h
    have h2' : e a = e b := by
      simpa [j] using congrFun (congrArg Prod.snd h) 2
    exact hp (Prod.ext h1' h2')
  refine ⟨j, fun _ => rfl, hinj, h0, h1, fun x hx => ?_⟩
  set C : AddSubmonoid (A × (Fin 3 → ℤ)) := Q ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔
    AddSubmonoid.closure {(0, ![0, 0, 1])} with hC
  have hQ : Q ≤ C := le_sup_left.trans le_sup_left
  have hg1 : ((0, ![0, 1, -1]) : A × (Fin 3 → ℤ)) ∈ C :=
    AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure rfl))
  have hg2 : ((0, ![0, 0, 1]) : A × (Fin 3 → ℤ)) ∈ C :=
    AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure rfl)
  rcases le_or_gt 0 (e x) with h | h
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h
    have hs : ((0, ![0, 0, e x]) : A × (Fin 3 → ℤ)) = k • (0, ![0, 0, 1]) := by
      refine Prod.ext (by simp) ?_
      funext i
      fin_cases i <;> simp [hk]
    rw [h0, hs]
    exact C.add_mem (hQ (hx.1 h)) (C.nsmul_mem hg2 k)
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h.le)
    have he : e x = -(k : ℤ) := by omega
    have hs : ((0, ![0, -e x, e x]) : A × (Fin 3 → ℤ)) = k • (0, ![0, 1, -1]) := by
      refine Prod.ext (by simp) ?_
      funext i
      fin_cases i <;> simp [he]
    rw [h1, hs]
    exact C.add_mem (hQ (hx.2 h)) (C.nsmul_mem hg1 k)

end HodgeAtoms
