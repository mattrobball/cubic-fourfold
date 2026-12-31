module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib
public import TauCeti.Algebra.Homology.TotalComplex.UpNat

public section

open CategoryTheory Limits HomologicalComplex

namespace HodgeAtoms

/-- A cochain bicomplex indexed by `ℕ × ℕ` in an abelian category has its first-quadrant total
complex for the sum total-complex shape. -/
@[blueprint "first_quadrant_upNat_has_total"]
theorem firstQuadrantUpNatHasTotal
    {A : Type u} [Category.{v} A] [Abelian A]
    (K : HomologicalComplex₂ A (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [TotalComplexShape (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)] :
    HomologicalComplex₂.HasTotal K (ComplexShape.up ℕ) := by
  intro n
  have hstep₁ : ∀ p q : ℕ,
      ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          ⟨p + 1, q⟩ =
        ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          ⟨p, q⟩ + 1 := by
    intro p q
    have h := ComplexShape.next_π₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (ComplexShape.up_mk p (p + 1) rfl) q
    have hn : (ComplexShape.up ℕ).next
        (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          ⟨p, q⟩) =
        ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          ⟨p, q⟩ + 1 :=
      ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)
    omega
  have hstep₂ : ∀ p q : ℕ,
      ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          ⟨p, q + 1⟩ =
        ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          ⟨p, q⟩ + 1 := by
    intro p q
    have h := ComplexShape.next_π₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) p
      (ComplexShape.up_mk q (q + 1) rfl)
    have hn : (ComplexShape.up ℕ).next
        (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          ⟨p, q⟩) =
        ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          ⟨p, q⟩ + 1 :=
      ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)
    omega
  have hπ : ∀ p q : ℕ,
      ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          ⟨p, q⟩ =
        ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          ⟨0, 0⟩ + p + q := by
    intro p q
    induction p with
    | zero =>
      induction q with
      | zero => simp
      | succ q ih =>
        rw [hstep₂ 0 q, ih]
        omega
    | succ p ih =>
      rw [hstep₁ p q, ih]
      omega
  haveI : HasFiniteCoproducts A := inferInstance
  haveI : Finite ((ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (ComplexShape.up ℕ)) ⁻¹' {n}) :=
    Finite.of_injective (fun x :
        (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          (ComplexShape.up ℕ)) ⁻¹' {n} =>
      ((⟨x.1.1, by
          have hx : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
              (ComplexShape.up ℕ) ⟨x.1.1, x.1.2⟩ = n := x.2
          rw [hπ x.1.1 x.1.2] at hx
          omega⟩ : Fin (n + 1)),
       (⟨x.1.2, by
          have hx : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
              (ComplexShape.up ℕ) ⟨x.1.1, x.1.2⟩ = n := x.2
          rw [hπ x.1.1 x.1.2] at hx
          omega⟩ : Fin (n + 1)))) (by
      intro a b hab
      have hp : a.1.1 = b.1.1 := congrArg Fin.val (congrArg Prod.fst hab)
      have hq : a.1.2 = b.1.2 := congrArg Fin.val (congrArg Prod.snd hab)
      have hpair : a.1 = b.1 := Prod.ext hp hq
      exact Subtype.ext hpair)
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin
    ((ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (ComplexShape.up ℕ)) ⁻¹' {n})
  haveI : HasColimitsOfShape (Discrete
      ((ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
        (ComplexShape.up ℕ)) ⁻¹' {n})) A :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence e.symm)
  infer_instance

end HodgeAtoms
