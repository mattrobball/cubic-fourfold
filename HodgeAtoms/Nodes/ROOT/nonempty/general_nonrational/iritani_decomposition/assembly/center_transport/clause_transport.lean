module

public import Mathlib.Data.Prod.Basic

public section

namespace HodgeAtoms

/-- Transport of the two parameter-direction clauses of the connection equation along a
conjugation `e` of the centre cohomology factor and a naturality equation for the isomorphism
`Ψ` of decomposition data. -/
theorem centerTransport_parameter_clauses
    {HX HXt HC HZ : Type*} {K Ξ J : Type*}
    (e : HC → HZ)
    (Ψ : HXt → HX × (J → HZ)) (Ψ₀ : HXt → HX × (J → HC))
    (PX PX' : (K → HX → HX) × (Ξ → HX → HX))
    (PXt PXt' : (K → HXt → HXt) × (Ξ → HXt → HXt))
    (PZ : J → (K → HC → HC) × (Ξ → HC → HC))
    (PZ' : J → (K → HZ → HZ) × (Ξ → HZ → HZ))
    (hΨ : ∀ x, Ψ x = ((Ψ₀ x).1, fun j => e ((Ψ₀ x).2 j)))
    (hbulk : ∀ k f, Ψ₀ (PXt.1 k f) = (PX.1 k (Ψ₀ f).1,
      fun j => (PZ j).1 k ((Ψ₀ f).2 j)))
    (hdiv : ∀ ξ f, Ψ₀ (PXt.2 ξ f) = (PX.2 ξ (Ψ₀ f).1,
      fun j => (PZ j).2 ξ ((Ψ₀ f).2 j)))
    (hX : PX' = PX) (hXt : PXt' = PXt)
    (hZ₁ : ∀ j k f, (PZ' j).1 k (e f) = e ((PZ j).1 k f))
    (hZ₂ : ∀ j ξ f, (PZ' j).2 ξ (e f) = e ((PZ j).2 ξ f)) :
    (∀ k f, Ψ (PXt'.1 k f) = (PX'.1 k (Ψ f).1,
      fun j => (PZ' j).1 k ((Ψ f).2 j))) ∧
    (∀ ξ f, Ψ (PXt'.2 ξ f) = (PX'.2 ξ (Ψ f).1,
      fun j => (PZ' j).2 ξ ((Ψ f).2 j))) := by
  constructor
  · intro k f
    have hR : Ψ f = ((Ψ₀ f).1, fun j => e ((Ψ₀ f).2 j)) := hΨ f
    have h1 : (Ψ f).1 = (Ψ₀ f).1 := by rw [hR]
    have h2 : ∀ j, (Ψ f).2 j = e ((Ψ₀ f).2 j) := fun j => by rw [hR]
    calc Ψ (PXt'.1 k f)
        = ((Ψ₀ (PXt'.1 k f)).1,
            fun j => e ((Ψ₀ (PXt'.1 k f)).2 j)) := hΨ _
      _ = ((Ψ₀ (PXt.1 k f)).1,
            fun j => e ((Ψ₀ (PXt.1 k f)).2 j)) := by rw [hXt]
      _ = (PX.1 k (Ψ₀ f).1,
            fun j => e ((PZ j).1 k ((Ψ₀ f).2 j))) := by rw [hbulk k f]
      _ = (PX'.1 k (Ψ f).1,
            fun j => (PZ' j).1 k ((Ψ f).2 j)) := by
          apply Prod.ext
          · rw [h1, hX]
          · funext j
            show e ((PZ j).1 k ((Ψ₀ f).2 j)) = (PZ' j).1 k ((Ψ f).2 j)
            rw [h2 j]
            exact (hZ₁ j k ((Ψ₀ f).2 j)).symm
  · intro ξ f
    have hR : Ψ f = ((Ψ₀ f).1, fun j => e ((Ψ₀ f).2 j)) := hΨ f
    have h1 : (Ψ f).1 = (Ψ₀ f).1 := by rw [hR]
    have h2 : ∀ j, (Ψ f).2 j = e ((Ψ₀ f).2 j) := fun j => by rw [hR]
    calc Ψ (PXt'.2 ξ f)
        = ((Ψ₀ (PXt'.2 ξ f)).1,
            fun j => e ((Ψ₀ (PXt'.2 ξ f)).2 j)) := hΨ _
      _ = ((Ψ₀ (PXt.2 ξ f)).1,
            fun j => e ((Ψ₀ (PXt.2 ξ f)).2 j)) := by rw [hXt]
      _ = (PX.2 ξ (Ψ₀ f).1,
            fun j => e ((PZ j).2 ξ ((Ψ₀ f).2 j))) := by rw [hdiv ξ f]
      _ = (PX'.2 ξ (Ψ f).1,
            fun j => (PZ' j).2 ξ ((Ψ f).2 j)) := by
          apply Prod.ext
          · rw [h1, hX]
          · funext j
            show e ((PZ j).2 ξ ((Ψ₀ f).2 j)) = (PZ' j).2 ξ ((Ψ f).2 j)
            rw [h2 j]
            exact (hZ₂ j ξ ((Ψ₀ f).2 j)).symm

/-- Transport of the `z`-direction clause of the connection equation along a conjugation `e`
of the centre cohomology factor and a naturality equation for the isomorphism `Ψ` of
decomposition data. -/
theorem centerTransport_z_clause
    {HX HXt HC HZ : Type*} {J : Type*}
    (e : HC → HZ)
    (Ψ : HXt → HX × (J → HZ)) (Ψ₀ : HXt → HX × (J → HC))
    (zXt zXt' : HXt → HXt) (zX zX' : HX → HX)
    (zZ : J → HC → HC) (zZ' : J → HZ → HZ)
    (hΨ : ∀ x, Ψ x = ((Ψ₀ x).1, fun j => e ((Ψ₀ x).2 j)))
    (hz : ∀ f, Ψ₀ (zXt f) = (zX (Ψ₀ f).1,
      fun j => zZ j ((Ψ₀ f).2 j)))
    (hXt : ∀ f, zXt' f = zXt f)
    (hX : ∀ f, zX' f = zX f)
    (hZ : ∀ j y, zZ' j (e y) = e (zZ j y)) :
    ∀ f, Ψ (zXt' f) = (zX' (Ψ f).1,
      fun j => zZ' j ((Ψ f).2 j)) := by
  intro f
  have hR : Ψ f = ((Ψ₀ f).1, fun j => e ((Ψ₀ f).2 j)) := hΨ f
  have h1 : (Ψ f).1 = (Ψ₀ f).1 := by rw [hR]
  have h2 : ∀ j, (Ψ f).2 j = e ((Ψ₀ f).2 j) := fun j => by rw [hR]
  calc Ψ (zXt' f)
      = ((Ψ₀ (zXt' f)).1, fun j => e ((Ψ₀ (zXt' f)).2 j)) := hΨ _
    _ = ((Ψ₀ (zXt f)).1, fun j => e ((Ψ₀ (zXt f)).2 j)) := by rw [hXt f]
    _ = (zX (Ψ₀ f).1, fun j => e (zZ j ((Ψ₀ f).2 j))) := by rw [hz f]
    _ = (zX' (Ψ f).1, fun j => zZ' j ((Ψ f).2 j)) := by
        apply Prod.ext
        · rw [h1, ← hX (Ψ₀ f).1]
        · funext j
          show e (zZ j ((Ψ₀ f).2 j)) = zZ' j ((Ψ f).2 j)
          rw [h2 j]
          exact (hZ j ((Ψ₀ f).2 j)).symm

end HodgeAtoms
