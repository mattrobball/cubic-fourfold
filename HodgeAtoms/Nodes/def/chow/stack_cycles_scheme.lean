module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_cycles
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
public import TauCeti.Topology.LocallyFinsupp.Comap

/-! # Cycles on the stack of a scheme

For a scheme `U`, the homeomorphism `U → |h_U|` identifies the `n`-cycles on the stack `h_U` with
TauCeti's `n`-cycles on `U`.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a scheme `U` and an integer `n`, composition with the homeomorphism
`StackPoints.ofScheme (𝟙 h_U) : U → |h_U|` is an isomorphism of groups from `Z_n(h_U)` onto
TauCeti's group `Chow.cyclesOfDimension U n` of `n`-cycles on `U`. -/
@[blueprint "def.chow.stack_cycles_scheme"]
theorem exists_addEquiv_cyclesOfDimension_schemeStack (U : Scheme.{u}) (n : ℤ) :
    ∃ e : cyclesOfDimension (schemeStack U) n ≃+ Chow.cyclesOfDimension U n,
      ∀ (α : cyclesOfDimension (schemeStack U) n) (y : U),
        (e α : AlgebraicCycle U ℤ) y =
          (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints (schemeStack U))) ℤ)
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) y) := by
  let e : U ≃ₜ StackPoints (schemeStack U) := (isHomeomorph_stackPointsOfScheme_id U).homeomorph
  have he : ∀ y : U, e y = StackPoints.ofScheme
      (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) y := fun y => rfl
  have hspec : ∀ x y : U, (e x ⤳ e y) ↔ (x ⤳ y) := fun x y => e.isInducing.specializes_iff
  letI : Preorder (StackPoints (schemeStack U)) := specializationPreorder (StackPoints (schemeStack U))
  let o : U ≃o StackPoints (schemeStack U) :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro x y
        exact hspec y x }
  have hheight : ∀ y : U,
      @Order.height _ (specializationPreorder (StackPoints (schemeStack U))) (e y)
        = @Order.height _ (specializationPreorder U) y :=
    fun y => Order.height_orderIso o y
  have mem_fwd : ∀ (α : Function.locallyFinsupp (StackPoints (schemeStack U)) ℤ),
      α ∈ cyclesOfDimension (schemeStack U) n →
      (Function.locallyFinsupp.comap (e : U → StackPoints (schemeStack U))
        e.continuous e.injective α) ∈ Chow.cyclesOfDimension U n := by
    intro α hα
    have hsupp : α.support ⊆
        {x | ∃ m : ℕ, @Order.height _ (specializationPreorder (StackPoints (schemeStack U))) x = m ∧
          (m : ℤ) = n} :=
      Function.locallyFinsuppWithin.mem_supported.mp hα
    rw [Chow.mem_cyclesOfDimension_iff, Function.locallyFinsupp.support_comap]
    intro y hy
    obtain ⟨m, hm, hmn⟩ := hsupp hy
    rw [Chow.mem_pointsOfDimension]
    exact ⟨m, (hheight y).symm.trans hm, hmn⟩
  have mem_bwd : ∀ (β : AlgebraicCycle U ℤ),
      β ∈ Chow.cyclesOfDimension U n →
      (Function.locallyFinsupp.comap (e.symm : StackPoints (schemeStack U) → U)
        e.symm.continuous e.symm.injective β) ∈ cyclesOfDimension (schemeStack U) n := by
    intro β hβ
    have hsupp : β.support ⊆ Chow.pointsOfDimension U n :=
      Chow.mem_cyclesOfDimension_iff.mp hβ
    apply Function.locallyFinsuppWithin.mem_supported.mpr
    rw [Function.locallyFinsupp.support_comap]
    intro ξ hξ
    obtain ⟨m, hm, hmn⟩ := Chow.mem_pointsOfDimension.mp (hsupp hξ)
    refine ⟨m, ?_, hmn⟩
    have h := hheight (e.symm ξ)
    simp only [Homeomorph.apply_symm_apply] at h
    rw [h]
    exact hm
  refine ⟨AddEquiv.mk (Equiv.mk
    (fun α => (⟨Function.locallyFinsupp.comap (e : U → StackPoints (schemeStack U))
      e.continuous e.injective α.1, mem_fwd α.1 α.2⟩ : Chow.cyclesOfDimension U n))
    (fun β => (⟨Function.locallyFinsupp.comap (e.symm : StackPoints (schemeStack U) → U)
      e.symm.continuous e.symm.injective β.1, mem_bwd β.1 β.2⟩ : cyclesOfDimension (schemeStack U) n))
    ?_ ?_) ?_, ?_⟩
  · intro α
    apply Subtype.ext
    ext ξ
    simp
  · intro β
    apply Subtype.ext
    ext y
    simp
  · intro α β
    apply Subtype.ext
    simp [Function.locallyFinsupp.comap_add]
  · intro α y
    simp [he]

end HodgeAtoms.Stack
