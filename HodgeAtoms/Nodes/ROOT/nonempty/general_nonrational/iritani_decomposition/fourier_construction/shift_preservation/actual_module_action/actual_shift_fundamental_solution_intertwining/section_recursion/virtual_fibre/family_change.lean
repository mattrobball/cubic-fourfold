module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.target_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.vertical_inclusion

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false

/-- Target change identifies the universal curves, with the prescribed postcomposition. -/
@[blueprint "HodgeAtoms.Stack.IsStableMapTargetChange.familyComparison"]
theorem IsStableMapTargetChange.familyComparison {B B' : Scheme.{0}} {Y : Over B} {Y' : Over B'}
    {b : B' ⟶ B} {u : Y'.left ⟶ Y.left} {n : ℕ}
    {α : sliceExtension (stableMapSlicePseudofunctor Y'.hom n) ⟶
      sliceExtension (stableMapSlicePseudofunctor Y.hom n)}
    (h : IsStableMapTargetChange Y Y' b u n α) :
    MarkedFamilyComparison (stableMapObjectProperty Y.hom n)
      (stableMapObjectProperty Y'.hom n) α (𝟙 _) u := by
  obtain ⟨r,hr,e,hn,hk⟩ := h.exists_comparison
  constructor
  dsimp only
  rw [CoGrothendieck.map_id_eq]
  refine ⟨e, fun f => hn f, fun x => ?_⟩
  let z := (CoGrothendieck.map α).obj x
  let a := z.fiber.property.trans x.fiber.property.symm
  have ha : (r.hom.app x).left = eqToHom a := by
    apply (cancel_mono (eqToHom x.fiber.property)).mp
    rw [eqToHom_trans]
    exact hr x
  refine ⟨a, ?_⟩
  have h := hk x
  rw [ha] at h
  exact h

/-- The inclusion of relative stable maps preserves the marked curve and target map. -/
@[blueprint "HodgeAtoms.Stack.verticalInclusion_comparison"]
theorem verticalInclusion_comparison {S B Y : Scheme.{0}} (p : Y ⟶ B) (b : B ⟶ S)
    (c : Y ⟶ S) (h : p ≫ b = c) (n : ℕ) (m : Fin n) :
    let a := verticalInclusion p b c h n m
    (∀ U, (a.app ⟨op U⟩).toFunctor.Full ∧ (a.app ⟨op U⟩).toFunctor.Faithful) ∧
    MarkedFamilyComparison (stableMapObjectProperty c n) (stableMapObjectProperty p n)
      a (𝟙 _) (𝟙 Y) := by
  subst c
  rw [verticalInclusion_rfl]
  have spec := (verticalStableMapComparison p b n m).choose_spec
  generalize (verticalStableMapComparison p b n m).choose = α at spec ⊢
  obtain ⟨ff,r,hr,e,hn,hk,_⟩ := spec
  refine ⟨ff, ?_⟩
  constructor
  dsimp only
  rw [CoGrothendieck.map_id_eq]
  refine ⟨e, fun f => hn f, fun x => ?_⟩
  let z := (CoGrothendieck.map α).obj x
  let a := z.fiber.property.trans x.fiber.property.symm
  have ha : (r.hom.app x).left = eqToHom a := by
    apply (cancel_mono (eqToHom x.fiber.property)).mp
    rw [eqToHom_trans]
    exact hr x
  have h := hk x
  rw [ha] at h
  refine ⟨a, h.1, h.2.1, ?_⟩
  rw [Category.comp_id]
  exact h.2.2

end HodgeAtoms.Stack
