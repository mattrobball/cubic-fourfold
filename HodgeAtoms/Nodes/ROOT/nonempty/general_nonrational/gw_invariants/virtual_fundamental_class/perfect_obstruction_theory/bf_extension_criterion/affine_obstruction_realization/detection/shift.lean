module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Shift.Adjunction
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection

open CategoryTheory
namespace HodgeAtoms.Stack

universe u v w

/-- Use the left adjoint's shift comparison and the shift of the evaluation itself. -/
public theorem degreeOne_shifted_evaluation_injective
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {D : Type*} [Category* D] [HasShift D ℤ]
    {F : DerivedCategory.{w} C ⥤ D} {G : D ⥤ DerivedCategory.{w} C} (adj : F ⊣ G)
    [F.CommShift ℤ] (L M : DerivedCategory.{w} C) [L.IsLE 0] [M.IsLE 0] [M.IsGE 0]
    {N : D} [(G.obj N).IsGE 0] (k : F.obj M ⟶ N)
    (hu : IsIso ((DerivedCategory.homologyFunctor C 0).map (adj.homEquiv _ _ k))) :
    Function.Injective (fun ξ : L ⟶ M⟦(1 : ℤ)⟧ =>
      F.map ξ ≫ (F.commShiftIso (1 : ℤ)).hom.app M ≫ k⟦(1 : ℤ)⟧') := by
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  let s := (G.commShiftIso (1 : ℤ)).symm.app N
  have ht : (adj.homEquiv _ _).symm ((adj.homEquiv _ _ k)⟦(1 : ℤ)⟧' ≫ s.hom) =
      (F.commShiftIso (1 : ℤ)).hom.app M ≫ k⟦(1 : ℤ)⟧' := by
    apply (adj.homEquiv _ _).injective
    rw [Equiv.apply_symm_apply, ← cancel_mono s.inv, Category.assoc, s.hom_inv_id]
    refine (Category.comp_id ((adj.homEquiv _ _ k)⟦(1 : ℤ)⟧')).trans ?_
    change _ = _ ≫ (G.commShiftIso (1 : ℤ)).hom.app N
    erw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp,
      adj.shift_unit_app, G.map_comp]
    simp only [Category.assoc]
    erw [G.commShiftIso_hom_naturality k (1 : ℤ)]
  have hi := degreeOne_pullback_evaluation_injective adj L M (adj.homEquiv _ _ k) hu s
  simp only [ht] at hi
  exact hi

end HodgeAtoms.Stack
