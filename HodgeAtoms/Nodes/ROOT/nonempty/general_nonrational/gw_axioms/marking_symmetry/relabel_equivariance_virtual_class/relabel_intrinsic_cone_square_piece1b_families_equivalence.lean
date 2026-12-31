module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.marked_curve_family_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_families
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex.api

/-!
# The reindexing of a fibre of marked curve families is an equivalence

`markedCurveFamiliesReindex n σ` permutes the relative markings of a marked curve family by
`σ`. On the fibre over a fixed scheme `T` its underlying functor is
`MarkedCurveSections.reindexFibreFunctor σ T`; this file shows that functor is an equivalence,
with inverse `MarkedCurveSections.reindexFibreFunctor σ.symm T`. This is the families-level
input to the equivalence step of `markedCurveStackReindex n σ`.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry Limits Opposite

namespace HodgeAtoms.Stack

universe u

/-- The functor reindexing the markings of an `n`-marked curve family over `T` by `σ` is an
equivalence of the fibre category, with inverse reindexing by `σ⁻¹`. -/
lemma markedCurveFamiliesReindex_isEquivalence (n : ℕ) (σ : Equiv.Perm (Fin n))
    (T : Scheme.{u}) :
    ((markedCurveFamiliesReindex n σ).app ⟨op T⟩).toFunctor.IsEquivalence := by
  have objEq : ∀ (τ : Equiv.Perm (Fin n)) (X : (markedCurveFamilies.{u} n).obj ⟨op T⟩),
      (MarkedCurveSections.reindexFibreFunctor τ.symm T).obj
        ((MarkedCurveSections.reindexFibreFunctor τ T).obj X) = X := by
    intro τ X
    rw [MarkedCurveSections.reindexFibreFunctor_obj,
      MarkedCurveSections.reindexFibreFunctor_obj]
    cases X with
    | mk X hX =>
      cases X with
      | mk F =>
        congr 1
        congr 1
        exact MarkedCurveFamily.reindex_symm_reindex τ F
  have natIso : ∀ (τ : Equiv.Perm (Fin n)),
      MarkedCurveSections.reindexFibreFunctor τ T ⋙
          MarkedCurveSections.reindexFibreFunctor τ.symm T ≅
        𝟭 ((markedCurveFamilies.{u} n).obj ⟨op T⟩) := by
    intro τ
    refine NatIso.ofComponents (fun X => eqToIso (objEq τ X)) (fun {X Y} φ => ?_)
    apply markedCurveFamilies_hom_ext
    simp only [eqToIso.hom]
    rw [CategoryTheory.Functor.comp_map]
    rw [markedCurveFamilies_comp_left_hom, markedCurveFamilies_comp_left_hom]
    erw [MarkedCurveSections.reindexFibreFunctor_map_left_hom,
      MarkedCurveSections.reindexFibreFunctor_map_left_hom]
    rw [markedCurveFamilies_eqToHom_left_hom, markedCurveFamilies_eqToHom_left_hom]
    simp only [eqToHom_trans, eqToHom_refl, Category.comp_id,
      Category.assoc, CategoryTheory.Functor.id_map]
    rw [← Category.assoc, eqToHom_trans]
  have hEquip : MarkedCurveSections.reindexFibreFunctor σ T ⋙
        MarkedCurveSections.reindexFibreFunctor σ.symm T ≅
        𝟭 ((markedCurveFamilies.{u} n).obj ⟨op T⟩) := natIso σ
  have hEquip' : MarkedCurveSections.reindexFibreFunctor σ.symm T ⋙
        MarkedCurveSections.reindexFibreFunctor σ T ≅
        𝟭 ((markedCurveFamilies.{u} n).obj ⟨op T⟩) := by
    have h := natIso σ.symm
    rw [Equiv.symm_symm] at h
    exact h
  rw [markedCurveFamiliesReindex_app, CategoryTheory.Functor.toCatHom_toFunctor]
  exact (CategoryTheory.Equivalence.mk (MarkedCurveSections.reindexFibreFunctor σ T)
    (MarkedCurveSections.reindexFibreFunctor σ.symm T)
    hEquip.symm hEquip').isEquivalence_functor

end HodgeAtoms.Stack
