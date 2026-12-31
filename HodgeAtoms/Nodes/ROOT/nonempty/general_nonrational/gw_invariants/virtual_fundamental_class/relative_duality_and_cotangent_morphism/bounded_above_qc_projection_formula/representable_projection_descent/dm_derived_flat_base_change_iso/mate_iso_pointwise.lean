module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.mate_equiv_app_is_iso_of_equivalences

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe v₁ v₂ v₃ v₄ v₁' v₂' v₃' v₄' u₁ u₂ u₃ u₄ u₁' u₂' u₃' u₄'

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] {F : Type u₄} [Category.{v₄} F]
  {C' : Type u₁'} [Category.{v₁'} C'] {D' : Type u₂'} [Category.{v₂'} D']
  {E' : Type u₃'} [Category.{v₃'} E'] {F' : Type u₄'} [Category.{v₄'} F']
  {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
  {G' : C' ⥤ E'} {H' : D' ⥤ F'} {L₁' : C' ⥤ D'} {R₁' : D' ⥤ C'} {L₂' : E' ⥤ F'} {R₂' : F' ⥤ E'}
  (eC : C ⥤ C') (eD : D ⥤ D') (eE : E ⥤ E') (eF : F ⥤ F')
  [eC.IsEquivalence] [eD.IsEquivalence] [eE.IsEquivalence] [eF.IsEquivalence]
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₁' : L₁' ⊣ R₁') (adj₂' : L₂' ⊣ R₂')
  (ιG : G ⋙ eE ≅ eC ⋙ G')
  (ιH : H ⋙ eF ≅ eD ⋙ H')
  (ιL₁ : L₁ ⋙ eD ≅ eC ⋙ L₁')
  (ιL₂ : L₂ ⋙ eF ≅ eE ⋙ L₂')
  (α : TwoSquare G L₁ L₂ H) (α' : TwoSquare G' L₁' L₂' H')

theorem mateIso_of_pointwise_equivalence_square
    (hα : ∀ x, eF.map (α.app x) ≫ ιH.hom.app (L₁.obj x) ≫ H'.map (ιL₁.hom.app x) =
      ιL₂.hom.app (G.obj x) ≫ L₂'.map (ιG.hom.app x) ≫ α'.app (eC.obj x))
    (d : D) (h : IsIso ((mateEquiv adj₁' adj₂' α').app (eD.obj d))) :
    IsIso ((mateEquiv adj₁ adj₂ α).app d) := by
  refine (mateEquiv_app_isIso_iff_of_equivalences eC.asEquivalence eD.asEquivalence
    eE.asEquivalence eF.asEquivalence adj₁ adj₂ adj₁' adj₂' ιG ιH ιL₁ ιL₂ α α' ?_ d).mpr h
  apply NatTrans.ext
  funext x
  simp only [NatTrans.comp_app, Functor.comp_obj, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id]
  exact hα x

end HodgeAtoms.Stack
