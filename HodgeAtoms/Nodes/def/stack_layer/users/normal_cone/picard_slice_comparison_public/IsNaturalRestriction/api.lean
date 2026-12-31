module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsNaturalRestriction
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsNaturalRestriction

public section

open CategoryTheory

namespace HodgeAtoms.Stack.PicardStackDiagram

theorem isNaturalRestriction_def {B B' X X' D D' : Type*}
    [Category* B] [Category* B'] [Category* X] [Category* X']
    [Category* D] [Category* D']
    (k : B' ⥤ B) (R : X ⥤ X') (RD : D ⥤ D')
    {Q : X ⥤ D} {Q' : X' ⥤ D'} (e : Q ⋙ RD ≅ R ⋙ Q')
    {H : X → PicardStackDiagram B} {H' : X' → PicardStackDiagram B'}
    {h : ∀ K, (H K).Transition} {h' : ∀ K, (H' K).Transition}
    (F : LocalizedMaps H h Q.obj) (F' : LocalizedMaps H' h' Q'.obj)
    (η : ∀ K, ((H K).reindex k).Hom (H' (R.obj K))
      (reindexTransition k (h K)) (h' (R.obj K))) :
    IsNaturalRestriction k R RD e (@F) (@F') η =
      ((∀ K, IsEquivalence (P := (H K).reindex k) (Q := H' (R.obj K)) (η K)) ∧
        ∀ {K L} (f : Q.obj K ⟶ Q.obj L),
          let f' := e.inv.app K ≫ RD.map f ≫ e.hom.app L
          let reindexedMap := (@F K L f).reindex k
          let restrictedMap := @F' (R.obj K) (R.obj L) f'
          (reindexedMap.comp (η L)).IsIsomorphic ((η K).comp restrictedMap)) := by
  rfl

end HodgeAtoms.Stack.PicardStackDiagram
