module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic

@[expose] public section

open CategoryTheory Limits Functor

namespace HodgeAtoms

/-- Precomposing the source of a right Kan extension preserves its universal property
when precomposition is fully faithful on functors into the target category. -/
@[blueprint "right_kan_extension_precomp_fully_faithful"]
theorem isRightKanExtension_precomp_of_fullyFaithful
    {B C D H : Type*} [Category* B] [Category* C] [Category* D] [Category* H]
    {L : C ⥤ D} {F : C ⥤ H} {K : D ⥤ H}
    (α : L ⋙ K ⟶ F) [K.IsRightKanExtension α]
    (q : B ⥤ C) (hq : ((whiskeringLeft B C H).obj q).FullyFaithful) :
    K.IsRightKanExtension ((associator q L K).hom ≫ whiskerLeft q α) := by
  let W := (whiskeringLeft B C H).obj q
  let α' := (associator q L K).hom ≫ whiskerLeft q α
  let descend (G : D ⥤ H) (β : (q ⋙ L) ⋙ G ⟶ q ⋙ F) : L ⋙ G ⟶ F :=
    hq.preimage ((associator q L G).inv ≫ β)
  have descend_app (G : D ⥤ H) (β : (q ⋙ L) ⋙ G ⟶ q ⋙ F) (b : B) :
      (descend G β).app (q.obj b) = β.app b := by
    have h := congrArg (fun f : W.obj (L ⋙ G) ⟶ W.obj F => f.app b)
      (hq.map_preimage ((associator q L G).inv ≫ β))
    simpa [descend, W] using h
  change K.IsRightKanExtension α'
  constructor
  refine ⟨IsTerminal.ofUniqueHom (fun T => ?_) ?_⟩
  · refine CostructuredArrow.homMk (K.liftOfIsRightKanExtension α T.left
        (descend T.left T.hom)) ?_
    ext b
    change (K.liftOfIsRightKanExtension α T.left (descend T.left T.hom)).app
        (L.obj (q.obj b)) ≫ α'.app b = T.hom.app b
    simp only [α', NatTrans.comp_app, associator_hom_app, Category.id_comp, whiskerLeft_app]
    rw [liftOfIsRightKanExtension_fac_app, descend_app]
  · intro T f
    apply CostructuredArrow.hom_ext
    apply K.hom_ext_of_isRightKanExtension α
    change whiskerLeft L f.left ≫ α =
      whiskerLeft L (K.liftOfIsRightKanExtension α T.left (descend T.left T.hom)) ≫ α
    rw [liftOfIsRightKanExtension_fac]
    apply hq.map_injective
    ext b
    change f.left.app (L.obj (q.obj b)) ≫ α.app (q.obj b) = (descend T.left T.hom).app (q.obj b)
    rw [descend_app]
    have hf := congrArg (fun g : (q ⋙ L) ⋙ T.left ⟶ q ⋙ F => g.app b)
      (CostructuredArrow.w f)
    change f.left.app (L.obj (q.obj b)) ≫ α'.app b = T.hom.app b at hf
    simpa only [α', NatTrans.comp_app, associator_hom_app, Category.id_comp,
      whiskerLeft_app] using hf

end HodgeAtoms
