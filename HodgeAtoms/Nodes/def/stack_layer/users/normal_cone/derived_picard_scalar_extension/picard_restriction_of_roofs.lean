module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_localization
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsNaturalRestriction
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsNaturalRestriction.api

@[expose] public section

open CategoryTheory

namespace HodgeAtoms.Stack.PicardStackDiagram

/-- Naturality on the images of arrows before localization implies naturality on
right roofs, using the composition and equivalence laws of the representatives. -/
@[blueprint "picard_restriction_of_roofs"]
theorem isNaturalRestriction_of_roofs
    {B B' X X' D D' : Type*} [Category* B] [Category* B'] [Category* X] [Category* X']
    [Category* D] [Category* D']
    (k : B' ⥤ B) (R : X ⥤ X') (RD : D ⥤ D') {Q : X ⥤ D} {Q' : X' ⥤ D'}
    (e : Q ⋙ RD ≅ R ⋙ Q')
    {H : X → PicardStackDiagram B} {H' : X' → PicardStackDiagram B'}
    {h : ∀ K, (H K).Transition} {h' : ∀ K, (H' K).Transition}
    (F : LocalizedMaps H h Q.obj) (F' : LocalizedMaps H' h' Q'.obj)
    (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L))
    (chain' : ∀ {K L}, (K ⟶ L) → (H' K).Hom (H' L) (h' K) (h' L))
    (hF : IsLocalizedAssignment H h Q (@F) (@chain))
    (hF' : IsLocalizedAssignment H' h' Q' (@F') (@chain'))
    (η : ∀ K, ((H K).reindex k).Hom (H' (R.obj K))
      (reindexTransition k (h K)) (h' (R.obj K)))
    (hEquiv : ∀ K, IsEquivalence (η K))
    (hChain : ∀ {K L} (f : K ⟶ L),
      (((@F K L (Q.map f)).reindex k).comp (η L)).IsIsomorphic
        ((η K).comp (@F' (R.obj K) (R.obj L) (Q'.map (R.map f)))))
    (hRoof : ∀ {K L} (f : Q.obj K ⟶ Q.obj L),
      ∃ (P : X) (s : P ⟶ K) (g : P ⟶ L), IsIso (Q.map s) ∧ Q.map s ≫ f = Q.map g) :
    IsNaturalRestriction k R RD e (@F) (@F') η := by
  rw [isNaturalRestriction_def]
  refine ⟨hEquiv, ?_⟩
  intro K L f
  obtain ⟨P, s, g, hs, hsg⟩ := hRoof f
  intro f' reindexedMap restrictedMap
  -- the reindexed representative of `Q s` and its inverse
  let Φ : ((H P).reindex k).Hom ((H K).reindex k) (reindexTransition k (h P))
      (reindexTransition k (h K)) := (@F P K (Q.map s)).reindex k
  have hΦeq : IsEquivalence Φ := by
    obtain ⟨g0, h1, h2⟩ := hF.2.2.2.1 (Q.map s) hs
    refine ⟨g0.reindex k, ?_, ?_⟩
    · exact (PicardStackMorphism.reindex_comp_isIsomorphic k _ _).symm.trans
        ((h1.reindex k).trans (PicardStackMorphism.reindex_id_isIsomorphic k))
    · exact (PicardStackMorphism.reindex_comp_isIsomorphic k _ _).symm.trans
        ((h2.reindex k).trans (PicardStackMorphism.reindex_id_isIsomorphic k))
  have hf' : Q'.map (R.map s) ≫ f' = Q'.map (R.map g) := by
    have hs' := e.inv.naturality s
    have hg' := e.inv.naturality g
    simp only [Functor.comp_map] at hs' hg'
    simp only [f']
    rw [← Category.assoc, hs', Category.assoc, ← Category.assoc (RD.map (Q.map s)),
      ← RD.map_comp, hsg, ← Category.assoc, ← hg', Category.assoc,
      Iso.inv_hom_id_app, Category.comp_id]
  have hA : (Φ.comp (reindexedMap.comp (η L))).IsIsomorphic
      ((η P).comp (@F' (R.obj P) (R.obj L) (Q'.map (R.map g)))) := by
    have h1 : (@F P L (Q.map g)).IsIsomorphic ((@F P K (Q.map s)).comp (@F K L f)) := by
      have := hF.2.2.1 (Q.map s) f
      rwa [hsg] at this
    refine (PicardStackMorphism.comp_assoc_isIsomorphic _ _ _).symm.trans ?_
    refine (PicardStackMorphism.IsIsomorphic.comp
      (PicardStackMorphism.reindex_comp_isIsomorphic k _ _).symm
      (PicardStackMorphism.IsIsomorphic.refl _)).trans ?_
    refine (PicardStackMorphism.IsIsomorphic.comp
      (h1.symm.reindex k) (PicardStackMorphism.IsIsomorphic.refl _)).trans ?_
    exact hChain g
  have hB : (Φ.comp ((η K).comp restrictedMap)).IsIsomorphic
      ((η P).comp (@F' (R.obj P) (R.obj L) (Q'.map (R.map g)))) := by
    have h1 : (@F' (R.obj P) (R.obj L) (Q'.map (R.map g))).IsIsomorphic
        ((@F' (R.obj P) (R.obj K) (Q'.map (R.map s))).comp restrictedMap) := by
      have := hF'.2.2.1 (Q'.map (R.map s)) f'
      rwa [hf'] at this
    refine (PicardStackMorphism.comp_assoc_isIsomorphic _ _ _).symm.trans ?_
    refine (PicardStackMorphism.IsIsomorphic.comp (hChain s)
      (PicardStackMorphism.IsIsomorphic.refl _)).trans ?_
    refine (PicardStackMorphism.comp_assoc_isIsomorphic _ _ _).trans ?_
    exact PicardStackMorphism.IsIsomorphic.comp (PicardStackMorphism.IsIsomorphic.refl _) h1.symm
  -- cancel the equivalence `Φ`
  obtain ⟨Ψ, -, hΨ⟩ := hΦeq
  open PicardStackMorphism in
  exact (id_comp_isIsomorphic _).symm.trans <|
    (IsIsomorphic.comp hΨ.symm (IsIsomorphic.refl _)).trans <|
    (comp_assoc_isIsomorphic _ _ _).trans <|
    (IsIsomorphic.comp (IsIsomorphic.refl _) (hA.trans hB.symm)).trans <|
    (comp_assoc_isIsomorphic _ _ _).symm.trans <|
    (IsIsomorphic.comp hΨ (IsIsomorphic.refl _)).trans (id_comp_isIsomorphic _)

end HodgeAtoms.Stack.PicardStackDiagram
