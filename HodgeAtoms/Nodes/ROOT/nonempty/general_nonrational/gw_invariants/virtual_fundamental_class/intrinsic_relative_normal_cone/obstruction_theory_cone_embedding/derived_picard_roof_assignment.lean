module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_localization
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- The roof equality for a localized assignment of additive morphisms yields an isomorphism
between the two composites of additive morphisms. -/
theorem derivedPicardRoof_assignment
    {B X D : Type*} [Category* B] [Category* X] [Category* D]
    {H : X → PicardStackDiagram B} {h : ∀ K, (H K).Transition} {Q : X ⥤ D}
    {map : PicardStackDiagram.LocalizedMaps H h Q.obj}
    {chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)}
    (hloc : PicardStackDiagram.IsLocalizedAssignment H h Q map chain)
    {P K L M N : X}
    (s : P ⟶ K) (r : P ⟶ L)
    (g : Q.obj K ⟶ Q.obj M) (f : Q.obj M ⟶ Q.obj N)
    (d : Q.obj L ⟶ Q.obj N)
    (hsf : Q.map s ≫ g ≫ f = Q.map r ≫ d) :
    ((chain s).comp ((@map K M g).comp (@map M N f))).IsIsomorphic
      ((chain r).comp (@map L N d)) := by
  have hA : ((chain s).comp ((@map K M g).comp (@map M N f))).IsIsomorphic
      ((chain s).comp (@map K N (g ≫ f))) :=
    PicardStackMorphism.IsIsomorphic.comp
      (PicardStackMorphism.IsIsomorphic.refl (chain s))
      (hloc.2.2.1 g f).symm
  have hB : ((chain s).comp (@map K N (g ≫ f))).IsIsomorphic
      ((@map P K (Q.map s)).comp (@map K N (g ≫ f))) :=
    PicardStackMorphism.IsIsomorphic.comp
      (hloc.1 s).symm
      (PicardStackMorphism.IsIsomorphic.refl (@map K N (g ≫ f)))
  have hC : ((@map P K (Q.map s)).comp (@map K N (g ≫ f))).IsIsomorphic
      (@map P N ((Q.map s) ≫ (g ≫ f))) :=
    (hloc.2.2.1 (Q.map s) (g ≫ f)).symm
  have hD : (@map P N ((Q.map s) ≫ (g ≫ f))).IsIsomorphic
      (@map P N ((Q.map r) ≫ d)) := by
    rw [hsf]
    exact PicardStackMorphism.IsIsomorphic.refl _
  have hE : (@map P N ((Q.map r) ≫ d)).IsIsomorphic
      ((@map P L (Q.map r)).comp (@map L N d)) :=
    hloc.2.2.1 (Q.map r) d
  have hF : ((@map P L (Q.map r)).comp (@map L N d)).IsIsomorphic
      ((chain r).comp (@map L N d)) :=
    PicardStackMorphism.IsIsomorphic.comp
      (hloc.1 r)
      (PicardStackMorphism.IsIsomorphic.refl (@map L N d))
  exact hA.trans (hB.trans (hC.trans (hD.trans (hE.trans hF))))

end HodgeAtoms.Stack
