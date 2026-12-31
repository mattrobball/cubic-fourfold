module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentBaseRingMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentBaseRingMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.paste_left.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.right_post
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.identity_change.api
public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
universe w

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of change of base ring for the derived cotangent complex
along a morphism of ringed topoi. -/
theorem ringedCotangentBaseRingMap_square
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A P R : Sheaf J CommRingCat.{w}} {A' P' S : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (s : A ⟶ R) (s' : A' ⟶ S) (r : P ⟶ R) (r' : P' ⟶ S)
    (k : A ⟶ P) (k' : A' ⟶ P') (hk : s = k ≫ r) (hk' : s' = k' ≫ r')
    (p : RingedToposMorphism R S)
    (a : (ringedInverseImage p.geometric).obj A ⟶ A')
    (b : (ringedInverseImage p.geometric).obj P ⟶ P')
    (ha : (ringedInverseImage p.geometric).map s ≫ p.structureMap = a ≫ s')
    (hb : (ringedInverseImage p.geometric).map r ≫ p.structureMap = b ≫ r')
    (e : a ≫ k' = (ringedInverseImage p.geometric).map k ≫ b) :
    ringedToposCotangentMap s s' p a ha ≫ ringedCotangentBaseRingMap s' r' k' hk' =
      (ringedToposTotalLeftPullback R S p).map (ringedCotangentBaseRingMap s r k hk) ≫
        ringedToposCotangentMap r r' p b hb := by
  subst s
  let c := (ringedInverseImage p.geometric).map k ≫ b
  have hc : (ringedInverseImage p.geometric).map (k ≫ r) ≫ p.structureMap = c ≫ r' := by
    rw [ha, show c = a ≫ k' from e.symm, Category.assoc, ← hk']
  have hi : (ringedInverseImage (RingedToposMorphism.id R).geometric).map (k ≫ r) ≫
      (RingedToposMorphism.id R).structureMap =
      ((RingedToposMorphism.inverseImageIdentityComparison J).hom.app A ≫ k) ≫ r := by
    rw [Category.assoc]
    exact (RingedToposMorphism.inverseImageIdentityComparison J).hom.naturality (k ≫ r)
  have post := ringedToposCotangentMap_postcomp (k ≫ r) s' r' p a k' c ha hk'.symm hc e
  have pre := traceKernel_cotangent_left p k r r' b hb hc hi
  exact post.trans pre
end HodgeAtoms.Stack.CotangentLocal
