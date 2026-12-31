module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_arrow_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_arrow_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_map_transport
public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
local notation "Str" a:arg => SimplicialSpaceEtaleSite.structureSheaf a

open RelativeDmCotangentPresentationMap
local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q

open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
set_option cleanup.letToHave false in
/-- On a common base chart, transport of the three successive presentation
maps evaluates to the full pullback composite on their specified objects. -/
theorem bigJFixed_smooth_triple {X Y S : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hS : IsAlgebraicStack S)
    {f : St X ⟶ St S} {q : St Y ⟶ St S} {g : St X ⟶ St X} {τ : St Y ⟶ St X}
    {A B : RelativeDmCotangentPresentation f} {C D : RelativeDmCotangentPresentation q}
    {I : St S ⟶ St S} {J : St Y ⟶ St Y}
    {u : g ≫ f ≅ f ≫ I} {c : τ ≫ f ≅ q ≫ I} {t : J ≫ q ≅ q ≫ I}
    (P : RelativeDmCotangentPresentationMap A B g I u)
    (R : RelativeDmCotangentPresentationMap B C τ I c)
    (Z : RelativeDmCotangentPresentationMap C D J I t)
    (α : J ≫ τ ≫ g ≅ τ) (β : I ≫ I ≫ I ≅ I)
    (ha : representedSmoothCech S hS B.base = representedSmoothCech S hS A.base)
    (hx : HEq (smoothAtlasCechMap I hS hS A.base B.base P.baseMap P.baseComm)
      (𝟙 (representedSmoothCech S hS A.base)))
    (hb : representedSmoothCech S hS C.base = representedSmoothCech S hS B.base)
    (hy : HEq (smoothAtlasCechMap I hS hS B.base C.base R.baseMap R.baseComm)
      (𝟙 (representedSmoothCech S hS B.base)))
    (hc : representedSmoothCech S hS D.base = representedSmoothCech S hS C.base)
    (hz : HEq (smoothAtlasCechMap I hS hS C.base D.base Z.baseMap Z.baseComm)
      (𝟙 (representedSmoothCech S hS C.base)))
    (hxy : HEq (smoothAtlasCechMap (I.vcomp I) hS hS A.base C.base
      (R.comp P).baseMap (R.comp P).baseComm) (𝟙 (representedSmoothCech S hS A.base)))
    (hxyz : HEq (smoothAtlasCechMap (I.vcomp (I.vcomp I)) hS hS A.base D.base
      (Z.comp (R.comp P)).baseMap (Z.comp (R.comp P)).baseComm)
      (𝟙 (representedSmoothCech S hS A.base)))
    (L : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (Str (representedSmoothCech S hS A.base)))))
    (M : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (Str (representedSmoothCech S hS B.base)))))
    (N : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (Str (representedSmoothCech S hS C.base)))))
    (O : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (Str (representedSmoothCech S hS D.base)))))
    (hm : HEq M L) (hn : HEq N M) (ho : HEq O N)
    {T T' : DerivedCategory (DifferentialStackModules X)}
    {W V : DerivedCategory (DifferentialStackModules Y)}
    (i : T = (unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) A.source hX)).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hX hS A))).obj L))
    (j : T' = (unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) B.source hX)).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hX hS B))).obj M))
    (k : W = (unboundedTotalDirectImage (relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) C.source hY)).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hY hS C))).obj N))
    (l : V = (unboundedTotalDirectImage (relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) D.source hY)).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hY hS D))).obj O)) :
    let e := (α_ τ g f) ≪≫ whiskerLeftIso τ u ≪≫ (α_ τ f I).symm ≪≫
      whiskerRightIso c I ≪≫ (α_ q I I)
    let w := (α_ J (τ ≫ g) f) ≪≫ whiskerLeftIso J e ≪≫ (α_ J q (I ≫ I)).symm ≪≫
      whiskerRightIso t (I ≫ I) ≪≫ (α_ q I (I ≫ I))
    ∀ h : whiskerRightIso α f ≪≫ c = w ≪≫ whiskerLeftIso q β,
    let E := (Z.comp (R.comp P)).transport α β c h
    ∀ ht : HEq (smoothAtlasCechMap I hS hS A.base D.base E.baseMap E.baseComm)
        (𝟙 (representedSmoothCech S hS A.base)),
    let r := bigJFixed_smooth_arrow hX hX hS hS P ha hx L M hm i j
    let s := bigJFixed_smooth_arrow hX hY hS hS R hb hy M N hn j k
    let z := bigJFixed_smooth_arrow hY hY hS hS Z hc hz N O ho k l
    let v := (dmDerivedPullbackCompIso g τ hX hX hY).hom.app T ≫
      (dmStackDerivedPullback τ hX hY).map r ≫ s
    bigJFixed_smooth_arrow hX hY hS hS E (hc.trans (hb.trans ha)) ht L O (ho.trans (hn.trans hm)) i l =
      (dmEtaleDerivedTwoMorphism hX hY α).inv.app T ≫
      (dmDerivedPullbackCompIso (τ ≫ g) J hX hY hY).hom.app T ≫
      (dmStackDerivedPullback J hY hY).map v ≫ z := by
  intro e w h E ht r s z v
  have h₁ := bigJFixed_smooth_arrow_comp hX hX hY hS hS hS R P ha hx hb hy hxy L M N hm hn i j k
  have h₂ := bigJFixed_smooth_arrow_comp hX hY hY hS hS hS Z (R.comp P)
    (hb.trans ha) hxy hc hz hxyz L N O (hn.trans hm) ho i k l
  have h₃ := bigJFixed_smooth_arrow_transport hX hY hS hS (Z.comp (R.comp P)) α β c h
    (hc.trans (hb.trans ha)) hxyz ht L O (ho.trans (hn.trans hm)) i l
  refine h₃.trans ?_
  rw [h₂,h₁]
  rfl

end HodgeAtoms.Stack
