module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_triple
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_base_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_base_comp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.base_heq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_square_source_map_comp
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
/-- Two paths through a fixed restriction have equal evaluated
comparisons if smooth pullback is independent of the source atlas lift. -/
theorem bigJFixed_smooth_parallel {X Y S : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hS : IsAlgebraicStack S)
    {f : St X ⟶ St S} {q : St Y ⟶ St S} {g : St X ⟶ St X} {τ : St Y ⟶ St X}
    {A B : RelativeDmCotangentPresentation f} {C D : RelativeDmCotangentPresentation q}
    {I : St S ⟶ St S} {J : St Y ⟶ St Y}
    {u : g ≫ f ≅ f ≫ I} {c : τ ≫ f ≅ q ≫ I} {t : J ≫ q ≅ q ≫ I}
    (P : RelativeDmCotangentPresentationMap A B g I u)
    (R : RelativeDmCotangentPresentationMap B C τ I c)
    (Z : RelativeDmCotangentPresentationMap C D J I t)
    (α : J ≫ τ ≫ g ≅ τ) (β : I ≫ I ≫ I ≅ I)
    {g₂ : St X ⟶ St X} {u₂ : g₂ ≫ f ≅ f ≫ I} {t₂ : J ≫ q ≅ q ≫ I}
    (P₂ : RelativeDmCotangentPresentationMap A B g₂ I u₂)
    (Z₂ : RelativeDmCotangentPresentationMap C D J I t₂)
    (α₂ : J ≫ τ ≫ g₂ ≅ τ)
    (hp : (⟨P.baseMap,P.baseComm⟩ : Σ k : B.base.U ⟶ A.base.U,
      ofPresheafHom (yoneda.map k) ≫ A.base.map ≅ B.base.map ≫ I) = ⟨P₂.baseMap,P₂.baseComm⟩)
    (hq : (⟨Z.baseMap,Z.baseComm⟩ : Σ k : D.base.U ⟶ C.base.U,
      ofPresheafHom (yoneda.map k) ≫ C.base.map ≅ D.base.map ≫ I) = ⟨Z₂.baseMap,Z₂.baseComm⟩)
    (ha : representedSmoothCech S hS B.base = representedSmoothCech S hS A.base)
    (hx : HEq (smoothAtlasCechMap I hS hS A.base B.base P.baseMap P.baseComm)
      (𝟙 (representedSmoothCech S hS A.base)))
    (hb : representedSmoothCech S hS C.base = representedSmoothCech S hS B.base)
    (hy : HEq (smoothAtlasCechMap I hS hS B.base C.base R.baseMap R.baseComm)
      (𝟙 (representedSmoothCech S hS B.base)))
    (hc : representedSmoothCech S hS D.base = representedSmoothCech S hS C.base)
    (hz : HEq (smoothAtlasCechMap I hS hS C.base D.base Z.baseMap Z.baseComm)
      (𝟙 (representedSmoothCech S hS C.base)))
    (hx₂ : HEq (smoothAtlasCechMap I hS hS A.base B.base P₂.baseMap P₂.baseComm)
      (𝟙 (representedSmoothCech S hS A.base)))
    (hz₂ : HEq (smoothAtlasCechMap I hS hS C.base D.base Z₂.baseMap Z₂.baseComm)
      (𝟙 (representedSmoothCech S hS C.base)))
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
    (∀ (G G' : RelativeDmCotangentPresentationMap A D τ I c)
      (hG : HEq (smoothAtlasCechMap I hS hS A.base D.base G.baseMap G.baseComm)
        (𝟙 (representedSmoothCech S hS A.base)))
      (hG' : HEq (smoothAtlasCechMap I hS hS A.base D.base G'.baseMap G'.baseComm)
        (𝟙 (representedSmoothCech S hS A.base))),
      G.baseMap = G'.baseMap → HEq G.baseComm G'.baseComm →
      bigJFixed_smooth_arrow hX hY hS hS G (hc.trans (hb.trans ha)) hG L O (ho.trans (hn.trans hm)) i l =
      bigJFixed_smooth_arrow hX hY hS hS G' (hc.trans (hb.trans ha)) hG' L O (ho.trans (hn.trans hm)) i l) →
    let e := (α_ τ g f) ≪≫ whiskerLeftIso τ u ≪≫ (α_ τ f I).symm ≪≫
      whiskerRightIso c I ≪≫ (α_ q I I)
    let w := (α_ J (τ ≫ g) f) ≪≫ whiskerLeftIso J e ≪≫ (α_ J q (I ≫ I)).symm ≪≫
      whiskerRightIso t (I ≫ I) ≪≫ (α_ q I (I ≫ I))
    ∀ _h : whiskerRightIso α f ≪≫ c = w ≪≫ whiskerLeftIso q β,
    let e₂ := (α_ τ g₂ f) ≪≫ whiskerLeftIso τ u₂ ≪≫ (α_ τ f I).symm ≪≫
      whiskerRightIso c I ≪≫ (α_ q I I)
    let w₂ := (α_ J (τ ≫ g₂) f) ≪≫ whiskerLeftIso J e₂ ≪≫ (α_ J q (I ≫ I)).symm ≪≫
      whiskerRightIso t₂ (I ≫ I) ≪≫ (α_ q I (I ≫ I))
    ∀ _h₂ : whiskerRightIso α₂ f ≪≫ c = w₂ ≪≫ whiskerLeftIso q β,
    let r := bigJFixed_smooth_arrow hX hX hS hS P ha hx L M hm i j
    let s := bigJFixed_smooth_arrow hX hY hS hS R hb hy M N hn j k
    let z := bigJFixed_smooth_arrow hY hY hS hS Z hc hz N O ho k l
    let v := (dmDerivedPullbackCompIso g τ hX hX hY).hom.app T ≫
      (dmStackDerivedPullback τ hX hY).map r ≫ s
    let r₂ := bigJFixed_smooth_arrow hX hX hS hS P₂ ha hx₂ L M hm i j
    let z₂ := bigJFixed_smooth_arrow hY hY hS hS Z₂ hc hz₂ N O ho k l
    let v₂ := (dmDerivedPullbackCompIso g₂ τ hX hX hY).hom.app T ≫
      (dmStackDerivedPullback τ hX hY).map r₂ ≫ s
    (dmEtaleDerivedTwoMorphism hX hY α).inv.app T ≫
      (dmDerivedPullbackCompIso (τ ≫ g) J hX hY hY).hom.app T ≫
      (dmStackDerivedPullback J hY hY).map v ≫ z =
      (dmEtaleDerivedTwoMorphism hX hY α₂).inv.app T ≫
      (dmDerivedPullbackCompIso (τ ≫ g₂) J hX hY hY).hom.app T ≫
      (dmStackDerivedPullback J hY hY).map v₂ ≫ z₂ := by
  intro hind e w h e₂ w₂ h₂ r s z v r₂ z₂ v₂
  let E := (Z.comp (R.comp P)).transport α β c h
  let E₂ := (Z₂.comp (R.comp P₂)).transport α₂ β c h₂
  have hxy := bigJFixed_base_heq ha hb hx hy (sourceMap_comp hX hX hY hS hS hS R P).2.1
  have hxy₂ := bigJFixed_base_heq ha hb hx₂ hy (sourceMap_comp hX hX hY hS hS hS R P₂).2.1
  have hxyz := bigJFixed_base_heq (hb.trans ha) hc hxy hz
    (sourceMap_comp hX hY hY hS hS hS Z (R.comp P)).2.1
  have hxyz₂ := bigJFixed_base_heq (hb.trans ha) hc hxy₂ hz₂
    (sourceMap_comp hX hY hY hS hS hS Z₂ (R.comp P₂)).2.1
  have ht := (relativeCechSquareBaseMap_transport hS hS (Z.comp (R.comp P)) α β c h).symm.heq.trans hxyz
  have ht₂ := (relativeCechSquareBaseMap_transport hS hS (Z₂.comp (R.comp P₂)) α₂ β c h₂).symm.heq.trans hxyz₂
  have hbase := bigJFixed_smooth_base_comp P P₂ R R hp rfl
  have hb' := bigJFixed_smooth_base_comp (R.comp P) (R.comp P₂) Z Z₂ hbase hq
  have he := bigJFixed_smooth_base_transport _ _ α α₂ β c h h₂ hb'
  obtain ⟨he₁,he₂⟩ := Sigma.mk.inj he
  have left := bigJFixed_smooth_triple hX hY hS P R Z α β ha hx hb hy hc hz hxy hxyz
    L M N O hm hn ho i j k l h ht
  have right := bigJFixed_smooth_triple hX hY hS P₂ R Z₂ α₂ β ha hx₂ hb hy hc hz₂ hxy₂ hxyz₂
    L M N O hm hn ho i j k l h₂ ht₂
  exact left.symm.trans ((hind E E₂ ht ht₂ he₁ he₂).trans right)

end HodgeAtoms.Stack
