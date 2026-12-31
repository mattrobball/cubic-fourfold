module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_section_class
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chosen_representative_map.chosen_representative_map
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.smooth_base_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.realizesIntrinsicConeDescent
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.smooth_base_cone
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.module_homology_comparison
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_class_local
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_square_local
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_square_lift

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory MonoidalClosed
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex Pretriangulated

namespace HodgeAtoms.Stack

attribute [local irreducible] Sheaf.moduleDirectImage DerivedCategory.Q cochainDoubleFunctor instCategoryDerivedCategory
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks CategoryTheory.uliftCategory

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

section

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

set_option quotPrecheck false in
local notation "J𝒻(" F ", " site ")" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "R𝒻(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "chartPt(" A ")" =>
  Functor.elementsMk (A).object.V.obj (op (A).U) ((A).chart.inv.hom.app (op (A).U) (𝟙 (A).U))
set_option quotPrecheck false in
local notation "Xₛ" => (StackOver.ofSlice F hF hStk).X
set_option quotPrecheck false in
local notation "Rₑ" => structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
set_option quotPrecheck false in
local notation "R𝒻" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "J𝒻" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "bC" => sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} (Pseudofunctor.CoGrothendieck F))
set_option quotPrecheck false in
local notation "et(" N ")" => (SheafOfModules.restrictScalars (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
  (stackFiniteLocallyFree_toEtale N)

variable [GrothendieckTopology.HasSheafCompose J𝒻(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
  [HasSheafify J𝒻(F, site) AddCommGrpCat.{1}] [GrothendieckTopology.WEqualsLocallyBijective J𝒻(F, site) AddCommGrpCat.{1}]
  [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R𝒻(site)))]
  [HasDerivedCategory.{1} (Sheaf J𝒻(F, site) AddCommGrpCat.{1})]

set_option quotPrecheck false in
local notation "Pic(" h ", " E ")" => dmStackDualPicard F hF hStk site h (bigFlatToSmallEtaleRingedTopos F hF hStk site h) E

set_option quotPrecheck false in
local notation "dual(" h ", " E ")" => (SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapDerivedCategory.obj
  ((DmStackDualComplex F hF hStk site h (bigFlatToSmallEtaleRingedTopos F hF hStk site h)
    (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)).obj (op E))

set_option quotPrecheck false in
local notation "dd(" h ")" => DmStackDualComplex F hF hStk site h (bigFlatToSmallEtaleRingedTopos F hF hStk site h)
    (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)

set_option quotPrecheck false in
local notation "H1(" f ")" => (DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1).map
  ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapDerivedCategory.map f)


omit [GrothendieckTopology.HasSheafCompose J𝒻(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
  [HasSheafify J𝒻(F, site) AddCommGrpCat.{1}] [GrothendieckTopology.WEqualsLocallyBijective J𝒻(F, site) AddCommGrpCat.{1}]
  [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R𝒻(site)))]
  [HasDerivedCategory.{1} (Sheaf J𝒻(F, site) AddCommGrpCat.{1})] in
/-- Compatibility with the projections to schemes is kept after composition with a map of stacks. -/
theorem overSchemes_comp {Pic : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat}
    {C N : StackInGroupoids.{0}} (ι : StackInGroupoids.Hom C N) (M : N.toSchPseudofunctor.CoGrothendieck ⥤ Pic.CoGrothendieck)
    (h : Nonempty (M ⋙ Pseudofunctor.CoGrothendieck.forget Pic ⋙ AsSmall.down ⋙
      Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S ≅
        Pseudofunctor.CoGrothendieck.forget N.toSchPseudofunctor)) :
    Nonempty ((Pseudofunctor.CoGrothendieck.map ι ⋙ M) ⋙ Pseudofunctor.CoGrothendieck.forget Pic ⋙ AsSmall.down ⋙
      Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S ≅
        Pseudofunctor.CoGrothendieck.forget C.toSchPseudofunctor) := by
  obtain ⟨j⟩ := h
  exact ⟨CategoryTheory.Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map ι) j ≪≫
    eqToIso (Pseudofunctor.CoGrothendieck.map_comp_forget ι)⟩

set_option quotPrecheck false in
local notation "h1(" D ")" => ((DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1).obj D).obj

set_option quotPrecheck false in
local notation "coneClass(" hN ", " ι ", " n ", " W ", " l ")" =>
  (∃ y, ∃ ρ : (Functor.obj n ((Pseudofunctor.CoGrothendieck.map ι).obj y)).base ≅ W,
    picardPointClass _ hN (Functor.obj n ((Pseudofunctor.CoGrothendieck.map ι).obj y)) =
      h1(_).map ρ.hom.op l)

set_option quotPrecheck false in
local notation "hm" => DerivedCategory.homologyFunctor (SheafOfModules.{1} (ringCatSheaf R𝒻)) 1

set_option quotPrecheck false in
local notation "η(" D ")" => ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapDerivedCategoryCompHomologyFunctorIso 1).inv.app D

variable {B B' : StackInGroupoids.{0}} (hB : IsAlgebraicStack B) (hB' : IsAlgebraicStack B')
  (q : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
  (r : B'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) (hr : ∀ (P : Scheme.{0}) (t : (schemeStack P).toSchPseudofunctor ⟶ B'.toSchPseudofunctor),
    IsRepresentableWith (HoldsViaSome @Smooth) t → IsRepresentableWith (HoldsViaSome @Smooth) (t ≫ r))
  (cell : (𝟙 (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) ≫ q ≅
    p ≫ r)
  (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
  (a : SmoothAtlas B.toSchPseudofunctor) (a' : SmoothAtlas B'.toSchPseudofunctor)
  (A : RelativeDmCotangentPresentation q) (A' : RelativeDmCotangentPresentation p)

set_option quotPrecheck false in
local notation "mBase" => (dmDerivedPullbackIdentityIso Xₛ hX).inv.app (A.cotangentObject hX hB) ≫
  (RelativeDmCotangentDescent hX hX hB hB' q p (𝟙 (Xₛ).toSchPseudofunctor) r cell A A').val

set_option quotPrecheck false in
local notation "pointImage(" M ", " c ", " T ", " t ")" =>
  (⟨T, ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} (CotangentNormalSheafCharts.projection M) (RelativeConeEmbeddingChart.toSource c)).app ⟨op T⟩).toFunctor.obj
    (((CotangentNormalSheafCharts.equivariant M c).φ.app ⟨op T⟩).toFunctor.obj
      (((CotangentNormalSheafCharts.atlas M c).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t))))⟩ :
    (CotangentNormalSheafCharts.normal M).toSchPseudofunctor.CoGrothendieck)


include hr in
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
/-- Let `q : X ⟶ B` be the composite of `p : X ⟶ B'` with a smooth map `B' ⟶ B`, and let `T₁ → T₂ → T₃` be a distinguished triangle
such that the dual of `T₁` has no first cohomology, compatible with maps from `T₂` and `T₃` to the cotangent complexes of `q` and `p`. A
section of the first cohomology of the dual of `T₃` is locally the image of a class of the intrinsic normal
cone of `p` exactly when its image for `T₂` is locally the image of a class of the intrinsic normal cone of `q`. -/
theorem coneImage_iff_changeBase
    (hLft : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) B'),
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (T : Triangle (DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ)))) (hT : T ∈ distTriang _)
    (hz : IsZero ((hm).obj ((dd(hX)).obj (op T.obj₁))))
    (φ : T.obj₂ ⟶ A.cotangentObject hX hB) (φ' : T.obj₃ ⟶ A'.cotangentObject hX hB')
    (δ₀ : A'.cotangentObject hX hB' ⟶ T.obj₁⟦(1 : ℤ)⟧) (hδ₀ : φ' ≫ δ₀ = T.mor₃) (sq : T.mor₂ ≫ φ' = φ ≫ mBase)
    (u' : T.obj₁ ⟶ A.cotangentObject hX hB) (hT' : Triangle.mk u' mBase δ₀ ∈ distTriang _)
    (P : GlobalTwoTermPresentation Xₛ hX T.obj₂)
    (hφ : ∀ W, Function.Injective ((H1((dd(hX)).map φ.op)).hom.app (op W)))
    {N₀ N₁ : StackFiniteLocallyFreeModule Xₛ} (δ : N₀.carrier ⟶ N₁.carrier)
    (b₀ : et(N₀) ≅ P.zero.dual) (b₁ : et(N₁) ≅ P.neg.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison Xₛ).hom).map (stackFiniteLocallyFree_toEtaleMap δ) ≫
        b₁.hom = b₀.hom ≫ (MonoidalClosed.pre P.differential).app (SheafOfModules.unit (ringCatSheaf Rₑ)))
    {M : CotangentNormalSheafCharts q (StackOver.ofSlice F hF hStk).toBase}
    {M' : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase}
    {Krep Krep' : CochainComplex (SheafOfModules.{1} (ringCatSheaf R𝒻)) ℤ}
    {rep : picardStackOfComplex J𝒻 (((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Krep) ⟶ Pic(hX, (A.cotangentObject hX hB))}
    {rep' : picardStackOfComplex J𝒻 (((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Krep') ⟶ Pic(hX, (A'.cotangentObject hX hB'))}
    (hrep : IsChosenRepresentativeMap F hF hStk site hX _ Krep rep)
    (hrep' : IsChosenRepresentativeMap F hF hStk site hX _ Krep' rep')
    (normal : M.normal.toSchPseudofunctor.CoGrothendieck ≌ (Pic(hX, (A.cotangentObject hX hB))).CoGrothendieck)
    (normal' : M'.normal.toSchPseudofunctor.CoGrothendieck ≌ (Pic(hX, (A'.cotangentObject hX hB'))).CoGrothendieck)
    (hover : Nonempty (normal.functor ⋙ Pseudofunctor.CoGrothendieck.forget (Pic(hX, (A.cotangentObject hX hB))) ⋙ AsSmall.down ≅
      Pseudofunctor.CoGrothendieck.map M.projection ⋙ sliceExtensionTotalComparison F))
    (hover' : Nonempty (normal'.functor ⋙ Pseudofunctor.CoGrothendieck.forget (Pic(hX, (A'.cotangentObject hX hB'))) ⋙ AsSmall.down ≅
      Pseudofunctor.CoGrothendieck.map M'.projection ⋙ sliceExtensionTotalComparison F))
    (h : ∀ c, RealizesConeChartPicardComparison hB F hF hStk site q hX a A M c Krep rep normal.functor)
    (h' : ∀ c, RealizesConeChartPicardComparison hB' F hF hStk site p hX a' A' M' c Krep' rep' normal'.functor)
    {incl : RelativeConeLocalInclusions M} {incl' : RelativeConeLocalInclusions M'}
    {C C' : StackInGroupoids.{0}}
    {π : StackInGroupoids.Hom C Xₛ} {ι : StackInGroupoids.Hom C M.normal}
    {act : HodgeAtoms.Cones.PointedContractingA1Action Xₛ C π (StackOver.ofSlice F hF hStk).toBase}
    {π' : StackInGroupoids.Hom C' Xₛ} {ι' : StackInGroupoids.Hom C' M'.normal}
    {act' : HodgeAtoms.Cones.PointedContractingA1Action Xₛ C' π' (StackOver.ofSlice F hF hStk).toBase}
    (hι : IsClosedImmersion ι) (hι' : IsClosedImmersion ι')
    (hC : realizesIntrinsicConeDescent M incl π ι act) (hC' : realizesIntrinsicConeDescent M' incl' π' ι' act')
    (hN : IsPicardStackOf dual(hX, (A.cotangentObject hX hB)) Pic(hX, (A.cotangentObject hX hB)))
    (hN' : IsPicardStackOf dual(hX, (A'.cotangentObject hX hB')) Pic(hX, (A'.cotangentObject hX hB')))
    (V : AsSmall.{1} F.CoGrothendieck) (s : ((hm).obj ((dd(hX)).obj (op T.obj₃))).val.obj (op V)) :
    (∃ R ∈ J𝒻 V, ∀ ⦃W : AsSmall.{1} F.CoGrothendieck⦄ (g : W ⟶ V), R g →
      ∃ u : ((hm).obj ((dd(hX)).obj (op (A'.cotangentObject hX hB')))).val.obj (op W),
        coneClass(hN', ι', normal'.functor, W, (η(_)).hom.app (op W) u) ∧
        ((hm).map ((dd(hX)).map φ'.op)).val.app (op W) u =
          ((hm).obj ((dd(hX)).obj (op T.obj₃))).val.presheaf.map g.op s) ↔
      ∃ R ∈ J𝒻 V, ∀ ⦃W : AsSmall.{1} F.CoGrothendieck⦄ (g : W ⟶ V), R g →
        ∃ u : ((hm).obj ((dd(hX)).obj (op (A.cotangentObject hX hB)))).val.obj (op W),
          coneClass(hN, ι, normal.functor, W, (η(_)).hom.app (op W) u) ∧
          ((hm).map ((dd(hX)).map φ.op)).val.app (op W) u =
            ((hm).obj ((dd(hX)).obj (op T.obj₂))).val.presheaf.map g.op
              (((hm).map ((dd(hX)).map T.mor₂.op)).val.app (op V) s) := by
  let : ∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  let D := dd(hX)
  let pre := SheafOfModules.forget.{1} (ringCatSheaf R𝒻) ⋙ PresheafOfModules.toPresheaf (ringCatSheaf R𝒻).obj
  obtain ⟨over⟩ := overSchemes_comp F ι normal.functor
    (totalComparison_over_schemes F hF hStk normal.functor M.projection hover)
  obtain ⟨over'⟩ := overSchemes_comp F ι' normal'.functor
    (totalComparison_over_schemes F hF hStk normal'.functor M'.projection hover')
  refine local_image_iff_of_square J𝒻
    (pre.map ((hm).map (D.map (mBase).op))) (pre.map ((hm).map (D.map φ'.op))) (pre.map ((hm).map (D.map φ.op)))
    (pre.map ((hm).map (D.map T.mor₂.op))) ?_
    (fun W u => coneClass(hN', ι', normal'.functor, W, (η(D.obj (op (A'.cotangentObject hX hB')))).hom.app (op W) u))
    (fun W u => coneClass(hN, ι, normal.functor, W, (η(D.obj (op (A.cotangentObject hX hB)))).hom.app (op W) u))
    ?_ ?_ ?_ ?_ V s
  · rw [← pre.map_comp, ← pre.map_comp, ← (hm).map_comp, ← (hm).map_comp, ← D.map_comp, ← D.map_comp,
      ← op_comp, ← op_comp, sq]
  · intro W' W g u hu
    have r := pointClass_map _ hN' (Pseudofunctor.CoGrothendieck.map ι' ⋙ normal'.functor) over' g _ hu
    refine (congrArg (fun k => coneClass(hN', ι', normal'.functor, W', k)) ?_).mpr r
    exact moduleHomologyComparison_restrict (SheafOfModules.toSheaf (ringCatSheaf R𝒻)) _ g u
  · intro W' W g u hu
    have r := pointClass_map _ hN (Pseudofunctor.CoGrothendieck.map ι ⋙ normal.functor) over g _ hu
    refine (congrArg (fun k => coneClass(hN, ι, normal.functor, W', k)) ?_).mpr r
    exact moduleHomologyComparison_restrict (SheafOfModules.toSheaf (ringCatSheaf R𝒻)) _ g u
  · intro W u
    obtain ⟨R, hR, H⟩ := exists_local_coneClass_iff_changeBase F hF hStk site hB hB' q p r hr cell hX a a' A A' hLft P φ hφ
      δ b₀ b₁ hb hrep hrep' normal normal' hover hover' h h' hι hι' hC hC' hN hN' W
      ((η(D.obj (op (A'.cotangentObject hX hB')))).hom.app (op W) u)
    refine ⟨R, hR, fun W' g hg => ?_⟩
    have e' := moduleHomologyComparison_restrict (SheafOfModules.toSheaf (ringCatSheaf R𝒻)) (D.obj (op (A'.cotangentObject hX hB'))) g u
    have e := (moduleHomologyComparison_restrict (SheafOfModules.toSheaf (ringCatSheaf R𝒻)) (D.obj (op (A.cotangentObject hX hB))) g
      (((hm).map (D.map (mBase).op)).val.app (op W) u)).trans
      (congrArg (h1(_).map g.op) (moduleHomologyComparison_map (SheafOfModules.toSheaf (ringCatSheaf R𝒻)) (D.map (mBase).op) W u))
    exact (iff_of_eq (congrArg (fun k => coneClass(hN', ι', normal'.functor, W', k)) e')).trans
      ((H g hg).trans (iff_of_eq (congrArg (fun k => coneClass(hN, ι, normal.functor, W', k)) e)).symm)
  · intro W k b hk
    exact HodgeAtoms.dmStackDual_square_lift F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) T hT hz
      φ φ' δ₀ (mBase) hδ₀ sq u' hT' W k b hk

end

end HodgeAtoms.Stack
