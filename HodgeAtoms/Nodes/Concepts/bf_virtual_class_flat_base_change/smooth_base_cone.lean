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
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.smooth_base_values
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_class
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_class_local
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_chart_change_base
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_local_atlas
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_local

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.target_projection.api

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory MonoidalClosed
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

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


/-- Two classes related by a map of sheaves of abelian groups, one of them the restriction of a section, are related
by the image of the section. -/
theorem sheaf_class_map_eq {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {L L' : Sheaf J AddCommGrpCat.{1}} (m : L' ⟶ L) {A A' W V : D} (ρ : A' ≅ A) (ρ' : A' ≅ W) (g : W ⟶ V)
    {k' : L'.obj.obj (op A')} {k : L.obj.obj (op A)} {l : L'.obj.obj (op V)}
    (h : m.hom.app (op A') k' = L.obj.map ρ.hom.op k) (h' : k' = L'.obj.map ρ'.hom.op (L'.obj.map g.op l)) :
    k = L.obj.map (ρ.symm ≪≫ ρ').hom.op (L.obj.map g.op (m.hom.app (op V) l)) := by
  have comp : ∀ {a b c : D} (α : a ⟶ b) (β : b ⟶ c) (s : L.obj.obj (op c)),
      L.obj.map (α ≫ β).op s = L.obj.map α.op (L.obj.map β.op s) := fun α β s =>
    ConcreteCategory.congr_hom (L.obj.map_comp β.op α.op) s
  have nat : ∀ {a b : D} (α : a ⟶ b) (s : L'.obj.obj (op b)),
      m.hom.app (op a) (L'.obj.map α.op s) = L.obj.map α.op (m.hom.app (op b) s) := fun α s =>
    ConcreteCategory.congr_hom (m.hom.naturality α.op) s
  have e : k = L.obj.map ρ.inv.op (L.obj.map ρ.hom.op k) := by
    rw [← comp, ρ.inv_hom_id]
    exact (ConcreteCategory.congr_hom (L.obj.map_id _) k).symm
  rw [e, ← h, h', nat, nat, ← comp ρ.inv ρ'.hom]
  rfl

omit [GrothendieckTopology.HasSheafCompose J𝒻(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
  [HasSheafify J𝒻(F, site) AddCommGrpCat.{1}] [GrothendieckTopology.WEqualsLocallyBijective J𝒻(F, site) AddCommGrpCat.{1}]
  [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R𝒻(site)))]
  [HasDerivedCategory.{1} (Sheaf J𝒻(F, site) AddCommGrpCat.{1})] in
/-- A functor from the total category of a stack over a slice to a total category over the big flat site which is
compatible with the projections to the slice is compatible with the projections to schemes. -/
theorem totalComparison_over_schemes {Pic : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat}
    {N : StackInGroupoids.{0}} (M : N.toSchPseudofunctor.CoGrothendieck ⥤ Pic.CoGrothendieck)
    (π : StackInGroupoids.Hom N Xₛ)
    (h : Nonempty (M ⋙ Pseudofunctor.CoGrothendieck.forget Pic ⋙ AsSmall.down ≅
      Pseudofunctor.CoGrothendieck.map π ⋙ sliceExtensionTotalComparison F)) :
    Nonempty (M ⋙ Pseudofunctor.CoGrothendieck.forget Pic ⋙ AsSmall.down ⋙
      Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S ≅
        Pseudofunctor.CoGrothendieck.forget N.toSchPseudofunctor) := by
  obtain ⟨j⟩ := h
  refine ⟨CategoryTheory.Functor.isoWhiskerRight j (Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S) ≪≫ eqToIso ?_⟩
  refine (congrArg (fun H => Pseudofunctor.CoGrothendieck.map π ⋙ H)
    (HodgeAtoms.sliceComparison_forget_test F)).trans ?_
  exact Pseudofunctor.CoGrothendieck.map_comp_forget π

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


set_option quotPrecheck false in
local notation "h1(" D ")" => ((DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1).obj D).obj

set_option quotPrecheck false in
local notation "coneClass(" hN ", " ι ", " n ", " W ", " l ")" =>
  (∃ y, ∃ ρ : (Functor.obj n ((Pseudofunctor.CoGrothendieck.map ι).obj y)).base ≅ W,
    picardPointClass _ hN (Functor.obj n ((Pseudofunctor.CoGrothendieck.map ι).obj y)) =
      h1(_).map ρ.hom.op l)

include hr in
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
/-- Let `q : X ⟶ B` be the composite of `p : X ⟶ B'` with a smooth map `B' ⟶ B`. After restriction to a covering, a section of
the first cohomology of the dual of the cotangent complex of `p` is the class of a point of the intrinsic normal
cone of `p` exactly when its image for `q` is the class of a point of the intrinsic normal cone of `q`. -/
theorem exists_local_coneClass_iff_changeBase
    (hLft : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) B'),
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    {K : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ))} (P : GlobalTwoTermPresentation Xₛ hX K)
    (φ : K ⟶ A.cotangentObject hX hB)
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
    (V : AsSmall.{1} F.CoGrothendieck) (l : h1(dual(hX, (A'.cotangentObject hX hB'))).obj (op V)) :
    ∃ R ∈ J𝒻 V, ∀ ⦃W : AsSmall.{1} F.CoGrothendieck⦄ (g : W ⟶ V), R g →
      (coneClass(hN', ι', normal'.functor, W, h1(dual(hX, (A'.cotangentObject hX hB'))).map g.op l) ↔
        coneClass(hN, ι, normal.functor, W, h1(dual(hX, (A.cotangentObject hX hB))).map g.op
          ((H1((dd(hX)).map (mBase).op)).hom.app (op V) l))) := by
  let : ∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  obtain ⟨over⟩ := totalComparison_over_schemes F hF hStk normal.functor M.projection hover
  obtain ⟨over'⟩ := totalComparison_over_schemes F hF hStk normal'.functor M'.projection hover'
  let Good : RelativeConeEmbeddingChart p → Prop := fun c =>
    ∃ (n : ℕ) (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
      (s : Fin n → N₁.carrier.val.obj (op c.point)),
      IsConormalFrame hX hB' A' P.differential (P.iso.hom ≫ φ ≫ mBase) N₁ b₁ c w s
  let Q : M'.normal.toSchPseudofunctor.CoGrothendieck → Prop := fun n' =>
    ∃ c, Good c ∧
      letI := c.isClosedImmersion
      ∃ (T : Over c.U) (t : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op c.i.conormal)).X),
        n' = pointImage(M', c, T.left, t.left)
  have hQ : ∀ n : M'.normal.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology n.base,
      ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ n.base), R f →
        ∃ (z : M'.normal.toSchPseudofunctor.obj ⟨op T⟩)
          (k : (⟨T, z⟩ : M'.normal.toSchPseudofunctor.CoGrothendieck) ⟶ n), Q ⟨T, z⟩ ∧ k.base = f := by
    intro n
    have cover : ∀ x : (Xₛ).toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
        ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c, Good c ∧ Nonempty (restrictPoint x f ⟶ c.point) := by
      intro x
      obtain ⟨R, hR, H⟩ := exists_isConormalFrame hX hB' hLft A' P (φ ≫ mBase) N₁ b₁ x
      refine ⟨R, hR, fun T f hf => ?_⟩
      obtain ⟨c, n, w, s, hc, hφ⟩ := H f hf
      exact ⟨c, ⟨n, w, s, hc⟩, hφ⟩
    obtain ⟨R, hR, H⟩ := M'.exists_local_atlas Good cover n.base n.fiber
    refine ⟨R, hR, fun T f hf => ?_⟩
    obtain ⟨c, hc, t, ⟨e⟩⟩ := H f hf
    let := c.isClosedImmersion
    let X₀ := ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op c.i.conormal)).X
    exact ⟨_, ⟨f, e.hom⟩, ⟨c, hc, Over.mk (t ≫ X₀.hom), Over.homMk t rfl, rfl⟩, rfl⟩
  obtain ⟨R, hR, H⟩ := exists_local_pointClass site rfl _ hN' normal' over' Q hQ V l
  refine ⟨R, hR, fun W g hg => ?_⟩
  obtain ⟨n', ⟨c, ⟨n, w, s, hc⟩, T, t, rfl⟩, ρ', hρ'⟩ := H g hg
  let := c.isClosedImmersion
  have hc' : IsConormalFrame hX hB' A' P.differential ((P.iso.hom ≫ φ) ≫ mBase) N₁ b₁ c w s :=
    (congrArg (fun ψ => IsConormalFrame hX hB' A' P.differential ψ N₁ b₁ c w s) (Category.assoc _ _ _)).mpr hc
  obtain ⟨ρ, hρ⟩ := chartPointClass_changeBase F hF hStk site hB hB' q p r hr cell hX a a' A A' P φ hφ M M' Krep Krep' rep rep'
    hrep hrep' normal.functor normal'.functor c (h _) (h' c) δ b₀ b₁ hb w s hc' T.hom t hN hN'
  have e' := coneClass_iff_mem site rfl _ hN' ι' hι' normal'.functor over' W
    (h1(dual(hX, (A'.cotangentObject hX hB'))).map g.op l) _ ρ' hρ'
  have e := coneClass_iff_mem site rfl _ hN ι hι normal.functor over W
    (h1(dual(hX, (A.cotangentObject hX hB))).map g.op ((H1((dd(hX)).map (mBase).op)).hom.app (op V) l))
    pointImage(M, (c.changeBase hr cell), T.left, t.left) (ρ.symm ≪≫ ρ')
    (sheaf_class_map_eq (H1((dd(hX)).map (mBase).op)) ρ ρ' g hρ hρ')
  exact e'.trans ((chartPoint_mem_cone_changeBase hr cell hC hC' c T t).symm.trans e.symm)

end

end HodgeAtoms.Stack
