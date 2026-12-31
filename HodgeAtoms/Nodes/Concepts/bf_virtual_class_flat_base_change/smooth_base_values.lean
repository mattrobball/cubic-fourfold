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
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.point_class
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_section_class.section_unique
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map.exists_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard.api.dmStackDualPicard_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps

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

set_option backward.isDefEq.respectTransparency false in
/-- The map of dual Picard stacks given by a derived map sends the class of a point to its image in the first
cohomology of the duals. -/
theorem picardPointClass_derivedDualMap (hX : IsDeligneMumford Xₛ)
    {A B : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ))}
    (φ : A ⟶ B) (α : Pic(hX, B) ⟶ Pic(hX, A))
    (hα : IsDerivedDualPicardMap F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) A B φ α)
    (hN : IsPicardStackOf dual(hX, B) Pic(hX, B)) (hT : IsPicardStackOf dual(hX, A) Pic(hX, A))
    (z : (Pic(hX, B)).CoGrothendieck) :
    picardPointClass dual(hX, A) hT ((Pseudofunctor.CoGrothendieck.map α).obj z) =
      (H1((dd(hX)).map φ.op)).hom.app (op z.base) (picardPointClass dual(hX, B) hN z) := by
  obtain ⟨maps, chain, ha, hmap⟩ := (isDerivedDualPicardMap_iff F hF hStk site
    hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) φ α).mp hα
  rw [picardPointClass_eq, picardPointClass_eq]
  refine derivedPicardStackClass_map (maps := @maps) (chain := @chain)
    (P := dual(hX, B)) (P' := dual(hX, A)) (Pic := Pic(hX, B)) (Pic' := Pic(hX, A)) ha
    ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapDerivedCategory.map ((dd(hX)).map φ.op))
    ((isPicardStackOf_iff _ _).mp hN) ((isPicardStackOf_iff _ _).mp hT) α ?_ z.base z.fiber
  set_option backward.isDefEq.respectTransparency true in
    with_reducible exact hmap

/-- Two sections of a sheaf with the same image under an injective map, one of them after a restriction. -/
theorem sheaf_eq_map_of_injective {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {L L' K : Sheaf J AddCommGrpCat.{1}} (m : L' ⟶ L) (f : L ⟶ K) (g : L' ⟶ K) (hg : m ≫ f = g)
    {W W' : D} (hf : Function.Injective (f.hom.app (op W'))) (ρ : W' ⟶ W)
    (l' : L'.obj.obj (op W')) (l : L.obj.obj (op W)) {k : K.obj.obj (op W)} {k' : K.obj.obj (op W')}
    (hk : f.hom.app (op W) l = k) (hk' : g.hom.app (op W') l' = k') (hr : k' = K.obj.map ρ.op k) :
    m.hom.app (op W') l' = L.obj.map ρ.op l := by
  refine hf ?_
  subst hg hk hr
  exact hk'.trans (ConcreteCategory.congr_hom (f.hom.naturality ρ.op) l).symm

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
local notation "ch(" c ")" => RelativeConeEmbeddingChart.changeBase (X := Xₛ) (B := B) (B' := B') (q := q) (p := p) (r := r) hr cell c

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
/-- Let `q : X ⟶ B` be the composite of `p : X ⟶ B'` with a smooth map `B' ⟶ B`. The class of a point of the total space of
the dual of the conormal module of an embedding chart of `p` maps to the class of the same point for the chart of `q`
with the same immersion, if the chart has a conormal frame for a two-term complex whose dual detects classes. -/
theorem chartPointClass_changeBase
    {K : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ))} (P : GlobalTwoTermPresentation Xₛ hX K)
    (φ : K ⟶ A.cotangentObject hX hB)
    (hφ : ∀ W, Function.Injective ((H1((dd(hX)).map φ.op)).hom.app (op W)))
    (M : CotangentNormalSheafCharts q (StackOver.ofSlice F hF hStk).toBase)
    (M' : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase)
    (Krep Krep' : CochainComplex (SheafOfModules.{1} (ringCatSheaf R𝒻)) ℤ)
    (rep : picardStackOfComplex J𝒻 (((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Krep) ⟶ Pic(hX, (A.cotangentObject hX hB)))
    (rep' : picardStackOfComplex J𝒻 (((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Krep') ⟶ Pic(hX, (A'.cotangentObject hX hB')))
    (hrep : IsChosenRepresentativeMap F hF hStk site hX _ Krep rep)
    (hrep' : IsChosenRepresentativeMap F hF hStk site hX _ Krep' rep')
    (normal : M.normal.toSchPseudofunctor.CoGrothendieck ⥤ (Pic(hX, (A.cotangentObject hX hB))).CoGrothendieck)
    (normal' : M'.normal.toSchPseudofunctor.CoGrothendieck ⥤ (Pic(hX, (A'.cotangentObject hX hB'))).CoGrothendieck)
    (chart : RelativeConeEmbeddingChart p)
    (h : RealizesConeChartPicardComparison hB F hF hStk site q hX a A M ch(chart) Krep rep normal)
    (h' : RealizesConeChartPicardComparison hB' F hF hStk site p hX a' A' M' chart Krep' rep' normal')
    {N₀ N₁ : StackFiniteLocallyFreeModule Xₛ} (δ : N₀.carrier ⟶ N₁.carrier)
    (b₀ : et(N₀) ≅ P.zero.dual) (b₁ : et(N₁) ≅ P.neg.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison Xₛ).hom).map (stackFiniteLocallyFree_toEtaleMap δ) ≫
        b₁.hom = b₀.hom ≫ (MonoidalClosed.pre P.differential).app (SheafOfModules.unit (ringCatSheaf Rₑ)))
    {n : ℕ} (w : letI := chart.isClosedImmersion; Fin n → Γ(chart.i.conormal.obj, ⊤))
    (s : Fin n → N₁.carrier.val.obj (op chart.point))
    (hframe : IsConormalFrame hX hB' A' P.differential ((P.iso.hom ≫ φ) ≫ mBase) N₁ b₁ chart w s)
    {T : Scheme.{0}} (u : T ⟶ chart.U)
    (τ : letI := chart.isClosedImmersion
      Over.mk u ⟶ ((relativeSpecSymmetricAlgebraAddGrp chart.U).obj
        (op (⟨(Scheme.Hom.conormal chart.i).obj, M'.conormalQC chart⟩ : QuasicoherentSheaf chart.U))).X)
    (hN : IsPicardStackOf dual(hX, (A.cotangentObject hX hB)) Pic(hX, (A.cotangentObject hX hB)))
    (hN' : IsPicardStackOf dual(hX, (A'.cotangentObject hX hB')) Pic(hX, (A'.cotangentObject hX hB'))) :
    let z := normal.obj pointImage(M, ch(chart), T, τ.left)
    let z' := normal'.obj pointImage(M', chart, T, τ.left)
    ∃ ρ : z'.base ≅ z.base,
      (H1((dd(hX)).map (mBase).op)).hom.app (op z'.base) (picardPointClass _ hN' z') =
        ((DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1).obj dual(hX, (A.cotangentObject hX hB))).obj.map
          ρ.hom.op (picardPointClass _ hN z) := by
  let := chart.isClosedImmersion
  let := ch(chart).isClosedImmersion
  intro z z'
  let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
  refine (exists_isDerivedDualPicardMap F hF hStk site hX v φ).elim fun α hα => ?_
  refine (exists_isDerivedDualPicardMap F hF hStk site hX v (φ ≫ mBase)).elim fun α' hα' => ?_
  refine (exists_isFlatSectionComparison F hF hStk site hX).elim fun c hc => ?_
  have hP : IsPicardStackOf dual(hX, K) Pic(hX, K) :=
    isPicardStackOf_of_eq _ (dmStackDualPicard_eq F hF hStk site hX v K)
  have hframe' : IsConormalFrame hX hB' A' P.differential (P.iso.hom ≫ φ ≫ mBase) N₁ b₁ chart w s :=
    (congrArg (fun ψ => IsConormalFrame hX hB' A' P.differential ψ N₁ b₁ chart w s) (Category.assoc _ _ _)).mp hframe
  have hq := chart_picardPointClass_of_point F hF hStk site hB q hX a A P φ M Krep rep hrep normal
    ch(chart) h α hα c hc δ b₀ b₁ hb w s
    (IsConormalFrame.changeBase hX hB hB' hr cell A A' P.differential (P.iso.hom ≫ φ) N₁ b₁ chart w s hframe)
    u τ hP _ rfl
  have hp := chart_picardPointClass_of_point F hF hStk site hB' p hX a' A' P (φ ≫ mBase) M' Krep' rep' hrep' normal'
    chart h' α' hα' c hc δ b₀ b₁ hb w s hframe' u τ hP _ rfl
  suffices key : ∀ (m : N₁.carrier.val.obj (op (chart.pointAt u))) (κ : z.base ≅ (bC).obj (chart.pointAt u))
      (κ' : z'.base ≅ (bC).obj (chart.pointAt u))
      (_ : ∀ cl : ((DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1).obj dual(hX, K)).obj.obj (op z.base),
        IsDualSectionClass F hF hStk site hX P z.base cl (flatDualSection F hF hStk site hX c b₁ m κ.hom) →
          picardPointClass dual(hX, K) hP ((Pseudofunctor.CoGrothendieck.map α).obj z) = cl)
      (_ : ∀ cl : ((DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1).obj dual(hX, K)).obj.obj (op z'.base),
        IsDualSectionClass F hF hStk site hX P z'.base cl (flatDualSection F hF hStk site hX c b₁ m κ'.hom) →
          picardPointClass dual(hX, K) hP ((Pseudofunctor.CoGrothendieck.map α').obj z') = cl),
      ∃ ρ : z'.base ≅ z.base,
        (H1((dd(hX)).map (mBase).op)).hom.app (op z'.base) (picardPointClass _ hN' z') =
          ((DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1).obj dual(hX, (A.cotangentObject hX hB))).obj.map
            ρ.hom.op (picardPointClass _ hN z) from
    hq.elim fun κ hκ => hp.elim fun κ' hκ' => key _ κ κ' hκ hκ'
  intro m κ κ' hκ hκ'
  refine (exists_isDualSectionClass F hF hStk site hX P z.base (flatDualSection F hF hStk site hX c b₁ m κ.hom)).elim
    fun cl hcl => ?_
  let ρ : z'.base ≅ z.base := κ' ≪≫ κ.symm
  have hρ : ρ.hom ≫ κ.hom = κ'.hom := by
    simp only [ρ, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hcl' := IsDualSectionClass.map F hF hStk site hcl ρ.hom
  rw [flatDualSection_comp, hρ] at hcl'
  refine ⟨ρ, sheaf_eq_map_of_injective _ _ (H1((dd(hX)).map (φ ≫ mBase).op)) ?_ (hφ _) ρ.hom _ _
    ((picardPointClass_derivedDualMap F hF hStk site hX φ α hα hN hP z).symm.trans (hκ cl hcl))
    ((picardPointClass_derivedDualMap F hF hStk site hX (φ ≫ mBase) α' hα' hN' hP z').symm.trans (hκ' _ hcl')) rfl⟩
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← op_comp]

end

end HodgeAtoms.Stack
