module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.exists_normalFibreEquivalence_of_chartSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chosen_props
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
public section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

open MonoidalClosed
namespace HodgeAtoms.Stack.CotangentLocal

universe w

set_option backward.isDefEq.respectTransparency false in
/-- Fibre comparison for a differential on the flat slice. The comparison
is required for every transitivity witness and representative of the global dual. -/
def ChartFibreComparison
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [∀ Z : Over V, HasWeakSheafify ((K.over V).over Z) (Type w)]
    [∀ Z : Over V, ((K.over V).over Z).WEqualsLocallyBijective (Type w)]
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (v : Sheaf.RingedToposMorphism R T)
    (vSlice : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (dFl : M ⟶ G) : Prop :=
    let OU := T.over V
    let FlU := SheafOfModules.{w} (ringCatSheaf OU)
    let EtU := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let res := SheafOfModules.overFunctor.{w} (ringCatSheaf R) U
    letI hLim : PreservesFiniteLimits res := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
    letI hColim : PreservesFiniteColimits res := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
    letI hAdd : res.Additive := ⟨by intros; rfl⟩
    ∀ [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
      [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
      [HasDerivedCategory.{w} EtU] [HasDerivedCategory.{w} FlU]
      (L : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))
      (Krep : CochainComplex (SheafOfModules.{w} (ringCatSheaf T)) ℤ),
    let dualArrow := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map dFl.op)
    let restrictEt := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R)) (C₂ := EtU)
    let dEt := (Sheaf.moduleDirectImage vSlice).map dFl
    let LU := restrictEt.obj L
    NormalChartTransitivityData dEt LU →
    letI mon := derived_monoidal_structure T
    let pulledL := (Sheaf.ringedToposTotalLeftPullback R T v).obj L
    let chosenDual : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (@ihom _ _ _ pulledL ((derivedSheafMonoidalClosedData T).closed pulledL)).obj (𝟙_ _)
    let globalTrunc := (goodTruncationArrow _).obj Krep
    Krep = (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))).objPreimage chosenDual →
      let g := (SheafOfModules.toSheaf (ringCatSheaf T)).mapArrow.obj globalTrunc
      let a := (SheafOfModules.toSheaf (ringCatSheaf OU)).mapArrow.obj dualArrow
      ∀ Z : Over V, Nonempty (CategoryTheory.Equivalence
        ((abelianQuotientStack K g.left g.right g.hom).obj ⟨op Z.left⟩)
        ((abelianQuotientStack (K.over V) a.left a.right a.hom).obj ⟨op Z⟩))

set_option backward.isDefEq.respectTransparency false in
/-- Use the two slice restriction identifications and the ringed square of
a chart to compare the two quotient fibres. -/
theorem chartFibreEquivalence_of_sliceData
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [∀ Z : Over V, HasWeakSheafify ((K.over V).over Z) (Type w)]
    [∀ Z : Over V, ((K.over V).over Z).WEqualsLocallyBijective (Type w)]
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (v : Sheaf.RingedToposMorphism R T)
    {chartMap : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V)}
    (c : ChartSliceData R T v U V chartMap)
    {B : Type*} [Category* B]
    (toFlat : B ⥤ SheafOfModules.{w} (ringCatSheaf (T.over V)))
    {M G : B} (δ : M ⟶ G) :
    let vSlice := c.vA
    let ε := Sheaf.modulePullbackDirectImageCounit (R.over U) (T.over V) vSlice
    (IsIso (ε.app (toFlat.obj M)) ∧ IsIso (ε.app (toFlat.obj G)) ∧
      let H := toFlat.obj G
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (T.over V)) H ∧
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf (R.over U))
          ((Sheaf.moduleDirectImage vSlice).obj H)) →
    ChartFibreComparison U V R T v vSlice (toFlat.map δ) := by
  intro vSlice ε coeff
  let dFl := toFlat.map δ
  unfold ChartFibreComparison
  intro OU FlU EtU res locEt locFl locEtU locFlU L Krep
    dualArrow restrictEt dEt LU chart pulledL chosenDual globalTrunc hRep
  have : PreservesFiniteLimits res := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
  have : PreservesFiniteColimits res := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
  have : res.Additive := ⟨by intros; rfl⟩
  let resFl := SheafOfModules.overFunctor.{w} (ringCatSheaf T) V
  have : PreservesFiniteLimits resFl := (sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
  have : PreservesFiniteColimits resFl := (sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
  have : resFl.Additive := ⟨by intros; rfl⟩
  have := modulePullback_additive _ _ vSlice
  exact exists_normalFibreEquivalence_of_chartSlice U V R T v c.rEt c.rFl vSlice c.square
    c.hModuleEt c.hModuleFl L Krep dFl c.eFl c.hStructFl chart hRep
    coeff.1 coeff.2.1 coeff.2.2.1 coeff.2.2.2


attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- On a scheme chart, the transitivity identification for the actual
realized differential identifies the fibres of the global dual quotient
with those of the dual of the two-term presentation. -/
theorem chartFibreEquivalence_of_chosen
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (structureSheafCommRing (sliceExtension F))
      site.structureSheafAsSmall.{0, 1, 1})
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hX v) :
    let X := sliceExtension F
    let R := structureSheafCommRing.{0} X
    let T := site.structureSheafAsSmall.{0, 1, 1}
    let Charts := InducedCategory (AlgebraicSpaceEtaleObject X)
      (fun Z : SchemeChartEtaleObjectData X => Z.object)
    let q : Charts ⥤ AsSmall.{1} F.CoGrothendieck := schemeChartToBigFlat F ⋙ AsSmall.up
    let p : Charts ⥤ AlgebraicSpaceEtaleObject X := inducedFunctor _
    let b := q ⋙ (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    ∀
      (d : v.geometric.R ⋙ sheafToPresheaf (etaleTopology X) (Type 1) ⋙
          (Functor.whiskeringLeft _ _ _).obj p.op ≅
        sheafToPresheaf _ (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
      (Z : Charts)
      (dat : ∀ Z : Charts, ChartSliceData R T v (p.obj Z) (q.obj Z)
        (geometricChartComparison p q v.geometric d Z))
      {Y : Scheme.{0}} (same : (b.obj Z).left = Y)
      {M G : QuasicoherentSheaf Y} (δ : M ⟶ G),
      Scheme.Modules.isFiniteLocallyFree Y G.obj →
    let U := p.obj Z
    let V := q.obj Z
    let toFlat : QuasicoherentSheaf Y ⥤ SheafOfModules.{1} (ringCatSheaf (T.over V)) :=
      same ▸ (flatSlice_vectorModuleRealization F site V).choose_spec.choose
    ChartFibreComparison U V R T v (dat Z).vA (toFlat.map δ) := by
  refine fun d Z dat {Y} same {M G} δ hg => ?_
  refine chartFibreEquivalence_of_sliceData _ _ _ _ v (dat Z) _ δ ?_
  exact chartChosenCoefficientProperties F hF hStk site hX v hv d Z dat same M G hg

end HodgeAtoms.Stack.CotangentLocal
