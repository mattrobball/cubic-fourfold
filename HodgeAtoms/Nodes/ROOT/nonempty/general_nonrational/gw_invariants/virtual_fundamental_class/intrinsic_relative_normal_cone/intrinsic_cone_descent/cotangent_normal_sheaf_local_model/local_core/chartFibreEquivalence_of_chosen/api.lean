module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFibreEquivalence_of_chosen
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFibreEquivalence_of_chosen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small

public section
open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack.CotangentLocal
universe w

set_option backward.isDefEq.respectTransparency false in
/-- Apply a chart comparison to a specified global dual. The transitivity
witness can be supplied for any localization of the étale slice. -/
theorem ChartFibreComparison.fibres
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {U : C} {V : D}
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
    {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    {v : Sheaf.RingedToposMorphism R T}
    {vSlice : Sheaf.RingedToposMorphism (R.over U) (T.over V)}
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} {dFl : M ⟶ G}
    (comparison : ChartFibreComparison U V R T v vSlice dFl)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    (L : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))
    (Dglobal : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))) :
    letI mon := derived_monoidal_structure T
    let pulledL := (Sheaf.ringedToposTotalLeftPullback R T v).obj L
    let chosenDual : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (@ihom _ _ _ pulledL ((derivedSheafMonoidalClosedData T).closed pulledL)).obj (𝟙_ _)
    Dglobal = chosenDual →
    let OU := T.over V
    let FlU := SheafOfModules.{w} (ringCatSheaf OU)
    let EtU := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let res := SheafOfModules.overFunctor.{w} (ringCatSheaf R) U
    letI hLim : PreservesFiniteLimits res := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
    letI hColim : PreservesFiniteColimits res := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
    letI hAdd : res.Additive := ⟨by intros; rfl⟩
    (∀ [HasDerivedCategory.{w} EtU],
    let restrictEt := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R)) (C₂ := EtU)
    let dEt := (Sheaf.moduleDirectImage vSlice).map dFl
    let LU := restrictEt.obj L
    Nonempty (NormalChartTransitivityData dEt LU)) →
    let dualArrow := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map dFl.op)
    let Krep := (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))).objPreimage Dglobal
    let globalTrunc := (goodTruncationArrow _).obj Krep
    let g := (SheafOfModules.toSheaf (ringCatSheaf T)).mapArrow.obj globalTrunc
    let a := (SheafOfModules.toSheaf (ringCatSheaf OU)).mapArrow.obj dualArrow
    ∀ Z : Over V, Nonempty (CategoryTheory.Equivalence
      ((abelianQuotientStack K g.left g.right g.hom).obj ⟨op Z.left⟩)
      ((abelianQuotientStack (K.over V) a.left a.right a.hom).obj ⟨op Z⟩)) := by
  intro pulledL chosenDual hD OU FlU EtU res h
  subst Dglobal
  let := derivedSheafLocallySmall (ringCatSheaf (R.over U))
  let := derivedSheafLocallySmall (ringCatSheaf (T.over V))
  let locEt : HasDerivedCategory.{w} EtU :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso EtU (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EtU))
  let locFl : HasDerivedCategory.{w} FlU :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso FlU (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard FlU))
  obtain ⟨witness⟩ := @h locEt
  unfold ChartFibreComparison at comparison
  exact comparison L ((DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))).objPreimage chosenDual) witness rfl

end HodgeAtoms.Stack.CotangentLocal
