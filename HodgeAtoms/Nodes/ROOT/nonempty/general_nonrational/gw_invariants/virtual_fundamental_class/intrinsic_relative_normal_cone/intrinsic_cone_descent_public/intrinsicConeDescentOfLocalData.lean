module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.intrinsicConeDescentData
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_linear_picard_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.intrinsicConeDescentLocalBundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.intrinsicConeDescentAssemble

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

set_option cleanup.letToHave false in
/-- The data of the intrinsic cone descent, built on any local cone data equal to the witness chosen
by `localConeClosedSubstack`. -/
theorem intrinsicConeDescentData_of_localData.{u₁, u₂} {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (S : StackOver Base) (hS : IsAlgebraicStack S.X) (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (pOver : p ≫ S.toBase ≅ (StackOver.ofSlice F hF hStk).toBase)
    (relativeDM : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) S.X),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (joint : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p) (R : SpaceRep c.toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p)
    (localData : Σ chartModel : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase,
      RelativeConeLocalInclusions chartModel)
    (hLocalData : localData = (localConeClosedSubstack F hF hStk site hX S hS smoothS
      finiteS p finiteX pOver relativeDM A (fun c => c) joint a).choose) :
    ∃ descent : IntrinsicConeDescentData.{u₁, u₂} F hF hStk site S hS smoothS finiteS
        p pOver relativeDM finiteX joint a hX A,
      descent.coneWitness.localData = localData := by
  let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
  let L := A.cotangentObject hX hS
  let Pflat := dmStackDualPicard F hF hStk site hX v L
  let K := (DmStackDualComplex F hF hStk site hX v
    (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj (op L)
  let trunc := (goodTruncationArrow Modules(FlatRing(site))).obj
    ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage K)
  let moduleLinear := (moduleQuotient_linearPicard (FlatRing(site)) trunc.hom).choose
  obtain ⟨hCanon, hReal⟩ := intrinsicConeDescentLocalBundle.{u₁, u₂} F hF hStk site S hS smoothS
    finiteS p pOver relativeDM finiteX joint a hX A localData hLocalData
  refine (derivedDualLinearPicardBridge F hF hStk site S hS p hX A Pflat rfl trunc rfl
    moduleLinear rfl).elim fun linearFlat h1 => ?_
  refine ((hasDerivedLinearPicardEquivalence_iff F hF hStk site hX v L Pflat rfl trunc rfl
    moduleLinear rfl linearFlat).mp h1).elim fun picardModel h1 => ?_
  refine h1.2.1.elim fun scalarModel h1s => ?_
  have hDer : hasDerivedLinearPicardEquivalence F hF hStk site hX v L Pflat rfl trunc rfl
      moduleLinear rfl linearFlat :=
    (hasDerivedLinearPicardEquivalence_iff F hF hStk site hX v L Pflat rfl trunc rfl
      moduleLinear rfl linearFlat).mpr
      ⟨picardModel, h1.1, ⟨scalarModel, h1s.1, h1s.2⟩, h1.2.2⟩
  exact intrinsicConeDescentAssemble.{u₁, u₂} F hF hStk site S hS smoothS finiteS p pOver
    relativeDM finiteX joint a hX A localData hCanon hReal Pflat rfl trunc rfl moduleLinear rfl
    linearFlat picardModel hDer h1.2.2
    (normalSheafActionModelComparison F hF hStk site S hS smoothS finiteS p pOver
      relativeDM finiteX joint a hX A Pflat rfl trunc rfl moduleLinear rfl localData hLocalData
      linearFlat picardModel h1.1 scalarModel)

end HodgeAtoms.Stack
