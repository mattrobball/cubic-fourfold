module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.target_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_chart_criterion
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_chart_criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.diagonal_of_scheme
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "StackDiagonal" p:max => relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) p
set_option hygiene false in
set_option quotPrecheck false in
local notation "Fst" q:max => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
set_option hygiene false in
set_option quotPrecheck false in
local notation "Snd" q:max => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "schemeMapToEtaleRingedTopos" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "EtaleStructureMap" i:max => (schemeMapToEtaleRingedTopos i).structureMap

set_option hygiene false in
set_option quotPrecheck false in
local notation "ModuleSheaves" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

open CategoryTheory.Limits
open HodgeAtoms.Nodes.«def».c.square_zero_thickening

open HodgeAtoms.SchemeEtaleZariski
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W


open TauCeti.AlgebraicGeometry.Spaces
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback

attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits

def traceKernel_chart_factorization
    {S Y T T' : Scheme.{0}} [IsAffine T] [IsAffine T']
    (z : Y ⟶ S) [Smooth z] (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Y)) (πP : StackInGroupoids.Hom P (schemeStack T))
    {X : AlgSpace.{0}} (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (ef : Cell(ofAlgSpace X, schemeStack Y; r.vcomp fP, algebraicSpaceStackMap f))
    (eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π)) :=
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism
      (schemeStackMap z) (SDM S) (SDM Y)).structureMap).1
    let J := comparisonIdeal i
    fun (φ : dmModulePullbackObj (SDM Y) hP fP Ω ⟶ dmModulePullbackObj (SDM T) hP πP J) =>
      let ChartsX := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
    fun (A : ChartsX) =>
    let πA := schemeChartToBase A (algebraicSpaceStackMap π)
    let fA := schemeChartToBase A (algebraicSpaceStackMap f)
    fun {V : Scheme.{0}} (jA : A.U ⟶ V) (πA' : V ⟶ T')
      (hsq : IsPullback jA πA πA' i) (hjA : IsSquareZeroThickening jA)
      (gA kA : V ⟶ Y) =>

      let hX := algebraicSpace_isDeligneMumford X
      let d := squareZeroEtaleCoefficientMap hi hjA hsq.w.symm
      ∀ (cΩ : Cell(schemeStack A.U,schemeStack Y; A.toX.vcomp (algebraicSpaceStackMap f), schemeStackMap fA))
        (cJ : Cell(schemeStack A.U,schemeStack T; A.toX.vcomp (algebraicSpaceStackMap π), schemeStackMap πA)),
      let mΩ := chartPullbackComparisonHom hP fP X r f ef Ω A.toX fA cΩ
      let mJ := chartPullbackComparisonHom hP πP X r π eπ J A.toX πA cJ
      ∀ [_hn : IsIso mJ],
      let w := (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism A.toX hX (SDM A.U))).map
        ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism r hP hX)).map φ)
      traceKernel_target_comparison z hjA fA gA kA (mΩ ≫ w ≫ inv mJ ≫ d)

theorem traceKernel_chart_value_intro
    {S Y T T' : Scheme.{0}} [IsAffine T] [IsAffine T']
    (z : Y ⟶ S) [Smooth z] (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Y)) (πP : StackInGroupoids.Hom P (schemeStack T))
    {X : AlgSpace.{0}} (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (ef : Cell(ofAlgSpace X, schemeStack Y; r.vcomp fP, algebraicSpaceStackMap f))
    (eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π)) :
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism
      (schemeStackMap z) (SDM S) (SDM Y)).structureMap).1
    let J := comparisonIdeal i
    ∀ (φ : dmModulePullbackObj (SDM Y) hP fP Ω ⟶ dmModulePullbackObj (SDM T) hP πP J),
      let ChartsX := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
    ∀ (A : ChartsX),
    let πA := schemeChartToBase A (algebraicSpaceStackMap π)
    let fA := schemeChartToBase A (algebraicSpaceStackMap f)
    ∀ {V : Scheme.{0}} (jA : A.U ⟶ V) (πA' : V ⟶ T')
      (hsq : IsPullback jA πA πA' i) (hjA : IsSquareZeroThickening jA)
      (gA kA : V ⟶ Y),

      jA ≫ gA = fA → jA ≫ kA = fA → gA ≫ z = kA ≫ z →
      traceKernel_chart_factorization z i hi hP fP πP r π f ef eπ φ A jA πA' hsq hjA gA kA →
      ∀ (W : Y.Opens) (u : Γ(Y,W)) (_hg : ⊤ ≤ gA ⁻¹ᵁ W) (_hk : ⊤ ≤ kA ⁻¹ᵁ W),
      traceKernel_chart_point_formula z i hi hP fP πP r π f ef eπ φ A jA πA' hsq hjA gA kA W u := by
  intro Ω J φ ChartsX A πA fA V jA πA' hsq hjA gA kA hgA hkA hbase H W u hg hk
  unfold traceKernel_chart_factorization at H
  unfold traceKernel_chart_point_formula
  refine fun cΩ cJ hn => ?_
  exact traceKernel_target_comparison_pointwise z hjA fA gA kA _ hgA hkA hbase (H cΩ cJ) W u hg hk

end HodgeAtoms.Stack
