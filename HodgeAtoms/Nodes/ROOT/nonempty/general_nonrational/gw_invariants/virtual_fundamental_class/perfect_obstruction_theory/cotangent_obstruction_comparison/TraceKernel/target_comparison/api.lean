module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.target_pointwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.diagonal_of_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.target_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.target_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.derived_unit_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.presentation_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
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


/-- Construct the comparison using a factorization of the pulled back cotangent map
and an equality after composing with the restricted difference. -/
theorem traceKernel_target_comparison_intro
    {Y S T T' : Scheme.{u}} (z : Y ⟶ S) {i : T ⟶ T'}
    (hi : IsSquareZeroThickening i)
    (u₀ : T ⟶ Y) (g₁ g₂ : T' ⟶ Y)
    (θ : (modulePullback _ _ (schemeMapToEtaleRingedTopos u₀)).obj
      (sheafDifferentialPair (EtaleStructureMap z)).1 ⟶ cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap i)) :
    let q₁ := schemeStackMap z
    ∀ (W₂ : StackInGroupoids.{u}) (hW₂ : IsDeligneMumford W₂)
    (q₂ : StackInGroupoids.Hom W₂ (schemeStack T')) (hq₂ : HasSeparatedUnramifiedDiagonal q₂)
    (hD₂ : IsDeligneMumford (twoFibreProductStack q₂ q₂))
    (m : W₂.toSchPseudofunctor ⟶ Rep Y)
    (v : Rep T' ⟶ Rep S) (e : m ≫ q₁ ≅ q₂ ≫ v)
    (s : Rep T ⟶ W₂.toSchPseudofunctor) (k₂ : Rep T' ⟶ (twoFibreProductStack q₂ q₂).toSchPseudofunctor)
    (σ₂ : s ≫ StackDiagonal q₂ ≅ schemeStackMap i ≫ k₂)
    (τ : Cell(schemeStack T,schemeStack Y; schemeStackMap u₀, s ≫ m))
    (C₁ : RelativeDmCotangentPresentation (X := (schemeStack Y)) (S := schemeStack S) q₁)
    (C₂ : RelativeDmCotangentPresentation (X := W₂) (S := schemeStack T') q₂)
    (A₂ : RelativeDmCotangentPresentation (X := W₂) (S := twoFibreProductStack q₂ q₂) (StackDiagonal q₂))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T') (schemeStackMap i)),
    (k₂ ≫ Fst q₂) ≫ m = schemeStackMap g₁ →
    (k₂ ≫ Snd q₂) ≫ m = schemeStackMap g₂ →
    let hW₁ : IsDeligneMumford (schemeStack Y) := SchemeDM Y
    let t : Rep T ⟶ Rep Y := schemeStackMap u₀
    let hS := SchemeDM S
    let hV := SchemeDM T'
    let L := dmEtaleCotangentComplex q₁ hW₁ hS
    let L' := dmEtaleCotangentComplex q₂ hW₂ hV
    let K := (dmStackDerivedPullback t hW₁ (SchemeDM T)).obj L
    let K' := (dmStackDerivedPullback s hW₂ (SchemeDM T)).obj L'
    let J := cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap i)
    let φ := (inducedEtaleRingedToposMorphism q₁ hS hW₁).structureMap
    let g := inducedEtaleRingedToposMorphism t hW₁ (SchemeDM T)
    let Ω := (sheafDifferentialPair φ).1
    let α := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ).choose
    let G := ringedToposTotalLeftPullback _ _ g
      ∀ (hK' : K'.IsLE 0)
        (hΔ' : ((dmStackDerivedPullback s hW₂ (SchemeDM T)).obj
          (dmEtaleCotangentComplex (X := W₂) (S := twoFibreProductStack q₂ q₂) (StackDiagonal q₂) hW₂ hD₂)).IsLE (-1)),
      ∀ (u : K ⟶ K'),
      (dmEtaleDerivedTwoMorphism hW₁ (SchemeDM T) τ).hom.app L ≫
        (dmDerivedPullbackCompIso m s hW₁ hW₂ (SchemeDM T)).hom.app L ≫
        (dmStackDerivedPullback s hW₂ (SchemeDM T)).map
          (ringedToposCotangentBaseChange (inducedEtaleRingedToposMorphism q₁ hS hW₁)
            (inducedEtaleRingedToposMorphism q₂ hV hW₂)
            (inducedEtaleRingedToposMorphism v hS hV)
            (inducedEtaleRingedToposMorphism m hW₁ hW₂)
            ((ringedToposIsoSymm (etaleRingedToposCompositionIso q₁ m hS hW₁ hW₂)).trans
              ((etaleRingedToposTwoCellIso hS hW₂ e).trans
                (etaleRingedToposCompositionIso v q₂ hS hV hW₂)))) = u →
      u ≫ derivedCotangentDifferenceTransport K' _ hK' hΔ'
          (dmEtaleTestDiagonalHomologyIso hW₂ hV q₂ hq₂ hD₂ s) J
          (dmSquareZeroCotangentMap (X := W₂) (S := twoFibreProductStack q₂ q₂) hW₂ hD₂ i (StackDiagonal q₂) s k₂ σ₂ A₂ B ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app
            (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) ≫
          (cotangentSquareZeroQuotientTruncation (EtaleStructureMap i)
            (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom) =
        (G.map α ≫ ringedToposSinglePullbackComparison g 0 Ω) ≫
          (DerivedCategory.singleFunctor _ 0).map θ →
      traceKernel_target_comparison z hi u₀ g₁ g₂ θ := by
  intro q₁ W₂ hW₂ q₂ hq₂ hD₂ m v e s k₂ σ₂ τ C₁ C₂ A₂ B hf hs
    hW₁ t hS hV L L' K K' J φ g Ω α G hK' hΔ' u hu hdiff
  let hD₁ := dmRelativeSelfProduct_isDeligneMumford hW₁ hS q₁
  let A₁ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := StackDiagonal q₁)
    hW₁ hD₁.isAlgebraicStack (Classical.choice hD₁.isAlgebraicStack.nonempty_smoothAtlas)
  let hT := SDM T
  let idCell : Cell(schemeStack T, schemeStack T;
      Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor,
      schemeStackMap (𝟙 T)) :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapId
      (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj T))).symm ≪≫
      eqToIso (congrArg algebraicSpaceStackMap (CategoryTheory.Functor.map_id AlgSpace.ofScheme T).symm)
  let Θ := (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) t ≪≫ τ).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) idCell t
  unfold traceKernel_target_comparison
  refine fun R H => H W₂ hW₂ q₂ hq₂ hD₂ m v e s k₂ σ₂ Θ C₁ C₂ A₁ A₂ B hf hs hK' hΔ' ?_
  have hc := traceKernel_derived_unit_cancel (X := schemeStack Y) (Y := schemeStack T)
    hW₁ hT τ idCell L
  have hd := dmCotangentPresentationIso_descent hW₁ hS hW₂ hV e C₁ C₂
  refine (Category.assoc _ _ _).symm.trans ?_
  refine Eq.trans ?_ hdiff
  refine congrArg (fun l => l ≫ _) ?_
  dsimp only at hc
  rw [hd]
  rw [← Category.assoc _ ((dmEtaleDerivedTwoMorphism hW₁ hT Θ).inv.app L), ← Category.assoc]
  exact (congrArg (fun l => l ≫ _) hc).trans hu

end HodgeAtoms.Stack
