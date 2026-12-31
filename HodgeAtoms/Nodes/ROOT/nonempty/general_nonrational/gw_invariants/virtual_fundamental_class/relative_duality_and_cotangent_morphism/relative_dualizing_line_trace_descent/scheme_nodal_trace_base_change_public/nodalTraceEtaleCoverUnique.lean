module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_derived_base_change_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal.scheme_derived_pullback_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.api
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.api.derivedPullbackStructureSheafIso_hom
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import StacksFrontier.AlgebraicGeometry.QuasiCoherent.Coherator.FlatPullback
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.Zariski
import StacksFrontier.AlgebraicGeometry.Descent.FpqcEffective023T
import StacksFrontier.AlgebraicGeometry.Artin.ContractionEtaleDescent
import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
import Mathlib.CategoryTheory.Sites.Hypercover.ZeroFamily
import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizingSheafCurveFibres
import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.GlobalBaseChange
import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DualizingTwistChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent.child2.affine_open.etale_prestack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent.child1

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Opposite Pseudofunctor.LocallyDiscreteOpToCat
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent (invertibleSheafPseudofunctor etale_invertible_sheaf_isPrestackFor)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedPullbackCompComparison derivedPullbackSquareIso
  derivedStructureSheaf derivedPullbackStructureSheafIso
  pullback pullbackId pullbackComp pullbackCongr)

attribute [local instance] Stacks.AlgebraicGeometry.preservesFiniteColimits_modulesPullback 

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

local notation "NodalComplex[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "OneTerm[" C "]" => CochainComplex.singleFunctor (Scheme.Modules C) (-1)

set_option quotPrecheck false in
local notation "DualizingLine[" f "]" =>
  schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)

set_option quotPrecheck false in
local notation "Comparison[" f ", " f' ", " g ", " g' ", " sq "]" =>
  derivedPushforwardBaseChange f f' g g' (CommSq.mk (CommSq.w (IsPullback.toCommSq sq)))

set_option quotPrecheck false in
local notation "Shift[" C ", " C' ", " g' ", " L ", " β "]" =>
  α[g'].app (OneTerm[C].obj L) ≫ DerivedCategory.Q.map
    (((HomologicalComplex.singleMapHomologicalComplex (pullback g')
      (ComplexShape.up ℤ) (-1)).hom.app L) ≫ OneTerm[C'].map β)


open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedPullbackCompComparison derivedPullbackSquareIso
  derivedStructureSheaf derivedPullbackStructureSheafIso
  pullback pullbackId pullbackComp pullbackCongr)

/-- The one-term complex of an invertible sheaf is `K`-flat with flat terms. -/
private theorem nodalLineSingleComplexInKFlat {S C : Scheme.{u}} (f : C ⟶ S)
    [PrestableFamily f] :
    let K := (CochainComplex.singleFunctor C.Modules (-1)).obj DualizingLine[f]
    CochainComplex.IsKFlat K ∧ ∀ n, _root_.Flat.{u} C.sheaf (K.X n) := by
  intro K
  haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C DualizingLine[f] :=
    schemeNodalDualizingLine_isInvertible (𝟙 S) f f (Category.comp_id f)
  haveI := TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := DualizingLine[f])
  have hflatL : _root_.Flat.{u} C.sheaf DualizingLine[f] := by
    letI : Closed DualizingLine[f] :=
      (Scheme.Modules.instMonoidalClosed C).closed DualizingLine[f]
    let D : C.Modules := (ihom DualizingLine[f]).obj (MonoidalCategoryStruct.tensorUnit C.Modules)
    letI : ExactPairing D DualizingLine[f] :=
      TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := DualizingLine[f])
    letI : ExactPairing DualizingLine[f] D := BraidedCategory.exactPairing_swap D _
    letI : (MonoidalCategory.tensorLeft DualizingLine[f]).IsRightAdjoint :=
      (tensorLeftAdjunction DualizingLine[f] D).isRightAdjoint
    exact (exactFunctor_iff (C := C.Modules) (D := C.Modules)
      (MonoidalCategory.tensorLeft DualizingLine[f])).2 ⟨inferInstance, inferInstance⟩
  have hflat0 : ∀ M : C.Modules, Limits.IsZero M → _root_.Flat.{u} C.sheaf M := by
    intro M hM
    have e : (Functor.const C.Modules).obj M ≅ MonoidalCategory.tensorLeft M :=
      NatIso.ofComponents
        (fun Y => hM.iso (Functor.map_isZero (MonoidalCategory.tensorRight Y) hM))
        (fun {Y Y'} φ => hM.eq_of_src _ _)
    have hG : Limits.IsZero ((Functor.const C.Modules).obj M) :=
      (Functor.isZero_iff _).2 (fun Y => hM)
    haveI : Limits.PreservesFiniteLimits ((Functor.const C.Modules).obj M) :=
      ⟨fun {J} _ _ => ((Functor.const C.Modules).obj M).preservesLimitsOfShape_of_isZero hG J⟩
    haveI : Limits.PreservesFiniteColimits ((Functor.const C.Modules).obj M) :=
      ⟨fun {J} _ _ => ((Functor.const C.Modules).obj M).preservesColimitsOfShape_of_isZero hG J⟩
    exact (exactFunctor_iff (MonoidalCategory.tensorLeft M)).2
      ⟨Limits.preservesFiniteLimits_of_natIso e, Limits.preservesFiniteColimits_of_natIso e⟩
  have hflat : ∀ n, _root_.Flat.{u} C.sheaf (K.X n) := by
    intro n
    by_cases hn : n = -1
    · subst hn
      rw [HomologicalComplex.single_obj_X_self]
      exact hflatL
    · exact hflat0 _ (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)
  have hkflat : CochainComplex.IsKFlat K := by
    have hex : exactFunctor C.Modules C.Modules
        (MonoidalCategory.tensorLeft DualizingLine[f]) := hflatL
    haveI : Limits.PreservesFiniteLimits (MonoidalCategory.tensorLeft DualizingLine[f]) :=
      ((exactFunctor_iff (C := C.Modules) (D := C.Modules)
        (MonoidalCategory.tensorLeft DualizingLine[f])).mp hex).1
    haveI : Limits.PreservesFiniteColimits (MonoidalCategory.tensorLeft DualizingLine[f]) :=
      ((exactFunctor_iff (C := C.Modules) (D := C.Modules)
        (MonoidalCategory.tensorLeft DualizingLine[f])).mp hex).2
    exact CochainComplex.isKFlat_single_of_flat _ _
  exact ⟨hkflat, hflat⟩

private theorem nodalLineCounitIso {S C C' : Scheme.{u}} (f : C ⟶ S)
    [PrestableFamily f] (g' : C' ⟶ C) :
    IsIso (α[g'].app (OneTerm[C].obj DualizingLine[f])) := by
  let K0 := (CochainComplex.singleFunctor C.Modules (-1)).obj DualizingLine[f]
  let CY : ObjectProperty (CochainComplex C.Modules ℤ) :=
    fun K => CochainComplex.IsKFlat K ∧ ∀ n, _root_.Flat.{u} C.sheaf (K.X n)
  have hc := schemeDerivedPullbackCounitIso g' CY (fun K => K.property)
    ⟨K0, nodalLineSingleComplexInKFlat f⟩
  have he1 : (DerivedCategory.quotientCompQhIso C.Modules).hom.app K0 ≫
      (DerivedCategory.quotientCompQhIso C.Modules).inv.app K0 = 𝟙 _ := by
    rw [← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app]
  have he2 : (DerivedCategory.quotientCompQhIso C.Modules).inv.app K0 ≫
      (DerivedCategory.quotientCompQhIso C.Modules).hom.app K0 = 𝟙 _ := by
    rw [← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app]
  haveI hIso1 : IsIso (L[g'].map ((DerivedCategory.quotientCompQhIso C.Modules).hom.app K0)) := by
    refine ⟨L[g'].map ((DerivedCategory.quotientCompQhIso C.Modules).inv.app K0), ?_, ?_⟩
    · calc L[g'].map ((DerivedCategory.quotientCompQhIso C.Modules).hom.app K0) ≫
            L[g'].map ((DerivedCategory.quotientCompQhIso C.Modules).inv.app K0)
          = L[g'].map ((DerivedCategory.quotientCompQhIso C.Modules).hom.app K0 ≫
              (DerivedCategory.quotientCompQhIso C.Modules).inv.app K0) :=
              (CategoryTheory.Functor.map_comp (L[g']) _ _).symm
        _ = L[g'].map (𝟙 _) := by rw [he1]
        _ = 𝟙 _ := CategoryTheory.Functor.map_id (L[g']) _
    · calc L[g'].map ((DerivedCategory.quotientCompQhIso C.Modules).inv.app K0) ≫
            L[g'].map ((DerivedCategory.quotientCompQhIso C.Modules).hom.app K0)
          = L[g'].map ((DerivedCategory.quotientCompQhIso C.Modules).inv.app K0 ≫
              (DerivedCategory.quotientCompQhIso C.Modules).hom.app K0) :=
              (CategoryTheory.Functor.map_comp (L[g']) _ _).symm
        _ = L[g'].map (𝟙 _) := by rw [he2]
        _ = 𝟙 _ := CategoryTheory.Functor.map_id (L[g']) _
  have he3 : (DerivedCategory.quotientCompQhIso C'.Modules).inv.app
        (((Scheme.Modules.pullback g').mapHomologicalComplex (ComplexShape.up ℤ)).obj K0) ≫
      (DerivedCategory.quotientCompQhIso C'.Modules).hom.app
        (((Scheme.Modules.pullback g').mapHomologicalComplex (ComplexShape.up ℤ)).obj K0) = 𝟙 _ := by
    rw [← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app]
  have he4 : (DerivedCategory.quotientCompQhIso C'.Modules).hom.app
        (((Scheme.Modules.pullback g').mapHomologicalComplex (ComplexShape.up ℤ)).obj K0) ≫
      (DerivedCategory.quotientCompQhIso C'.Modules).inv.app
        (((Scheme.Modules.pullback g').mapHomologicalComplex (ComplexShape.up ℤ)).obj K0) = 𝟙 _ := by
    rw [← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app]
  haveI hIso2 : IsIso ((DerivedCategory.quotientCompQhIso C'.Modules).inv.app
      (((Scheme.Modules.pullback g').mapHomologicalComplex (ComplexShape.up ℤ)).obj K0)) :=
    ⟨(DerivedCategory.quotientCompQhIso C'.Modules).hom.app _, he3, he4⟩
  have hc' : IsIso (L[g'].map ((DerivedCategory.quotientCompQhIso C.Modules).hom.app K0) ≫
      α[g'].app K0 ≫ (DerivedCategory.quotientCompQhIso C'.Modules).inv.app
        (((Scheme.Modules.pullback g').mapHomologicalComplex (ComplexShape.up ℤ)).obj K0)) := hc
  exact (isIso_comp_right_iff _ _).mp ((isIso_comp_left_iff _ _).mp hc')

/-- For a pullback square of a cover, an automorphism `u` of the nodal line whose pushforward
trace is the given trace pulls back to the identity, using the base-change trace square and the
universal property on the total spaces. -/
private theorem nodalTrace_cover_pullback_eq_id
    (b : ∀ {S C S' C' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S} {g' : C' ⟶ C}
        {f' : C' ⟶ S'} (hf : PrestableFamily f) (sq : IsPullback g' f' f g),
        letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
        (pullback g').obj (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf) ≅
          DualizingLine[f'])
    (tr : ∀ {S C : Scheme.{u}} (f : C ⟶ S) [PrestableFamily f],
      R[f].obj (NodalComplex[C].obj DualizingLine[f]) ⟶ derivedStructureSheaf S)
    (hbij : ∀ {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [CompactSpace C]
      [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f]
      (K : DerivedCategory C.Modules),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) →
      Function.Bijective (fun t : K ⟶ NodalComplex[C].obj DualizingLine[f] =>
        R[f].map t ≫ tr f))
    (hsq : ∀ {S C S' C' : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [CompactSpace C]
      [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f]
      (g : S' ⟶ S) (g' : C' ⟶ C) (f' : C' ⟶ S') (sq : IsPullback g' f' f g)
      [CompactSpace S'] [QuasiSeparatedSpace S'],
      letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
      let L := DualizingLine[f]
      let ω := NodalComplex[C].obj L
      let c := (Comparison[f, f', g, g', sq]).app ω
      let d := Shift[C, C', g', L, (b (inferInstance : PrestableFamily f) sq).hom]
      c ≫ R[f'].map d ≫ tr f' =
        L[g].map (tr f) ≫ (derivedPullbackStructureSheafIso g).hom)
    {S C C' : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [CompactSpace C]
    [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f]
    {S' : Scheme.{u}} (g : S' ⟶ S) (g' : C' ⟶ C) (f' : C' ⟶ S') (sq : IsPullback g' f' f g)
    [CompactSpace S'] [QuasiSeparatedSpace S'] [CompactSpace C'] [QuasiSeparatedSpace C']
    (hC' : PrestableFamily f')
    (u : DualizingLine[f] ⟶ DualizingLine[f])
    (τ : R[f].obj (NodalComplex[C].obj (DualizingLine[f])) ⟶ derivedStructureSheaf S)
    (ht : R[f].map (NodalComplex[C].map u) ≫ tr f = τ)
    (hτ : (Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj (DualizingLine[f])) ≫
            R[f'].map (Shift[C, C', g', DualizingLine[f], (b (inferInstance : PrestableFamily f) sq).hom]) ≫
            tr f' =
          L[g].map τ ≫ (derivedPullbackStructureSheafIso g).hom) :
    (pullback g').map u = (pullback g').map (𝟙 (DualizingLine[f])) := by
  haveI hInv' : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C' DualizingLine[f'] :=
    schemeNodalDualizingLine_isInvertible (𝟙 S') f' f' (Category.comp_id f')
  have hω' : ∀ j : ℤ, ((DerivedCategory.homologyFunctor C'.Modules j).obj
      (NodalComplex[C'].obj DualizingLine[f'])).IsQuasicoherent := by
    intro j
    exact Stacks.Duality.isQuasicoherent_homology_singleFunctor_obj_of_degree
      DualizingLine[f'] (TauCeti.AlgebraicGeometry.SheafOfModules.isQuasicoherent_of_isInvertible) (-1) j
  -- notations for the two maps
  set d := Shift[C, C', g', DualizingLine[f], (b (inferInstance : PrestableFamily f) sq).hom] with hd
  -- the trace square of `tr` at the pulled-back family and the one of `τ`
  have hsqf : (Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj (DualizingLine[f])) ≫
      R[f'].map d ≫ tr f' =
      L[g].map (tr f) ≫ (derivedPullbackStructureSheafIso g).hom :=
    hsq (S := S) (C := C) (S' := S') (C' := C') f g g' f' sq
  have hτ' : (Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj (DualizingLine[f])) ≫
      R[f'].map d ≫ tr f' =
      L[g].map τ ≫ (derivedPullbackStructureSheafIso g).hom := hτ
  haveI hcIso : IsIso ((Comparison[f, f', g, g', sq]).app
      (NodalComplex[C].obj (DualizingLine[f]))) :=
    nodalLineDerivedBaseChangeIsIso f g g' f' sq
  -- the naturality square of the base-change comparison against the map `u`
  have hnat : L[g].map (R[f].map (NodalComplex[C].map u)) ≫
      (Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj (DualizingLine[f])) =
      (Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj (DualizingLine[f])) ≫
        R[f'].map (L[g'].map (NodalComplex[C].map u)) :=
    (Comparison[f, f', g, g', sq]).naturality (NodalComplex[C].map u)
  -- cancel the base-change comparison on the left
  have hcancel : R[f'].map d ≫ tr f' =
      R[f'].map (L[g'].map (NodalComplex[C].map u) ≫ d) ≫ tr f' := by
    have hY : (Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj (DualizingLine[f])) ≫
          (R[f'].map d ≫ tr f') =
        L[g].map (R[f].map (NodalComplex[C].map u)) ≫
          ((Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj (DualizingLine[f])) ≫
            (R[f'].map d ≫ tr f')) := by
      calc (Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj (DualizingLine[f])) ≫
              (R[f'].map d ≫ tr f')
          = L[g].map τ ≫ (derivedPullbackStructureSheafIso g).hom := hτ'
        _ = L[g].map (R[f].map (NodalComplex[C].map u) ≫ tr f) ≫
              (derivedPullbackStructureSheafIso g).hom := by rw [← ht]
        _ = (L[g].map (R[f].map (NodalComplex[C].map u)) ≫ L[g].map (tr f)) ≫
              (derivedPullbackStructureSheafIso g).hom := by rw [Functor.map_comp]
        _ = L[g].map (R[f].map (NodalComplex[C].map u)) ≫
              (L[g].map (tr f) ≫ (derivedPullbackStructureSheafIso g).hom) :=
              Category.assoc _ _ _
        _ = L[g].map (R[f].map (NodalComplex[C].map u)) ≫
              ((Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj (DualizingLine[f])) ≫
                (R[f'].map d ≫ tr f')) := by rw [hsqf]
    have hY2 : L[g].map (R[f].map (NodalComplex[C].map u)) ≫
          ((Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj (DualizingLine[f])) ≫
            (R[f'].map d ≫ tr f')) =
        (Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj (DualizingLine[f])) ≫
          (R[f'].map (L[g'].map (NodalComplex[C].map u)) ≫ R[f'].map d ≫ tr f') := by
      conv_lhs => rw [← Category.assoc]
      rw [hnat]
      exact Category.assoc _ _ _
    have hcomb : (Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj (DualizingLine[f])) ≫
          (R[f'].map d ≫ tr f') =
        (Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj (DualizingLine[f])) ≫
          (R[f'].map (L[g'].map (NodalComplex[C].map u)) ≫ R[f'].map d ≫ tr f') :=
      hY.trans hY2
    have h4 : R[f'].map d ≫ tr f' =
        R[f'].map (L[g'].map (NodalComplex[C].map u)) ≫ R[f'].map d ≫ tr f' := by
      haveI hcIso' : IsIso ((Comparison[f, f', g, g', sq]).app
          (NodalComplex[C].obj (DualizingLine[f]))) := hcIso
      calc R[f'].map d ≫ tr f'
          = inv ((Comparison[f, f', g, g', sq]).app
              (NodalComplex[C].obj (DualizingLine[f]))) ≫
              (Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj (DualizingLine[f])) ≫
              (R[f'].map d ≫ tr f') := by rw [IsIso.inv_hom_id_assoc]
        _ = inv ((Comparison[f, f', g, g', sq]).app
              (NodalComplex[C].obj (DualizingLine[f]))) ≫
              ((Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj (DualizingLine[f])) ≫
                (R[f'].map (L[g'].map (NodalComplex[C].map u)) ≫ R[f'].map d ≫ tr f')) := by
              rw [hcomb]
        _ = R[f'].map (L[g'].map (NodalComplex[C].map u)) ≫ R[f'].map d ≫ tr f' := by
              rw [IsIso.inv_hom_id_assoc]
    calc R[f'].map d ≫ tr f'
        = R[f'].map (L[g'].map (NodalComplex[C].map u)) ≫ R[f'].map d ≫ tr f' := h4
      _ = (R[f'].map (L[g'].map (NodalComplex[C].map u)) ≫ R[f'].map d) ≫ tr f' :=
          (Category.assoc _ _ _).symm
      _ = R[f'].map (L[g'].map (NodalComplex[C].map u) ≫ d) ≫ tr f' := by
          rw [← Functor.map_comp]
  haveI hd : IsIso d := by
    rw [hd]
    haveI hα : IsIso (α[g'].app (OneTerm[C].obj DualizingLine[f])) := nodalLineCounitIso f g'
    exact inferInstance
  -- the universal property at `f'` identifies the two maps into `L[g']ω`
  have hinj : d = L[g'].map (NodalComplex[C].map u) ≫ d := by
    let K := L[g'].obj (NodalComplex[C].obj (DualizingLine[f]))
    let K' := NodalComplex[C'].obj DualizingLine[f']
    let eK : K ≅ K' := asIso d
    have hK : ∀ i : ℤ, ((DerivedCategory.homologyFunctor C'.Modules i).obj K).IsQuasicoherent := by
      intro i
      exact Stacks.SheafOfModules.isQuasicoherent_of_iso
        ((DerivedCategory.homologyFunctor C'.Modules i).mapIso eK.symm) (hω' i)
    exact (hbij f' K hK).1 hcancel
  have hLg' : L[g'].map (NodalComplex[C].map u) = 𝟙 _ := by
    have hinj' : d = L[g'].map (NodalComplex[C].map u) ≫ d := hinj
    calc L[g'].map (NodalComplex[C].map u)
        = L[g'].map (NodalComplex[C].map u) ≫ (d ≫ inv d) := by rw [IsIso.hom_inv_id, Category.comp_id]
      _ = (L[g'].map (NodalComplex[C].map u) ≫ d) ≫ inv d := (Category.assoc _ _ _).symm
      _ = d ≫ inv d := by rw [← hinj']
      _ = 𝟙 _ := IsIso.hom_inv_id d
  -- transport the vanishing of the derived pullback of `u` to the ordinary pullback
  have hQmap : DerivedCategory.Q.map ((Functor.mapHomologicalComplex (pullback g')
        (ComplexShape.up ℤ)).map
          ((CochainComplex.singleFunctor C.Modules (-1)).map u)) = 𝟙 _ := by
    have hnatα := (α[g']).naturality ((CochainComplex.singleFunctor C.Modules (-1)).map u)
    have hnatα' : L[g'].map (DerivedCategory.Q.map
          ((CochainComplex.singleFunctor C.Modules (-1)).map u)) ≫
          α[g'].app (OneTerm[C].obj (DualizingLine[f])) =
        α[g'].app (OneTerm[C].obj (DualizingLine[f])) ≫
          DerivedCategory.Q.map ((Functor.mapHomologicalComplex (pullback g')
            (ComplexShape.up ℤ)).map ((CochainComplex.singleFunctor C.Modules (-1)).map u)) := by
      simpa only [Functor.comp_map] using hnatα
    have hQ1 : DerivedCategory.Q.map
          ((CochainComplex.singleFunctor C.Modules (-1)).map u) =
        (DerivedCategory.singleFunctor C.Modules (-1)).map u := rfl
    have hle : α[g'].app (OneTerm[C].obj (DualizingLine[f])) ≫
        DerivedCategory.Q.map ((Functor.mapHomologicalComplex (pullback g')
          (ComplexShape.up ℤ)).map ((CochainComplex.singleFunctor C.Modules (-1)).map u)) =
        α[g'].app (OneTerm[C].obj (DualizingLine[f])) := by
      rw [hQ1, hLg'] at hnatα'
      calc α[g'].app (OneTerm[C].obj (DualizingLine[f])) ≫
            DerivedCategory.Q.map ((Functor.mapHomologicalComplex (pullback g')
              (ComplexShape.up ℤ)).map ((CochainComplex.singleFunctor C.Modules (-1)).map u))
          = 𝟙 _ ≫ α[g'].app (OneTerm[C].obj (DualizingLine[f])) := hnatα'.symm
        _ = α[g'].app (OneTerm[C].obj (DualizingLine[f])) := Category.id_comp _
    haveI hα : IsIso (α[g'].app (OneTerm[C].obj (DualizingLine[f]))) := nodalLineCounitIso f g'
    have hinv : inv (α[g'].app (OneTerm[C].obj (DualizingLine[f]))) ≫
        (α[g'].app (OneTerm[C].obj (DualizingLine[f])) ≫
          DerivedCategory.Q.map ((Functor.mapHomologicalComplex (pullback g')
            (ComplexShape.up ℤ)).map ((CochainComplex.singleFunctor C.Modules (-1)).map u))) =
        DerivedCategory.Q.map ((Functor.mapHomologicalComplex (pullback g')
          (ComplexShape.up ℤ)).map ((CochainComplex.singleFunctor C.Modules (-1)).map u)) :=
      IsIso.inv_hom_id_assoc _ _
    calc DerivedCategory.Q.map ((Functor.mapHomologicalComplex (pullback g')
            (ComplexShape.up ℤ)).map ((CochainComplex.singleFunctor C.Modules (-1)).map u))
        = inv (α[g'].app (OneTerm[C].obj (DualizingLine[f]))) ≫
            (α[g'].app (OneTerm[C].obj (DualizingLine[f])) ≫
              DerivedCategory.Q.map ((Functor.mapHomologicalComplex (pullback g')
                (ComplexShape.up ℤ)).map ((CochainComplex.singleFunctor C.Modules (-1)).map u))) :=
            hinv.symm
      _ = inv (α[g'].app (OneTerm[C].obj (DualizingLine[f]))) ≫
            α[g'].app (OneTerm[C].obj (DualizingLine[f])) := by rw [hle]
      _ = 𝟙 _ := IsIso.inv_hom_id _
  let s0 := ((HomologicalComplex.singleMapHomologicalComplex (pullback g')
    (ComplexShape.up ℤ) (-1)).app (DualizingLine[f])).hom
  have hs_nat : (Functor.mapHomologicalComplex (pullback g') (ComplexShape.up ℤ)).map
        ((CochainComplex.singleFunctor C.Modules (-1)).map u) ≫ s0 =
      s0 ≫ (CochainComplex.singleFunctor C'.Modules (-1)).map ((pullback g').map u) := by
    simpa [s0] using (HomologicalComplex.singleMapHomologicalComplex (pullback g')
      (ComplexShape.up ℤ) (-1)).hom.naturality u
  have hq : DerivedCategory.Q.map ((CochainComplex.singleFunctor C'.Modules (-1)).map
        ((pullback g').map u)) = 𝟙 _ := by
    have h := congrArg DerivedCategory.Q.map hs_nat
    simp only [Functor.map_comp] at h
    rw [hQmap, Category.id_comp] at h
    haveI : IsIso (DerivedCategory.Q.map s0) := inferInstance
    have h' := congrArg (fun r => inv (DerivedCategory.Q.map s0) ≫ r) h
    rw [IsIso.inv_hom_id] at h'
    rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] at h'
    exact h'.symm
  have hfull : (pullback g').map u = (pullback g').map (𝟙 (DualizingLine[f])) := by
    have hq' : (DerivedCategory.singleFunctor C'.Modules (-1)).map ((pullback g').map u) =
        (DerivedCategory.singleFunctor C'.Modules (-1)).map
          (𝟙 ((pullback g').obj (DualizingLine[f]))) := by
      rw [CategoryTheory.Functor.map_id]
      exact hq
    have h := (DerivedCategory.singleFunctor C'.Modules (-1)).map_injective hq'
    rw [CategoryTheory.Functor.map_id]
    exact h
  exact hfull

/-- An endomorphism of an invertible sheaf that becomes the identity on each member of a
jointly surjective étale cover is the identity: descent in the fpqc topology. -/
private theorem nodalTrace_map_eq_id_of_etale_cover
    {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [CompactSpace C]
    [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    {L : C.Modules} [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C L]
    {I : Type u} {U : I → Scheme.{u}} (a : ∀ i, U i ⟶ S)
    [∀ i, CompactSpace (U i)] [∀ i, QuasiSeparatedSpace (U i)] [∀ i, Etale (a i)]
    (hcover : ∀ s : S, ∃ (i : I) (x : U i), a i x = s)
    (u : L ⟶ L)
    (key : ∀ i : I,
      (Scheme.Modules.pullback (Limits.pullback.fst f (a i))).map u =
        (Scheme.Modules.pullback (Limits.pullback.fst f (a i))).map (𝟙 L)) :
    u = 𝟙 L := by
  let g' : ∀ i : ULift.{u + 1} I, Limits.pullback f (a i.down) ⟶ C :=
    fun i => Limits.pullback.fst f (a i.down)
  have hsurj : ∀ y : C, ∃ i : ULift.{u + 1} I, y ∈ Set.range (g' i).base := by
    intro y
    obtain ⟨i, x, hx⟩ := hcover (f y)
    obtain ⟨z, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := a i) y x hx.symm
    exact ⟨ULift.up i, z, hz.1⟩
  have het : ∀ i : ULift.{u + 1} I, Etale (g' i) := fun i =>
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (a i.down)).flip (show Etale (a i.down) from inferInstance)
  have hflat : ∀ i : ULift.{u + 1} I, Flat (g' i) := fun i =>
    (Etale.iff_flat_and_formallyUnramified.mp (het i)).1
  have hqcmem : Presieve.ofArrows (fun i : ULift.{u + 1} I => Limits.pullback f (a i.down)) g' ∈
      Scheme.qcPrecoverage C := by
    rw [Scheme.qcPrecoverage, PreZeroHypercoverFamily.mem_precoverage_iff]
    refine ⟨⟨ULift.{u + 1} I, fun i => Limits.pullback f (a i.down), g'⟩, ?_, rfl⟩
    refine ⟨fun {U} hU => ?_⟩
    refine IsCompactOpenCovered.of_isOpenMap (fun i => (g' i).continuous)
      (fun i => Stacks.AlgebraicGeometry.isOpenMap_of_etale (g' i) (het i)) ?_ U.is_open' hU.isCompact
    intro x _
    exact hsurj x
  have hcov : Presieve.ofArrows (fun i : ULift.{u + 1} I => Limits.pullback f (a i.down)) g' ∈
      Scheme.fpqcPrecoverage C := by
    refine ⟨hqcmem, ?_⟩
    exact (Scheme.ofArrows_mem_precoverage_iff (P := @Flat)).mpr
      ⟨hsurj, hflat⟩
  exact Stacks.Descent.hom_ext_of_pullback_map_eq_fpqc g' hcov (fun i => key i.down)

/-- The map of the shifted complex associated to an automorphism that is the identity is
itself the identity. -/
private theorem nodalTrace_hmap_of_unit
    {S C : Scheme.{u}} (f : C ⟶ S) [PrestableFamily f]
    {t : NodalComplex[C].obj (DualizingLine[f]) ⟶ NodalComplex[C].obj (DualizingLine[f])}
    {u : DualizingLine[f] ⟶ DualizingLine[f]}
    (hu : (DerivedCategory.singleFunctor C.Modules (-1)).map u = t)
    (hLeq : u = 𝟙 (DualizingLine[f])) :
    R[f].map t = 𝟙 (R[f].obj (NodalComplex[C].obj (DualizingLine[f]))) := by
  have h1 : (DerivedCategory.singleFunctor C.Modules (-1)).map (𝟙 (DualizingLine[f])) =
      𝟙 (NodalComplex[C].obj (DualizingLine[f])) :=
    CategoryTheory.Functor.map_id _ _
  have h2 : R[f].map (𝟙 (NodalComplex[C].obj (DualizingLine[f]))) =
      𝟙 (R[f].obj (NodalComplex[C].obj (DualizingLine[f]))) :=
    CategoryTheory.Functor.map_id _ _
  have step1 : R[f].map t =
      R[f].map ((DerivedCategory.singleFunctor C.Modules (-1)).map u) :=
    congrArg (fun z => R[f].map z) hu.symm
  have step2 : R[f].map ((DerivedCategory.singleFunctor C.Modules (-1)).map u) =
      R[f].map ((DerivedCategory.singleFunctor C.Modules (-1)).map (𝟙 (DualizingLine[f]))) :=
    congrArg (fun z => R[f].map ((DerivedCategory.singleFunctor C.Modules (-1)).map z)) hLeq
  have step3 : R[f].map ((DerivedCategory.singleFunctor C.Modules (-1)).map (𝟙 (DualizingLine[f]))) =
      R[f].map (𝟙 (NodalComplex[C].obj (DualizingLine[f]))) :=
    congrArg (fun z => R[f].map z) h1
  exact ((step1.trans step2).trans step3).trans h2

/-- One member of the cover in the forward direction of trace uniqueness: the pullback of
the automorphism of the nodal line is the identity on that member. -/
private theorem nodalTrace_cover_member_map_eq
    (b : ∀ {S C S' C' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S} {g' : C' ⟶ C}
        {f' : C' ⟶ S'} (hf : PrestableFamily f) (sq : IsPullback g' f' f g),
        letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
        (pullback g').obj (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf) ≅
          DualizingLine[f'])
    (tr : ∀ {S C : Scheme.{u}} (f : C ⟶ S) [PrestableFamily f],
      R[f].obj (NodalComplex[C].obj DualizingLine[f]) ⟶ derivedStructureSheaf S)
    (hbij : ∀ {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [CompactSpace C]
      [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f]
      (K : DerivedCategory C.Modules),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) →
      Function.Bijective (fun t : K ⟶ NodalComplex[C].obj DualizingLine[f] =>
        R[f].map t ≫ tr f))
    (hsq : ∀ {S C S' C' : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [CompactSpace C]
      [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f]
      (g : S' ⟶ S) (g' : C' ⟶ C) (f' : C' ⟶ S') (sq : IsPullback g' f' f g)
      [CompactSpace S'] [QuasiSeparatedSpace S'],
      letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
      let L := DualizingLine[f]
      let ω := NodalComplex[C].obj L
      let c := (Comparison[f, f', g, g', sq]).app ω
      let d := Shift[C, C', g', L, (b (inferInstance : PrestableFamily f) sq).hom]
      c ≫ R[f'].map d ≫ tr f' =
        L[g].map (tr f) ≫ (derivedPullbackStructureSheafIso g).hom)
    {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [CompactSpace C]
    [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f]
    {U : Scheme.{u}} (g : U ⟶ S) [CompactSpace U] [QuasiSeparatedSpace U] [Etale g]
    [PrestableFamily (Limits.pullback.snd f g)]
    (u : DualizingLine[f] ⟶ DualizingLine[f])
    (τ : R[f].obj (NodalComplex[C].obj (DualizingLine[f])) ⟶ derivedStructureSheaf S)
    (ht : R[f].map (NodalComplex[C].map u) ≫ tr f = τ)
    (hτ : (Comparison[f, Limits.pullback.snd f g, g, Limits.pullback.fst f g,
            IsPullback.of_hasPullback f g]).app (NodalComplex[C].obj (DualizingLine[f])) ≫
          R[Limits.pullback.snd f g].map
            (Shift[C, Limits.pullback f g, Limits.pullback.fst f g, DualizingLine[f],
              (b (inferInstance : PrestableFamily f)
                (IsPullback.of_hasPullback f g)).hom]) ≫
          tr (Limits.pullback.snd f g) =
        L[g].map τ ≫ (derivedPullbackStructureSheafIso g).hom) :
    (Scheme.Modules.pullback (Limits.pullback.fst f g)).map u =
      (Scheme.Modules.pullback (Limits.pullback.fst f g)).map (𝟙 (DualizingLine[f])) := by
  have hComp : CompactSpace ((Limits.pullback f g : Scheme.{u})) :=
    AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace
      (Limits.pullback.snd f g : (Limits.pullback f g : Scheme.{u}) ⟶ U)
  have hQsep : QuasiSeparatedSpace ((Limits.pullback f g : Scheme.{u})) :=
    AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated
      (Limits.pullback.snd f g : (Limits.pullback f g : Scheme.{u}) ⟶ U)
  exact nodalTrace_cover_pullback_eq_id b tr hbij hsq f g (Limits.pullback.fst f g)
    (Limits.pullback.snd f g) (IsPullback.of_hasPullback f g)
    (inferInstance : PrestableFamily (Limits.pullback.snd f g)) u τ ht hτ

/-- Forward direction of the unconditional uniqueness of the trace on an étale cover. -/
private theorem nodalTrace_etaleCover_forward
    (b : ∀ {S C S' C' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S} {g' : C' ⟶ C}
        {f' : C' ⟶ S'} (hf : PrestableFamily f) (sq : IsPullback g' f' f g),
        letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
        (pullback g').obj (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf) ≅
          DualizingLine[f'])
    (tr : ∀ {S C : Scheme.{u}} (f : C ⟶ S) [PrestableFamily f],
      R[f].obj (NodalComplex[C].obj DualizingLine[f]) ⟶ derivedStructureSheaf S)
    (hbij : ∀ {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [CompactSpace C]
      [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f]
      (K : DerivedCategory C.Modules),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) →
      Function.Bijective (fun t : K ⟶ NodalComplex[C].obj DualizingLine[f] =>
        R[f].map t ≫ tr f))
    (hsq : ∀ {S C S' C' : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [CompactSpace C]
      [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f]
      (g : S' ⟶ S) (g' : C' ⟶ C) (f' : C' ⟶ S') (sq : IsPullback g' f' f g)
      [CompactSpace S'] [QuasiSeparatedSpace S'],
      letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
      let L := DualizingLine[f]
      let ω := NodalComplex[C].obj L
      let c := (Comparison[f, f', g, g', sq]).app ω
      let d := Shift[C, C', g', L, (b (inferInstance : PrestableFamily f) sq).hom]
      c ≫ R[f'].map d ≫ tr f' =
        L[g].map (tr f) ≫ (derivedPullbackStructureSheafIso g).hom)
    {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [CompactSpace C]
    [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f]
    {I : Type u} (U : I → Scheme.{u}) (a : ∀ i, U i ⟶ S)
    [∀ i, CompactSpace (U i)] [∀ i, QuasiSeparatedSpace (U i)] [∀ i, Etale (a i)]
    (_cover : ∀ s : S, ∃ (i : I) (x : U i), a i x = s)
    (τ : R[f].obj (NodalComplex[C].obj (DualizingLine[f])) ⟶ derivedStructureSheaf S)
    (hτ : ∀ i : I,
      let g := a i
      let Y : Scheme.{u} := Limits.pullback f g
      let g' : Y ⟶ C := Limits.pullback.fst f g
      let f' : Y ⟶ U i := Limits.pullback.snd f g
      let sq : IsPullback g' f' f g := IsPullback.of_hasPullback f g
      letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
      let b_g : (Scheme.Modules.pullback g').obj (DualizingLine[f]) ≅ DualizingLine[f'] :=
        b (inferInstance : PrestableFamily f) sq
      (Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj (DualizingLine[f])) ≫
          R[f'].map (Shift[C, Y, g', DualizingLine[f], b_g.hom]) ≫
          tr f' =
        (Functor.totalLeftDerived
          (Functor.mapHomologicalComplex (Scheme.Modules.pullback g) (ComplexShape.up ℤ) ⋙
            DerivedCategory.Q) DerivedCategory.Q
          (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).map τ ≫
          (derivedPullbackStructureSheafIso g).hom) :
    τ = tr f := by
  haveI hLinv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C (DualizingLine[f]) :=
    schemeNodalDualizingLine_isInvertible (𝟙 S) f f (Category.comp_id f)
  have hω : ∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj
      (NodalComplex[C].obj (DualizingLine[f]))).IsQuasicoherent := by
    intro i
    exact Stacks.Duality.isQuasicoherent_homology_singleFunctor_obj_of_degree (DualizingLine[f])
      TauCeti.AlgebraicGeometry.SheafOfModules.isQuasicoherent_of_isInvertible (-1) i
  obtain ⟨t, ht⟩ := (hbij f (NodalComplex[C].obj (DualizingLine[f])) hω).2 τ
  obtain ⟨u, hu⟩ := (DerivedCategory.singleFunctor C.Modules (-1)).map_surjective t
  have key : ∀ i : I, (Scheme.Modules.pullback (Limits.pullback.fst f (a i))).map u =
      (Scheme.Modules.pullback (Limits.pullback.fst f (a i))).map (𝟙 (DualizingLine[f])) := by
    intro i
    letI : PrestableFamily (Limits.pullback.snd f (a i)) :=
      PrestableFamily.of_isPullback (IsPullback.of_hasPullback f (a i))
    exact nodalTrace_cover_member_map_eq b tr hbij hsq f (a i) u τ
      ((congrArg (fun z => R[f].map z ≫ tr f) hu).trans ht) (hτ i)
  have hLeq : u = 𝟙 (DualizingLine[f]) :=
    nodalTrace_map_eq_id_of_etale_cover f a _cover u key
  have hmap : R[f].map t = 𝟙 (R[f].obj (NodalComplex[C].obj (DualizingLine[f]))) :=
    nodalTrace_hmap_of_unit f hu hLeq
  have ht1 : R[f].map t ≫ tr f = τ := ht
  exact ht1.symm.trans ((congrArg (fun z => z ≫ tr f) hmap).trans (Category.id_comp (tr f)))

/-- On a jointly surjective étale cover of the base, a trace whose pullback squares agree with a
trace family satisfying the base-change square and the universal property is that trace. -/
@[blueprint "HodgeAtoms.nodalTrace_etaleCover_unique"]
theorem nodalTrace_etaleCover_unique
    (b : ∀ {S C S' C' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S} {g' : C' ⟶ C}
        {f' : C' ⟶ S'} (hf : PrestableFamily f) (sq : IsPullback g' f' f g),
        letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
        (pullback g').obj (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf) ≅
          DualizingLine[f'])
    (tr : ∀ {S C : Scheme.{u}} (f : C ⟶ S) [PrestableFamily f],
      R[f].obj (NodalComplex[C].obj DualizingLine[f]) ⟶ derivedStructureSheaf S)
    (hbij : ∀ {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [CompactSpace C]
      [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f]
      (K : DerivedCategory C.Modules),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) →
      Function.Bijective (fun t : K ⟶ NodalComplex[C].obj DualizingLine[f] =>
        R[f].map t ≫ tr f))
    (hsq : ∀ {S C S' C' : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [CompactSpace C]
      [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f]
      (g : S' ⟶ S) (g' : C' ⟶ C) (f' : C' ⟶ S') (sq : IsPullback g' f' f g)
      [CompactSpace S'] [QuasiSeparatedSpace S'],
      letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
      let L := DualizingLine[f]
      let ω := NodalComplex[C].obj L
      let c := (Comparison[f, f', g, g', sq]).app ω
      let d := Shift[C, C', g', L, (b (inferInstance : PrestableFamily f) sq).hom]
      c ≫ R[f'].map d ≫ tr f' =
        L[g].map (tr f) ≫ (derivedPullbackStructureSheafIso g).hom)
    {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [CompactSpace C]
    [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f]
    {I : Type u} (U : I → Scheme.{u}) (a : ∀ i, U i ⟶ S)
    [∀ i, CompactSpace (U i)] [∀ i, QuasiSeparatedSpace (U i)] [∀ i, Etale (a i)]
    (_cover : ∀ s : S, ∃ (i : I) (x : U i), a i x = s) :
    ∀ τ : R[f].obj (NodalComplex[C].obj (DualizingLine[f])) ⟶ derivedStructureSheaf S,
      (∀ i : I,
        let g := a i
        let Y : Scheme.{u} := Limits.pullback f g
        let g' : Y ⟶ C := Limits.pullback.fst f g
        let f' : Y ⟶ U i := Limits.pullback.snd f g
        let sq : IsPullback g' f' f g := IsPullback.of_hasPullback f g
        letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
        let b_g : (Scheme.Modules.pullback g').obj (DualizingLine[f]) ≅ DualizingLine[f'] :=
          b (inferInstance : PrestableFamily f) sq
        (Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj (DualizingLine[f])) ≫
            R[f'].map (Shift[C, Y, g', DualizingLine[f], b_g.hom]) ≫
            tr f' =
          (Functor.totalLeftDerived
            (Functor.mapHomologicalComplex (Scheme.Modules.pullback g) (ComplexShape.up ℤ) ⋙
              DerivedCategory.Q) DerivedCategory.Q
            (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).map τ ≫
            (derivedPullbackStructureSheafIso g).hom) ↔
        τ = tr f := by
  intro τ
  constructor
  · intro hτ
    exact nodalTrace_etaleCover_forward b tr hbij hsq f U a _cover τ hτ
  · intro h i
    rw [h]
    exact hsq f (a i) (Limits.pullback.fst f (a i)) (Limits.pullback.snd f (a i))
      (IsPullback.of_hasPullback f (a i))

end HodgeAtoms
