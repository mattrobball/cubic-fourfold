module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalUniversalTrace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChangeIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalTraceBijectiveBaseChange
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness
import StacksFrontier.AlgebraicGeometry.Flatness.FlatteningFunctors.FlatPullbackStalk
import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DualizingTwistChart
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
set_option quotPrecheck false
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "OneTerm[" C "]" => CochainComplex.singleFunctor (Scheme.Modules C) (-1)
local notation "DualizingLine[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
local notation "Shift[" C ", " C' ", " g' ", " L ", " β "]" =>
  α[g'].app (OneTerm[C].obj L) ≫ DerivedCategory.Q.map
    (((HomologicalComplex.singleMapHomologicalComplex (pullback g')
      (ComplexShape.up ℤ) (-1)).app L).hom ≫ OneTerm[C'].map β)
/-- `E[C, f]`: the direct image of the nodal line placed in degree `-1`. -/
local notation "E[" C ", " f "]" =>
  (R[f]).obj ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f])
local notation "can[" g "]" => Iso.hom (derivedPullbackStructureSheafIso g)

local notation "Rel[" sq ", " g ", " τ ", " τ' "]" =>
  nodalDirectImageBaseChange sq ≫ τ' = (L[g]).map τ ≫ can[g]

/-- Step 1 of the plan in board message #120341: a prestable family over a quasi-compact
quasi-separated scheme has a universal invertible trace, and the trace of the nodal line factors
through it up to an isomorphism of the line bundles. -/
private theorem nodalEtaleCharts_universalPair {S C : Scheme.{u}} (f : C ⟶ S)
    [CompactSpace S] [QuasiSeparatedSpace S] [PrestableFamily f]
    (τ : E[C, f] ⟶ derivedStructureSheaf S) :
    ∃ (M : C.Modules) (hM : TauCeti.SheafOfModules.IsInvertible (R := C.ringCatSheaf) M)
      (t0 : R[f].obj ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj M) ⟶
        derivedStructureSheaf S)
      (u : DualizingLine[f] ⟶ M),
      (∀ K : DerivedCategory C.Modules,
        (∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) →
        Function.Bijective
          (fun s : K ⟶ (DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj M =>
            R[f].map s ≫ t0)) ∧
        R[f].map ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map u) ≫ t0 = τ := by
  obtain ⟨hC, hCqs⟩ := nodalTotalSpace_compact f
  haveI : CompactSpace C := hC
  haveI : QuasiSeparatedSpace C := hCqs
  obtain ⟨M, hM, t0, ht0⟩ := exists_universalNodalTrace f
  have hLineQC : DualizingLine[f].IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.isInvertible_le_isQuasicoherent C DualizingLine[f]
      (schemeNodalDualizingLine_isInvertible (𝟙 S) f f (Category.comp_id f))
  have hA : ∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj
      ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj
        DualizingLine[f])).IsQuasicoherent :=
    fun i => Stacks.Duality.isQuasicoherent_homology_singleFunctor_obj_of_degree
      DualizingLine[f] hLineQC (-1) i
  obtain ⟨s, hs⟩ := (ht0 _ hA).2 τ
  obtain ⟨u, rfl⟩ := (inferInstance : (DerivedCategory.singleFunctor
    (Scheme.Modules C) (-1)).Full).map_surjective s
  exact ⟨M, hM, t0, u, ht0, hs⟩

/-- Step 2 of the plan in board message #120341: if the trace of an invertible module is
universal and the comparison map of the nodal line to it is an isomorphism, then the trace of
the nodal line is universal. -/
private theorem nodalEtaleCharts_bijective {S C : Scheme.{u}} (f : C ⟶ S)
    [CompactSpace S] [QuasiSeparatedSpace S] [PrestableFamily f]
    (τ : E[C, f] ⟶ derivedStructureSheaf S) {M : C.Modules}
    (t0 : R[f].obj ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj M) ⟶
      derivedStructureSheaf S)
    (ht0 : ∀ K : DerivedCategory C.Modules,
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) →
      Function.Bijective
        (fun s : K ⟶ (DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj M =>
          R[f].map s ≫ t0))
    (u : DualizingLine[f] ⟶ M)
    (htu : R[f].map ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map u) ≫ t0 = τ)
    (hu : IsIso u)
    (K : DerivedCategory C.Modules)
    (hK : ∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) :
    Function.Bijective (fun t : K ⟶
      (DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f] =>
        R[f].map t ≫ τ) := by
  have hpost : Function.Bijective (fun t : K ⟶
      (DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f] =>
        t ≫ (DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map u) := by
    have h0 := (Iso.homCongr (Iso.refl K)
      (asIso ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map u))).bijective
    have hfun : (fun t : K ⟶
          (DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f] =>
            t ≫ (DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map u) =
        ⇑(Iso.homCongr (Iso.refl K)
          (asIso ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map u))) := by
      funext t
      simp [Iso.homCongr, Category.id_comp]
    rw [hfun]
    exact h0
  have heq : (fun t : K ⟶
        (DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f] =>
        R[f].map t ≫ τ) =
      (fun s : K ⟶
        (DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj M => R[f].map s ≫ t0) ∘
        (fun t : K ⟶
          (DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f] =>
            t ≫ (DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map u) := by
    funext t
    simp only [Function.comp_apply, CategoryTheory.Functor.map_comp, Category.assoc]
    rw [htu]
  rw [heq]
  exact (ht0 K hK).comp hpost

/-- Step 3 of the plan in board message #120341: along one étale chart, the universal trace
base changes to a universal trace of the pullback of the invertible module, satisfying the
naive base-change equation with the identity comparison of the lines. -/
private theorem nodalEtaleCharts_chart {S C S' : Scheme.{u}} (f : C ⟶ S) [CompactSpace S]
    [CompactSpace C] [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f]
    (q : S' ⟶ S) {C' : Scheme.{u}} (g' : C' ⟶ C) (f' : C' ⟶ S') [PrestableFamily f']
    (sq : IsPullback g' f' f q) [CompactSpace S'] [QuasiSeparatedSpace S']
    (M : C.Modules) (hM : TauCeti.SheafOfModules.IsInvertible (R := C.ringCatSheaf) M)
    (t0 : R[f].obj ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj M) ⟶
      derivedStructureSheaf S)
    (ht0 : ∀ K : DerivedCategory C.Modules,
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) →
      Function.Bijective
        (fun s : K ⟶ (DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj M =>
          R[f].map s ≫ t0)) :
    ∃ (t0' : R[f'].obj ((DerivedCategory.singleFunctor (Scheme.Modules C') (-1)).obj
        ((Scheme.Modules.pullback g').obj M)) ⟶ derivedStructureSheaf S'),
      (derivedPushforwardBaseChange f f' q g' ⟨sq.w⟩).app
          ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj M) ≫
        R[f'].map (Shift[C, C', g', M, (Iso.refl _).hom]) ≫ t0' =
        L[q].map t0 ≫ can[q] ∧
      ∀ K : DerivedCategory C'.Modules,
        (∀ i : ℤ, ((DerivedCategory.homologyFunctor C'.Modules i).obj K).IsQuasicoherent) →
        Function.Bijective
          (fun t : K ⟶ (DerivedCategory.singleFunctor (Scheme.Modules C') (-1)).obj
            ((Scheme.Modules.pullback g').obj M) => R[f'].map t ≫ t0') := by
  obtain ⟨t0', hsq0, hτ0'⟩ :=
    nodalTrace_bijective_baseChange f q g' f' sq
      M hM ((Scheme.Modules.pullback g').obj M) (Iso.refl _) t0 ht0
  exact ⟨t0', hsq0, hτ0'⟩

/-- Step 4 of the plan in board message #120341: mapping out of a one-term complex commutes
with the shifted comparison of the nodal lines. This is the naturality of the comparison of
the shifted one-term complexes. -/
private theorem nodalEtaleCharts_shift_map {C C' : Scheme.{u}} {g' : C' ⟶ C}
    {X Y : C.Modules} (φ : X ⟶ Y) :
    L[g'].map ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map φ) ≫
        α[g'].app ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).obj Y) ≫
          DerivedCategory.Q.map
            (((HomologicalComplex.singleMapHomologicalComplex (pullback g')
              (ComplexShape.up ℤ) (-1)).app Y).hom) =
      α[g'].app ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).obj X) ≫
          DerivedCategory.Q.map
            (((HomologicalComplex.singleMapHomologicalComplex (pullback g')
              (ComplexShape.up ℤ) (-1)).app X).hom) ≫
          (DerivedCategory.singleFunctor (Scheme.Modules C') (-1)).map
            ((Scheme.Modules.pullback g').map φ) := by
  have αnat := (α[g']).naturality
    ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).map φ)
  have h1 : L[g'].map ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map φ) ≫
        α[g'].app ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).obj Y) =
      α[g'].app ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).obj X) ≫
        DerivedCategory.Q.map ((Functor.mapHomologicalComplex
          (Scheme.Modules.pullback g') (ComplexShape.up ℤ)).map
          ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).map φ)) := by
    have hψ : DerivedCategory.Q.map
        ((HomologicalComplex.single (Scheme.Modules C) (ComplexShape.up ℤ) (-1)).map φ) =
        (DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map φ :=
      DerivedCategory.Q_map_single_map _ (-1) φ
    have h2 := αnat
    rw [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.comp_map] at h2
    rw [← hψ]
    exact h2
  have key : (Functor.mapHomologicalComplex (Scheme.Modules.pullback g')
        (ComplexShape.up ℤ)).map
        ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).map φ) ≫
      (((HomologicalComplex.singleMapHomologicalComplex (pullback g')
        (ComplexShape.up ℤ) (-1)).app Y).hom) =
    (((HomologicalComplex.singleMapHomologicalComplex (pullback g')
        (ComplexShape.up ℤ) (-1)).app X).hom) ≫
      (HomologicalComplex.single (Scheme.Modules C') (ComplexShape.up ℤ) (-1)).map
        ((Scheme.Modules.pullback g').map φ) := by
    have hnat := (HomologicalComplex.singleMapHomologicalComplex (pullback g')
      (ComplexShape.up ℤ) (-1)).hom.naturality φ
    rw [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.comp_map,
      ← CategoryTheory.Iso.app_hom, ← CategoryTheory.Iso.app_hom] at hnat
    exact hnat
  calc L[g'].map ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map φ) ≫
          α[g'].app ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).obj Y) ≫
            DerivedCategory.Q.map
              (((HomologicalComplex.singleMapHomologicalComplex (pullback g')
                (ComplexShape.up ℤ) (-1)).app Y).hom)
      = (L[g'].map ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map φ) ≫
            α[g'].app ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).obj Y)) ≫
          DerivedCategory.Q.map
            (((HomologicalComplex.singleMapHomologicalComplex (pullback g')
              (ComplexShape.up ℤ) (-1)).app Y).hom) := by
        rw [Category.assoc]
    _ = (α[g'].app ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).obj X) ≫
            DerivedCategory.Q.map ((Functor.mapHomologicalComplex
              (Scheme.Modules.pullback g') (ComplexShape.up ℤ)).map
              ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).map φ))) ≫
          DerivedCategory.Q.map
            (((HomologicalComplex.singleMapHomologicalComplex (pullback g')
              (ComplexShape.up ℤ) (-1)).app Y).hom) :=
        congrArg (· ≫ DerivedCategory.Q.map
          (((HomologicalComplex.singleMapHomologicalComplex (pullback g')
            (ComplexShape.up ℤ) (-1)).app Y).hom)) h1
    _ = α[g'].app ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).obj X) ≫
          DerivedCategory.Q.map ((Functor.mapHomologicalComplex
              (Scheme.Modules.pullback g') (ComplexShape.up ℤ)).map
              ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).map φ)) ≫
          DerivedCategory.Q.map
            (((HomologicalComplex.singleMapHomologicalComplex (pullback g')
              (ComplexShape.up ℤ) (-1)).app Y).hom) := by
        rw [Category.assoc]
    _ = α[g'].app ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).obj X) ≫
          DerivedCategory.Q.map (((Functor.mapHomologicalComplex
              (Scheme.Modules.pullback g') (ComplexShape.up ℤ)).map
              ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).map φ)) ≫
            (((HomologicalComplex.singleMapHomologicalComplex (pullback g')
              (ComplexShape.up ℤ) (-1)).app Y).hom)) := by
        rw [← DerivedCategory.Q.map_comp]
    _ = α[g'].app ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).obj X) ≫
          DerivedCategory.Q.map ((((HomologicalComplex.singleMapHomologicalComplex
              (pullback g') (ComplexShape.up ℤ) (-1)).app X).hom) ≫
            (HomologicalComplex.single (Scheme.Modules C') (ComplexShape.up ℤ) (-1)).map
              ((Scheme.Modules.pullback g').map φ)) := by
        rw [key]
    _ = α[g'].app ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).obj X) ≫
          (DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex
              (pullback g') (ComplexShape.up ℤ) (-1)).app X).hom) ≫
          DerivedCategory.Q.map ((HomologicalComplex.single (Scheme.Modules C')
              (ComplexShape.up ℤ) (-1)).map ((Scheme.Modules.pullback g').map φ))) := by
        rw [DerivedCategory.Q.map_comp]
    _ = α[g'].app ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).obj X) ≫
          DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex
            (pullback g') (ComplexShape.up ℤ) (-1)).app X).hom) ≫
          (DerivedCategory.singleFunctor (Scheme.Modules C') (-1)).map
            ((Scheme.Modules.pullback g').map φ) := by
        rw [DerivedCategory.Q_map_single_map]

/-- Step 4 of the plan in board message #120341: the direct image of the shift of the
normalised comparison of the nodal lines along the comparison of the invertible module equals
the trace of the nodal line on the chart. Uses that the derived base change comparison is an
isomorphism, so it cancels. -/
private theorem nodalEtaleCharts_trace_eq {S C S' C' : Scheme.{u}} (f : C ⟶ S) (q : S' ⟶ S)
    (g' : C' ⟶ C) (f' : C' ⟶ S') (sq : IsPullback g' f' f q)
    [PrestableFamily f] [PrestableFamily f'] [CompactSpace S] [QuasiSeparatedSpace S]
    [CompactSpace S'] [QuasiSeparatedSpace S']
    (hf : PrestableFamily f)
    (M : C.Modules) (t0 : R[f].obj ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj M) ⟶
      derivedStructureSheaf S)
    (τ : E[C, f] ⟶ derivedStructureSheaf S)
    (u : DualizingLine[f] ⟶ M)
    (hs : R[f].map ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map u) ≫ t0 = τ)
    (t0' : R[f'].obj ((DerivedCategory.singleFunctor (Scheme.Modules C') (-1)).obj
        ((Scheme.Modules.pullback g').obj M)) ⟶ derivedStructureSheaf S')
    (hsq : (derivedPushforwardBaseChange f f' q g' ⟨sq.w⟩).app
          ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj M) ≫
        R[f'].map (Shift[C, C', g', M, (Iso.refl _).hom]) ≫ t0' =
        L[q].map t0 ≫ can[q])
    (τ' : E[C', f'] ⟶ derivedStructureSheaf S')
    (hRel : Rel[sq, q, τ, τ']) :
    R[f'].map ((DerivedCategory.singleFunctor (Scheme.Modules C') (-1)).map
        (((ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose hf sq).inv ≫
          (Scheme.Modules.pullback g').map u)) ≫ t0' = τ' := by
  set β₀ := (ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose hf sq with hβ₀
  -- The identity comparison of the lines vanishes on the shifted one-term complex.
  have hβid : OneTerm[C'].map β₀.hom ≫
      (HomologicalComplex.single (Scheme.Modules C') (ComplexShape.up ℤ) (-1)).map β₀.inv = 𝟙 _ := by
    have hb : OneTerm[C'].map β₀.hom =
        (HomologicalComplex.single (Scheme.Modules C') (ComplexShape.up ℤ) (-1)).map β₀.hom := rfl
    rw [hb, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  have hbridgeB : (DerivedCategory.singleFunctor (Scheme.Modules C') (-1)).map (β₀.inv ≫
        (Scheme.Modules.pullback g').map u) =
      DerivedCategory.Q.map ((HomologicalComplex.single (Scheme.Modules C')
        (ComplexShape.up ℤ) (-1)).map (β₀.inv ≫ (Scheme.Modules.pullback g').map u)) := rfl
  -- The comparison of the nodal lines followed by the normalised shift is the shift of M.
  have hB : nodalShiftedLineMap sq ≫
      (DerivedCategory.singleFunctor (Scheme.Modules C') (-1)).map (β₀.inv ≫
        (Scheme.Modules.pullback g').map u) =
    L[g'].map ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map u) ≫
      (α[g'].app ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).obj M) ≫
        DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex
          (pullback g') (ComplexShape.up ℤ) (-1)).app M).hom)) := by
    rw [nodalShiftedLineMap_eq, hbridgeB,
      CategoryTheory.Functor.map_comp (HomologicalComplex.single (Scheme.Modules C') (ComplexShape.up ℤ) (-1))
        β₀.inv ((Scheme.Modules.pullback g').map u),
      Category.assoc, ← DerivedCategory.Q.map_comp]
    have hA : OneTerm[C'].map β₀.hom ≫
        ((HomologicalComplex.single (Scheme.Modules C') (ComplexShape.up ℤ) (-1)).map β₀.inv ≫
          (HomologicalComplex.single (Scheme.Modules C') (ComplexShape.up ℤ) (-1)).map
            ((Scheme.Modules.pullback g').map u)) =
        (HomologicalComplex.single (Scheme.Modules C') (ComplexShape.up ℤ) (-1)).map
          ((Scheme.Modules.pullback g').map u) := by
      rw [← Category.assoc, hβid, Category.id_comp]
    rw [Category.assoc, hA, DerivedCategory.Q.map_comp]
    exact (nodalEtaleCharts_shift_map (g' := g') (X := DualizingLine[f]) (Y := M) (φ := u)).symm
  have hσ : Shift[C, C', g', M, (Iso.refl _).hom] =
      α[g'].app ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).obj M) ≫
        DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex
          (pullback g') (ComplexShape.up ℤ) (-1)).app M).hom) := by
    show α[g'].app (OneTerm[C].obj M) ≫
        DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex
          (pullback g') (ComplexShape.up ℤ) (-1)).app M).hom ≫ OneTerm[C'].map (Iso.refl _).hom) = _
    rw [Iso.refl_hom, CategoryTheory.Functor.map_id]
    congr 1
  have hsq' : (derivedPushforwardBaseChange f f' q g' ⟨sq.w⟩).app
        ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj M) ≫
        (R[f'].map (α[g'].app ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).obj M) ≫
          DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex
            (pullback g') (ComplexShape.up ℤ) (-1)).app M).hom))) ≫ t0' =
      L[q].map t0 ≫ can[q] := by
    rw [← hσ]
    exact hsq
  have hηnat : L[q].map (R[f].map ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map u)) ≫
        (derivedPushforwardBaseChange f f' q g' ⟨sq.w⟩).app
          ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj M) =
      (derivedPushforwardBaseChange f f' q g' ⟨sq.w⟩).app
          ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f]) ≫
        R[f'].map (L[g'].map
          ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map u)) := by
    have hnat := (derivedPushforwardBaseChange f f' q g' ⟨sq.w⟩).naturality
      ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map u)
    rw [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.comp_map] at hnat
    exact hnat
  have hEq : (derivedPushforwardBaseChange f f' q g' ⟨sq.w⟩).app
        ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f]) ≫
      R[f'].map (nodalShiftedLineMap sq) ≫ R[f'].map
        ((DerivedCategory.singleFunctor (Scheme.Modules C') (-1)).map (β₀.inv ≫
          (Scheme.Modules.pullback g').map u)) ≫ t0' = L[q].map τ ≫ can[q] := by
    calc (derivedPushforwardBaseChange f f' q g' ⟨sq.w⟩).app
            ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f]) ≫
          R[f'].map (nodalShiftedLineMap sq) ≫ R[f'].map
            ((DerivedCategory.singleFunctor (Scheme.Modules C') (-1)).map (β₀.inv ≫
              (Scheme.Modules.pullback g').map u)) ≫ t0'
        = (derivedPushforwardBaseChange f f' q g' ⟨sq.w⟩).app
            ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f]) ≫
            (R[f'].map (nodalShiftedLineMap sq) ≫ R[f'].map
            ((DerivedCategory.singleFunctor (Scheme.Modules C') (-1)).map (β₀.inv ≫
              (Scheme.Modules.pullback g').map u))) ≫ t0' := by
          simp only [Category.assoc]
      _ = (derivedPushforwardBaseChange f f' q g' ⟨sq.w⟩).app
            ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f]) ≫
            R[f'].map (nodalShiftedLineMap sq ≫ (DerivedCategory.singleFunctor (Scheme.Modules C') (-1)).map
            (β₀.inv ≫ (Scheme.Modules.pullback g').map u)) ≫ t0' := by
          rw [← CategoryTheory.Functor.map_comp]
      _ = (derivedPushforwardBaseChange f f' q g' ⟨sq.w⟩).app
            ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f]) ≫
            R[f'].map (L[g'].map
            ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map u) ≫
            (α[g'].app ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).obj M) ≫
              DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex
                (pullback g') (ComplexShape.up ℤ) (-1)).app M).hom))) ≫ t0' := by
          rw [hB]
      _ = (derivedPushforwardBaseChange f f' q g' ⟨sq.w⟩).app
            ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f]) ≫
            (R[f'].map (L[g'].map
            ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map u)) ≫
            R[f'].map (α[g'].app ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).obj M) ≫
              DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex
                (pullback g') (ComplexShape.up ℤ) (-1)).app M).hom))) ≫ t0' := by
          rw [CategoryTheory.Functor.map_comp]
      _ = ((derivedPushforwardBaseChange f f' q g' ⟨sq.w⟩).app
            ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f]) ≫
            R[f'].map (L[g'].map
            ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map u))) ≫
            (R[f'].map (α[g'].app ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).obj M) ≫
              DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex
                (pullback g') (ComplexShape.up ℤ) (-1)).app M).hom)) ≫ t0') := by
          simp only [Category.assoc]
      _ = (L[q].map (R[f].map
            ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map u)) ≫
            (derivedPushforwardBaseChange f f' q g' ⟨sq.w⟩).app
            ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj M)) ≫
            (R[f'].map (α[g'].app ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).obj M) ≫
              DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex
                (pullback g') (ComplexShape.up ℤ) (-1)).app M).hom)) ≫ t0') := by
          rw [← hηnat]
      _ = L[q].map (R[f].map
            ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map u)) ≫
            ((derivedPushforwardBaseChange f f' q g' ⟨sq.w⟩).app
            ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj M) ≫
            (R[f'].map (α[g'].app ((CochainComplex.singleFunctor (Scheme.Modules C) (-1)).obj M) ≫
              DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex
                (pullback g') (ComplexShape.up ℤ) (-1)).app M).hom)) ≫ t0')) := by
          simp only [Category.assoc]
      _ = L[q].map (R[f].map
            ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map u)) ≫
            (L[q].map t0 ≫ can[q]) := by
          rw [hsq']
      _ = (L[q].map (R[f].map
            ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map u)) ≫ L[q].map t0) ≫
            can[q] := by
          simp only [Category.assoc]
      _ = L[q].map (R[f].map
            ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).map u) ≫ t0) ≫ can[q] := by
          rw [← CategoryTheory.Functor.map_comp]
      _ = L[q].map τ ≫ can[q] := by
          rw [hs]
  -- Cancel the base-change isomorphism on the left of the base-change equation.
  have hIsoBase : IsIso (derivedDirectImageMap (CommSq.mk sq.w) (nodalShiftedLineMap sq)) := by
    rw [← nodalDirectImageBaseChange_eq sq (CommSq.mk sq.w)]
    exact nodalDirectImageBaseChange_isIso sq
  haveI := hIsoBase
  have hEq' : derivedDirectImageMap (CommSq.mk sq.w) (nodalShiftedLineMap sq) ≫
      (R[f'].map ((DerivedCategory.singleFunctor (Scheme.Modules C') (-1)).map
        (β₀.inv ≫ (Scheme.Modules.pullback g').map u)) ≫ t0') = L[q].map τ ≫ can[q] := by
    refine (derivedDirectImageMap_comp_iff (CommSq.mk sq.w) (nodalShiftedLineMap sq)
      τ _).mpr hEq
  have hRel' : derivedDirectImageMap (CommSq.mk sq.w) (nodalShiftedLineMap sq) ≫ τ' =
      L[q].map τ ≫ can[q] := by
    rw [← nodalDirectImageBaseChange_eq sq (CommSq.mk sq.w)]
    exact hRel
  have hComposite := hEq'.trans hRel'.symm
  exact (cancel_epi (derivedDirectImageMap (CommSq.mk sq.w)
    (nodalShiftedLineMap sq))).mp hComposite

/-- Step 5 of the plan in board message #120341: a map of complexes with quasi-coherent
cohomology whose pushforward takes one universal trace to another is an isomorphism. -/
private theorem nodalEtaleCharts_isIso_of_universal {S' C' : Scheme.{u}} (f' : C' ⟶ S')
    {A B : DerivedCategory C'.Modules}
    (tA : R[f'].obj A ⟶ derivedStructureSheaf S')
    (tB : R[f'].obj B ⟶ derivedStructureSheaf S')
    (hA : ∀ K : DerivedCategory C'.Modules,
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor C'.Modules i).obj K).IsQuasicoherent) →
      Function.Bijective (fun t : K ⟶ A => R[f'].map t ≫ tA))
    (hB : ∀ K : DerivedCategory C'.Modules,
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor C'.Modules i).obj K).IsQuasicoherent) →
      Function.Bijective (fun t : K ⟶ B => R[f'].map t ≫ tB))
    (hAobj : ∀ i : ℤ,
      ((DerivedCategory.homologyFunctor C'.Modules i).obj A).IsQuasicoherent)
    (hBobj : ∀ i : ℤ,
      ((DerivedCategory.homologyFunctor C'.Modules i).obj B).IsQuasicoherent)
    (v : A ⟶ B) (hv : R[f'].map v ≫ tB = tA) :
    IsIso v := by
  obtain ⟨t, ht⟩ := (hA B hBobj).2 tB
  have ht' : R[f'].map t ≫ tA = tB := ht
  have h1 : v ≫ t = 𝟙 A := (hA A hAobj).1 (by
    show R[f'].map (v ≫ t) ≫ tA = R[f'].map (𝟙 A) ≫ tA
    rw [CategoryTheory.Functor.map_comp, Category.assoc, ht', hv, CategoryTheory.Functor.map_id,
      Category.id_comp])
  have h2 : t ≫ v = 𝟙 B := (hB B hBobj).1 (by
    show R[f'].map (t ≫ v) ≫ tB = R[f'].map (𝟙 B) ≫ tB
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hv, ht', CategoryTheory.Functor.map_id,
      Category.id_comp])
  exact ⟨⟨t, h1, h2⟩⟩

/-- Step 6 of the plan in board message #120341: a map of modules on the total space that is
an isomorphism after the pullback to each member of an étale cover is an isomorphism. -/
private theorem nodalEtaleCharts_isIso_of_flat_cover {C : Scheme.{u}} {M N : C.Modules}
    (φ : M ⟶ N)
    (h : ∀ c : C, ∃ (C' : Scheme.{u}) (g' : C' ⟶ C) (c' : C'),
      AlgebraicGeometry.Etale g' ∧ g' c' = c ∧
        IsIso ((Scheme.Modules.pullback g').map φ)) :
    IsIso φ := by
  apply (Stacks.AlgebraicGeometry.SheafOfModules.isIso_iff_bijective_stalkMap φ).mpr
  intro c
  obtain ⟨C', g', c', hq, hgc, hφ⟩ := h c
  haveI := hq
  haveI : AlgebraicGeometry.Flat g' := inferInstance
  have hψ := (Stacks.AlgebraicGeometry.SheafOfModules.isIso_iff_bijective_stalkMap _).mp hφ c'
  have hgc' : g'.base c' = c := hgc
  rw [← hgc']
  exact ⟨(Stacks.AlgebraicGeometry.injective_stalkMap_modulePullback_iff g' φ c').mp hψ.1,
    (Stacks.AlgebraicGeometry.surjective_stalkMap_modulePullback_iff g' φ c').mp hψ.2⟩

/-- A trace is universal if its base changes to an étale cover of the base are universal. -/
theorem nodalTrace_bijective_of_etale_charts {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S]
    [QuasiSeparatedSpace S] [PrestableFamily f] (τ : E[C, f] ⟶ derivedStructureSheaf S)
    (h : ∀ s : S, ∃ (R : CommRingCat.{u}) (q : Spec R ⟶ S) (v : Spec R), Etale q ∧ q v = s ∧
      ∃ (C' : Scheme.{u}) (g' : C' ⟶ C) (f' : C' ⟶ Spec R) (_ : PrestableFamily f')
        (sq : IsPullback g' f' f q) (τ' : E[C', f'] ⟶ derivedStructureSheaf (Spec R)),
        Rel[sq, q, τ, τ'] ∧
        ∀ K : DerivedCategory C'.Modules,
          (∀ i : ℤ, ((DerivedCategory.homologyFunctor C'.Modules i).obj K).IsQuasicoherent) →
          Function.Bijective (fun t : K ⟶
            (DerivedCategory.singleFunctor C'.Modules (-1)).obj DualizingLine[f'] =>
              R[f'].map t ≫ τ'))
    (K : DerivedCategory C.Modules)
    (hK : ∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) :
    Function.Bijective (fun t : K ⟶
      (DerivedCategory.singleFunctor C.Modules (-1)).obj DualizingLine[f] => R[f].map t ≫ τ) := by
  obtain ⟨M, hM, t0, u, ht0, hs⟩ := nodalEtaleCharts_universalPair f τ
  obtain ⟨hC, hCqs⟩ := nodalTotalSpace_compact f
  haveI : CompactSpace C := hC
  haveI : QuasiSeparatedSpace C := hCqs
  haveI := hM
  have hu : IsIso u := by
    apply nodalEtaleCharts_isIso_of_flat_cover u
    intro c
    obtain ⟨R, q, v, hqEtale, hqe, hrest⟩ := h (f c)
    obtain ⟨C', g', f', hf', sq, τ', hRel, hV⟩ := hrest
    haveI : PrestableFamily f' := hf'
    obtain ⟨z, hz₁, hz₂⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback c v (by rw [hqe])
    set c' := sq.isoPullback.inv z with hc'def
    have hc₁ : g' c' = c := by
      rw [← AlgebraicGeometry.Scheme.Hom.comp_apply, sq.isoPullback_inv_fst, hz₁]
    refine ⟨C', g', c', ?_, hc₁, ?_⟩
    · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (IsPullback.flip sq) hqEtale
    · obtain ⟨t0', hsq0, hτ0'⟩ :=
        nodalEtaleCharts_chart f q g' f' sq M hM t0 ht0
      have hLineQC' : DualizingLine[f'].IsQuasicoherent :=
        TauCeti.AlgebraicGeometry.InvertibleSheaf.isInvertible_le_isQuasicoherent C'
          DualizingLine[f']
          (schemeNodalDualizingLine_isInvertible (𝟙 (Spec R)) f' f' (Category.comp_id f'))
      have hA : ∀ i : ℤ, ((DerivedCategory.homologyFunctor C'.Modules i).obj
          ((DerivedCategory.singleFunctor C'.Modules (-1)).obj
            DualizingLine[f'])).IsQuasicoherent :=
        fun i => Stacks.Duality.isQuasicoherent_homology_singleFunctor_obj_of_degree
          DualizingLine[f'] hLineQC' (-1) i
      have hM' : M.IsQuasicoherent :=
        TauCeti.AlgebraicGeometry.InvertibleSheaf.isInvertible_le_isQuasicoherent C M hM
      have hPM' : ((Scheme.Modules.pullback g').obj M).IsQuasicoherent :=
        Stacks.Modules.isQuasicoherent_pullback g' M hM'
      have hBobj : ∀ i : ℤ, ((DerivedCategory.homologyFunctor C'.Modules i).obj
          ((DerivedCategory.singleFunctor C'.Modules (-1)).obj
            ((Scheme.Modules.pullback g').obj M))).IsQuasicoherent :=
        fun i => Stacks.Duality.isQuasicoherent_homology_singleFunctor_obj_of_degree
          ((Scheme.Modules.pullback g').obj M) hPM' (-1) i
      have hψ : R[f'].map ((DerivedCategory.singleFunctor (Scheme.Modules C') (-1)).map
          (((ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose
            (inferInstance : PrestableFamily f) sq).inv ≫
            (Scheme.Modules.pullback g').map u)) ≫ t0' = τ' :=
        nodalEtaleCharts_trace_eq f q g' f' sq (inferInstance : PrestableFamily f) M t0 τ u hs
          t0' hsq0 τ' hRel
      haveI hv := nodalEtaleCharts_isIso_of_universal f' τ' t0' hV hτ0' hA hBobj
        ((DerivedCategory.singleFunctor (Scheme.Modules C') (-1)).map
          (((ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose
            (inferInstance : PrestableFamily f) sq).inv ≫
            (Scheme.Modules.pullback g').map u)) hψ
      have hψIso : IsIso (((ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose
          (inferInstance : PrestableFamily f) sq).inv ≫ (Scheme.Modules.pullback g').map u) :=
        isIso_of_reflects_iso _ (DerivedCategory.singleFunctor (Scheme.Modules C') (-1))
      have hcomp : (Scheme.Modules.pullback g').map u =
          ((ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose
            (inferInstance : PrestableFamily f) sq).hom ≫
            (((ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose
              (inferInstance : PrestableFamily f) sq).inv ≫ (Scheme.Modules.pullback g').map u) := by
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      haveI := hψIso
      rw [hcomp]
      infer_instance
  exact nodalEtaleCharts_bijective f τ t0 ht0 u hs hu K hK

end HodgeAtoms

