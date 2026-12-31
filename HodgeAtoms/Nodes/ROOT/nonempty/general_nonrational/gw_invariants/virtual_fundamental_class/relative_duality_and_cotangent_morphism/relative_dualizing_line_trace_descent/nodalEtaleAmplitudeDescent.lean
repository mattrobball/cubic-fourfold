module

public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineBaseChangeOnChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianTraceBaseChange

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineCompatibility.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.normalizedLine.api

import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import StacksFrontier.AlgebraicGeometry.DerivedCoherent.ExactFunctor
import StacksFrontier.CategoryTheory.Sites.Cohomology.TorAmplitude.IntervalDescent
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentCoversTopLocality
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentOnSiteOfPresentation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.slice_transport_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_pullback_exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etaleSchemeChartPullbackSliceIsoGeneral

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m
local notation "H₀[" X "]" => DerivedCategory.homologyFunctor (Mod[X]) 0
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

-- The generic descent lemmas below range over arbitrary category-valued pseudofunctors, so
-- they use the shared `TwoCartesianSquare` provider directly rather than the stack-only
-- `IsTwoCartesian` predicate. This subtype records its chosen provider witness and only the
-- apex and projection identifications needed to read that witness as the named boundary maps.
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)


local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0

local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "As[" C "," p "]" => Functor.obj (ShiftS[C]) ωs[p]

/-- Quasi-coherence and the cohomological bounds minus one and zero descend along a jointly surjective family of representable étale scheme charts of a Deligne–Mumford stack. -/
theorem nodalEtaleAmplitudeDescent {T : StackInGroupoids.{u}} (hT : IsDeligneMumford T)
    {I : Type u} (V : I → Scheme.{u})
    (v : ∀ x : I, StackInGroupoids.Hom (schemeStack (V x)) T)
    (hv : ∀ x, IsRepresentableWith (HoldsViaSome @Etale) (v x))
    (hjoint : ∀ (S : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack S) T) (s : S),
      ∃ (x : I) (R : SpaceRep (v x) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint S s)
    (K : DerivedCategory (Mod[T]))
    (hloc : ∀ x, let M := (L(E[v x,hT,DM[V x]])).obj K
      (∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (Oet[schemeStack (V x)]))
        ((DerivedCategory.homologyFunctor (Mod[schemeStack (V x)]) i).obj M)) ∧
      M.IsGE (-1) ∧ M.IsLE 0) :
    (∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (Oet[T]))
      ((DerivedCategory.homologyFunctor (Mod[T]) i).obj K)) ∧ K.IsGE (-1) ∧ K.IsLE 0 := by
  classical
  let hVi : ∀ x : I, IsDeligneMumford (schemeStack (V x)) := fun x => DM[V x]
  let Pmap (x : I) := modulePullback.{u + 1} (Oet[T]) (Oet[schemeStack (V x)]) E[v x, hT, hVi x]
  let Lmap (x : I) :=
    ringedToposTotalLeftPullback (Oet[T]) (Oet[schemeStack (V x)]) E[v x, hT, hVi x]
  have hexact (x : I) :=
    HodgeAtoms.Stack.etaleModulePullback_exact_and_kInjective (v x) hT (hVi x) (hv x)
  have instLim (x : I) : PreservesFiniteLimits (Pmap x) := (hexact x).1
  have instColim (x : I) : PreservesFiniteColimits (Pmap x) := (hexact x).2.1
  have instAdd (x : I) : (Pmap x).Additive := by
    have : PreservesFiniteLimits (Pmap x) := instLim x
    exact Functor.additive_of_preserves_binary_products (Pmap x)
  let Zchart (x : I) : AlgebraicSpaceEtaleObject T.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj (V x), v x, hv x⟩
  have hcov : (etaleTopology T.toSchPseudofunctor).CoversTop Zchart := by
    simpa only [Zchart] using jointEtaleCharts_coversTop hT V v hv hjoint
  have hLiftExists (x : I) : Nonempty ((Pmap x).mapDerivedCategory ≅ Lmap x) := by
    have : PreservesFiniteLimits (Pmap x) := instLim x
    have : PreservesFiniteColimits (Pmap x) := instColim x
    have hStr := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures
      (Oet[T]) (Oet[schemeStack (V x)]) E[v x, hT, hVi x]
    obtain ⟨hIso, -⟩ := hStr.2.2
    exact ⟨@asIso _ _ _ _ _ hIso⟩
  let eLift (x : I) : (Pmap x).mapDerivedCategory ≅ Lmap x := Classical.choice (hLiftExists x)
  have heHom (x : I) (i : ℤ) :
      Lmap x ⋙ DerivedCategory.homologyFunctor (Mod[schemeStack (V x)]) i ≅
        DerivedCategory.homologyFunctor (Mod[T]) i ⋙ Pmap x := by
    letI : PreservesFiniteLimits (Pmap x) := instLim x
    letI : PreservesFiniteColimits (Pmap x) := instColim x
    exact Functor.isoWhiskerRight (eLift x).symm _ ≪≫
      (Functor.mapDerivedCategoryCompHomologyFunctorIso (Pmap x)) i
  have hPQC (x : I) (i : ℤ) :
      SheafOfModules.isQuasicoherent (ringCatSheaf (Oet[schemeStack (V x)]))
        ((Pmap x).obj ((DerivedCategory.homologyFunctor (Mod[T]) i).obj K)) :=
    (SheafOfModules.isQuasicoherent (ringCatSheaf (Oet[schemeStack (V x)]))).prop_of_iso
      ((heHom x i).app K) ((hloc x).1 i)
  have hQCOfChart (M : Mod[T])
      (hM : ∀ x : I, SheafOfModules.isQuasicoherent
        (ringCatSheaf (Oet[schemeStack (V x)])) ((Pmap x).obj M)) :
      SheafOfModules.isQuasicoherent (ringCatSheaf (Oet[T])) M := by
    refine (Stacks.SheafOfModules.isQuasicoherent_iff_isQuasicoherentOnSite
      (R := ringCatSheaf (Oet[T])) M).mpr ?_
    refine Stacks.SheafOfModules.isQuasicoherentOnSite_of_coversTop_isQuasicoherentOnSite
      (R := ringCatSheaf (Oet[T])) M (W := Zchart) hcov ?_
    intro x
    obtain ⟨eChart⟩ := HodgeAtoms.etaleSchemeChartPullbackSliceIsoGeneral hT (v x) (hv x)
    have hNorm : ((normalChartSliceModules hT (Zchart x)).obj (M.over (Zchart x))).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent (ringCatSheaf (Oet[schemeStack (V x)]))).prop_of_iso
        (eChart.app M) (hM x)
    have hOver : (M.over (Zchart x)).IsQuasicoherent :=
      (HodgeAtoms.Stack.normalChartSliceModules_isQuasicoherent_iff hT (Zchart x)
        (M.over (Zchart x))).mpr hNorm
    exact (Stacks.SheafOfModules.isQuasicoherent_iff_isQuasicoherentOnSite
      (M.over (Zchart x))).mp hOver
  have hZeroOfChart (M : Mod[T])
      (hM : ∀ x : I, IsZero ((Pmap x).obj M)) : IsZero M := by
    have hOver : ∀ x : I, IsZero (M.over (Zchart x)) := by
      intro x
      obtain ⟨eChart⟩ := HodgeAtoms.etaleSchemeChartPullbackSliceIsoGeneral hT (v x) (hv x)
      have hNorm : IsZero ((normalChartSliceModules hT (Zchart x)).obj (M.over (Zchart x))) :=
        (eChart.app M).isZero_iff.mp (hM x)
      let Fnorm := normalChartSliceModules hT (Zchart x)
      have : Fnorm.IsEquivalence := normalChartSliceModules_isEquivalence_general hT (Zchart x)
      have : Fnorm.Additive := preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
      exact (IsZero.iff_id_eq_zero _).mpr (Fnorm.map_injective (by
        rw [Fnorm.map_id, Fnorm.map_zero]
        exact hNorm.eq_of_src _ _))
    exact Stacks.SheafOfModules.isZero_of_coversTop hcov M hOver
  have hZeroOf (i : ℤ)
      (hbi : ∀ x : I, IsZero ((DerivedCategory.homologyFunctor (Mod[schemeStack (V x)]) i).obj
        ((Lmap x).obj K))) :
      IsZero ((DerivedCategory.homologyFunctor (Mod[T]) i).obj K) := by
    refine hZeroOfChart ((DerivedCategory.homologyFunctor (Mod[T]) i).obj K) ?_
    intro x
    exact ((heHom x i).app K).isZero_iff.mp (hbi x)
  refine ⟨fun i => hQCOfChart _ (fun x => hPQC x i), ?_, ?_⟩
  · rw [DerivedCategory.isGE_iff K (-1)]
    intro i hi
    exact hZeroOf i (fun x => (DerivedCategory.isGE_iff _ (-1)).mp (hloc x).2.1 i hi)
  · rw [DerivedCategory.isLE_iff K 0]
    intro i hi
    exact hZeroOf i (fun x => (DerivedCategory.isLE_iff _ 0).mp (hloc x).2.2 i hi)

end HodgeAtoms
