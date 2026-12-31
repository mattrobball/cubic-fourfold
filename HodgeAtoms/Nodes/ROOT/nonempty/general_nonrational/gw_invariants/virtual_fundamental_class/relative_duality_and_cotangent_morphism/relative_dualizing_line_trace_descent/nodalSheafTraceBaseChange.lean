module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.sheafPullbackComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.trace.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api
import Mathlib.Tactic.CategoryTheory.Slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback.api

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁ w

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
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/- The single pullback comparison is natural in the module: pulling a
morphism of modules back and comparing agrees with comparing first and
then applying the single functor. -/
namespace Stack

theorem ringedToposSinglePullbackComparison_naturality_aux
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (φ : Sheaf.RingedToposMorphism R S) (n : ℤ)
    {A B : SheafOfModules.{w} (ringCatSheaf R)} (τ : A ⟶ B) :
    ringedToposSinglePullbackComparison φ n A ≫
        (DerivedCategory.singleFunctor _ n).map ((modulePullback R S φ).map τ) =
      (ringedToposTotalLeftPullback R S φ).map
          ((DerivedCategory.singleFunctor _ n).map τ) ≫
        ringedToposSinglePullbackComparison φ n B := by
  letI : (modulePullback R S φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  have hn1 := (DerivedCategory.singleFunctorIsoCompQ
    (SheafOfModules.{w} (ringCatSheaf R)) n).hom.naturality τ
  have hn2 := (CategoryTheory.Sheaf.ringedToposPullbackCochainComparison R S φ).naturality
    ((CochainComplex.singleFunctor _ n).map τ)
  have hn3 := (HomologicalComplex.singleMapHomologicalComplex
    (modulePullback R S φ) (ComplexShape.up ℤ) n).hom.naturality τ
  have hn4 := (DerivedCategory.singleFunctorIsoCompQ
    (SheafOfModules.{w} (ringCatSheaf S)) n).inv.naturality
    ((modulePullback R S φ).map τ)
  simp only [Functor.comp_obj, Functor.comp_map] at hn1 hn3 hn4
  simp only [ringedToposSinglePullbackComparison, derivedSingleCochainComparison,
    Category.assoc]
  slice_rhs 1 2 => rw [← Functor.map_comp, hn1]
  slice_rhs 1 1 => rw [Functor.map_comp, ← Functor.comp_map]
  slice_rhs 2 3 => rw [hn2]
  slice_rhs 3 4 => rw [Functor.comp_map, ← Functor.map_comp, hn3]
  slice_rhs 3 4 => rw [Functor.map_comp]
  slice_rhs 4 5 => rw [hn4]

end Stack

/-- The sheaf trace base-change equation for a square, from the derived
trace equation: the sheaf pullback comparison is an isomorphism and
transports the sheaf trace to the degree-zero part of the derived trace
base-change map. -/
@[blueprint "HodgeAtoms.nodalSheafTraceBaseChange"]
theorem nodalSheafTraceBaseChange
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    {tr : SchemeNodalTraceFamily.{u}} (D : NodalTraceDescent f hX hS tr)
    (D' : NodalTraceDescent p hY hT tr)
    (b : (P(E[k,hX,hY])).obj D.data.line ≅ D'.data.line)
    (htr : nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hY) (hT := hT)
        sq D.data.line D'.data.line b.hom ≫ D'.data.trace =
      (L(E[a,hS,hT])).map D.data.trace ≫ etaleStructureSheafPullback a hS hT) :
    let F := modulePullback (Oet[S]) (Oet[T]) E[a,hS,hT]
    letI := modulePullbackMonoidal (Oet[S]) (Oet[T]) E[a,hS,hT]
    IsIso (D.data.sheafPullbackComparison a hT) ∧
      D.data.sheafPullbackComparison a hT ≫
          F.map D.data.sheafTrace ≫
          Functor.OplaxMonoidal.η F =
        (H₀[T]).map (nodalCartesianTraceBaseChange (hX := hX) (hS := hS)
          (hY := hY) (hT := hT) sq D.data.line D'.data.line b.hom) ≫
          D'.data.sheafTrace := by
  have hπ : ((DerivedCategory.TStructure.t (C := Mod[S])).truncGEπ 0).app
        (nodalLineImage f hX hS D.data.line) ≫ D.data.truncation.hom =
      (HodgeAtoms.Stack.homologyToSingleAddEquiv
        (nodalLineImage f hX hS D.data.line) 0 D.data.imageLE
        ((H₀[S]).obj (nodalLineImage f hX hS D.data.line))).symm
        (𝟙 ((H₀[S]).obj (nodalLineImage f hX hS D.data.line))) := by
    apply (HodgeAtoms.Stack.homologyToSingleAddEquiv _ 0 D.data.imageLE _).injective
    rw [HodgeAtoms.Stack.homologyToSingleAddEquiv_apply, D.data.normalized]
    exact ((HodgeAtoms.Stack.homologyToSingleAddEquiv _ 0 D.data.imageLE
      _).apply_symm_apply _).symm
  obtain ⟨hF, hIsoTop⟩ := HodgeAtoms.Stack.derivedPullbackTopHomology_isIso
    E[a,hS,hT] (nodalLineImage f hX hS D.data.line) 0 D.data.imageLE
  have hId : D.data.sheafPullbackComparison a hT =
      HodgeAtoms.Stack.derivedPullbackTopHomologyMap E[a,hS,hT]
        (nodalLineImage f hX hS D.data.line) 0 D.data.imageLE hF := by
    rw [NodalTraceData.sheafPullbackComparison_def,
      HodgeAtoms.Stack.derivedPullbackTopHomologyMap_def E[a,hS,hT]
        (nodalLineImage f hX hS D.data.line) 0 D.data.imageLE hF]
    dsimp only
    rw [HodgeAtoms.Stack.homologyToSingleAddEquiv_apply, ← hπ]
  have hPart1 : IsIso (D.data.sheafPullbackComparison a hT) := hId ▸ hIsoTop
  refine ⟨hPart1, ?_⟩
  letI := modulePullbackMonoidal (Oet[S]) (Oet[T]) E[a,hS,hT]
  have hσD' : (H₀[T]).map (nodalCartesianTraceBaseChange (hX := hX) (hS := hS)
        (hY := hY) (hT := hT) sq D.data.line D'.data.line b.hom) ≫
        (H₀[T]).map D'.data.trace ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[T]) 0).hom.app
          (SheafOfModules.unit (ringCatSheaf (Oet[T]))) =
      (H₀[T]).map (nodalCartesianTraceBaseChange (hX := hX) (hS := hS)
        (hY := hY) (hT := hT) sq D.data.line D'.data.line b.hom) ≫
        D'.data.sheafTrace := by
    have hkey : (H₀[T]).map D'.data.trace ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[T]) 0).hom.app
          (SheafOfModules.unit (ringCatSheaf (Oet[T]))) =
        D'.data.sheafTrace := by
      rw [NodalTraceData.trace_def]
      simp only [Functor.map_comp, Category.assoc]
      have hnat := (DerivedCategory.singleFunctorCompHomologyFunctorIso
        (Mod[T]) 0).hom.naturality D'.data.sheafTrace
      simp only [Functor.comp_map, Functor.id_map] at hnat
      rw [hnat, ← Category.assoc, ← Functor.map_comp, ← Category.assoc, D'.data.normalized, Category.id_comp]
    calc (H₀[T]).map (nodalCartesianTraceBaseChange (hX := hX) (hS := hS)
            (hY := hY) (hT := hT) sq D.data.line D'.data.line b.hom) ≫
            (H₀[T]).map D'.data.trace ≫
            (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[T]) 0).hom.app
              (SheafOfModules.unit (ringCatSheaf (Oet[T])))
        = (H₀[T]).map (nodalCartesianTraceBaseChange (hX := hX) (hS := hS)
            (hY := hY) (hT := hT) sq D.data.line D'.data.line b.hom) ≫
            ((H₀[T]).map D'.data.trace ≫
              (DerivedCategory.singleFunctorCompHomologyFunctorIso
                (Mod[T]) 0).hom.app
                (SheafOfModules.unit (ringCatSheaf (Oet[T])))) := by
          simp only [Category.assoc]
      _ = (H₀[T]).map (nodalCartesianTraceBaseChange (hX := hX) (hS := hS)
            (hY := hY) (hT := hT) sq D.data.line D'.data.line b.hom) ≫
            D'.data.sheafTrace := by rw [hkey]
  have hσD : (H₀[T]).map ((L(E[a,hS,hT])).map D.data.trace) ≫
        (H₀[T]).map (etaleStructureSheafPullback a hS hT) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[T]) 0).hom.app
          (SheafOfModules.unit (ringCatSheaf (Oet[T]))) =
      D.data.sheafPullbackComparison a hT ≫
        (P(E[a,hS,hT])).map D.data.sheafTrace ≫
          Functor.OplaxMonoidal.η (modulePullback (Oet[S]) (Oet[T]) E[a,hS,hT]) := by
    have hnatθ : (H₀[T]).map ((Single[T]).map
          ((P(E[a,hS,hT])).map D.data.sheafTrace ≫
            Functor.OplaxMonoidal.η
              (modulePullback (Oet[S]) (Oet[T]) E[a,hS,hT]))) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[T]) 0).hom.app
          (SheafOfModules.unit (ringCatSheaf (Oet[T]))) =
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[T]) 0).hom.app
          ((P(E[a,hS,hT])).obj
            ((H₀[S]).obj (nodalLineImage f hX hS D.data.line))) ≫
        ((P(E[a,hS,hT])).map D.data.sheafTrace ≫
          Functor.OplaxMonoidal.η
            (modulePullback (Oet[S]) (Oet[T]) E[a,hS,hT])) :=
      (DerivedCategory.singleFunctorCompHomologyFunctorIso
        (Mod[T]) 0).hom.naturality _
    have hder : (L(E[a,hS,hT])).map D.data.trace ≫
          etaleStructureSheafPullback a hS hT =
        (L(E[a,hS,hT])).map
            (((DerivedCategory.TStructure.t (C := Mod[S])).truncGEπ 0).app
              (nodalLineImage f hX hS D.data.line) ≫ D.data.truncation.hom) ≫
          ringedToposSinglePullbackComparison E[a,hS,hT] 0
            ((H₀[S]).obj (nodalLineImage f hX hS D.data.line)) ≫
            (Single[T]).map ((P(E[a,hS,hT])).map D.data.sheafTrace ≫
              Functor.OplaxMonoidal.η (modulePullback (Oet[S]) (Oet[T]) E[a,hS,hT])) := by
      rw [etaleStructureSheafPullback_def, NodalTraceData.trace_def]
      simp only [Functor.map_comp, Category.assoc]
      have hnatτ := HodgeAtoms.Stack.ringedToposSinglePullbackComparison_naturality_aux
        E[a,hS,hT] 0 D.data.sheafTrace
      slice_lhs 3 4 => rw [← hnatτ]
      simp only [Category.assoc]
    slice_lhs 1 2 => rw [← Functor.map_comp]
    rw [hder, NodalTraceData.sheafPullbackComparison_def]
    simp only [Functor.map_comp, Category.assoc]
    slice_lhs 4 5 => rw [← Functor.map_comp]
    slice_lhs 4 5 => rw [← CategoryTheory.Functor.map_comp]
    slice_lhs 4 5 => rw [hnatθ]
  have h := congrArg (fun φ => (H₀[T]).map φ ≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[T]) 0).hom.app
      (SheafOfModules.unit (ringCatSheaf (Oet[T])))) htr
  simp only [Functor.map_comp, Category.assoc] at h
  exact (hσD'.symm.trans (h.trans hσD)).symm

end HodgeAtoms
