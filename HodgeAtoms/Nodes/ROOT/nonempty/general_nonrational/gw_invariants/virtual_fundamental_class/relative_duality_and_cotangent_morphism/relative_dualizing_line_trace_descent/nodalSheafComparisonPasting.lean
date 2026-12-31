module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineBaseChangeOnChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianTraceBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonTwo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonCompId
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.etale_bidual.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.sheafPullbackComparison.api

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


/-- Assume also the derived and line pasting equations and the sheaf trace comparison law for representable flat base change. For composable such refinements with representable flat composite and the pasted cell, the resulting ordinary degree-zero transitions compose after the module pullback compositor, as do the structure sheaf unit maps. -/
theorem nodalSheafComparisonPasting (tr : SchemeNodalTraceFamily.{u}) (htr : IsNormalizedSchemeTraceFamily tr)
    (descent : ∀ {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S), hasAffineNodalSchemeCharts f →
    NodalTraceDescent f hX hS tr)
    (lineBaseChange : ∀ {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T}, Square[Y.toSchPseudofunctor; k, p; f, a] →
    ∀ (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
      (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
      (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p),
      (P(E[k,hX,hY])).obj (descent f hX hS hf).data.line ≅ (descent p hY hT hp).data.line)
    (traceBaseChange : ∀ {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p),
    let D := (descent f hX hS hf).data
    let D' := (descent p hY hT hp).data
    let traceMap := nodalCartesianTraceBaseChange sq D.line D'.line
      (lineBaseChange sq hX hS hY hT hf hp).hom
    IsIso traceMap ∧ traceMap ≫ D'.trace =
      (L(E[a,hS,hT])).map D.trace ≫ etaleStructureSheafPullback a hS hT)
    (normalizedLineBaseChange : ∀ {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p)
    (V : NodalSchemeChart p)
    (outer : Square[(schemeStack V.curve).toSchPseudofunctor;
      V.toCurve.vcomp k, schemeStackMap V.family; f, V.toBase.vcomp a]),
    (descent f hX hS hf).lineBaseChangeOnChart (descent p hY hT hp) sq
      (lineBaseChange sq hX hS hY hT hf hp) V outer)
    (sheafTraceBaseChange : ∀ {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p),
    IsRepresentableWith (HoldsViaSome @Flat) a →
    let D := (descent f hX hS hf).data
    let D' := (descent p hY hT hp).data
    let traceMap := nodalCartesianTraceBaseChange sq D.line D'.line
      (lineBaseChange sq hX hS hY hT hf hp).hom
    let sheafComparison := D.sheafPullbackComparison a hT
    let aE := E[a,hS,hT]
    let F := modulePullback (Oet[S]) (Oet[T]) aE
    letI := modulePullbackMonoidal (Oet[S]) (Oet[T]) aE
    IsIso sheafComparison ∧
      sheafComparison ≫ F.map D.sheafTrace ≫ Functor.OplaxMonoidal.η F =
        (H₀[T]).map traceMap ≫ D'.sheafTrace)
    (pasting : ∀ {X S Y T Z V : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} {h : StackInGroupoids.Hom V T}
    {l : StackInGroupoids.Hom Z Y} {q : StackInGroupoids.Hom Z V}
    (sq₁ : Square[Y.toSchPseudofunctor; k, p; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; l, q; p, h])
    (sq : Square[Z.toSchPseudofunctor; l.vcomp k, q; f, h.vcomp g]),
    let pasted := Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
      (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom
    cartesianSquareCell sq = (@asIso _ _ _ _ pasted
      (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
        (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom)) →
    ∀ (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
      (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
      (hZ : IsDeligneMumford Z) (hV : IsDeligneMumford V)
      (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p)
      (hq : hasAffineNodalSchemeCharts q),
      let D := (descent f hX hS hf).data
      let D' := (descent p hY hT hp).data
      let D'' := (descent q hZ hV hq).data
      let b₁ := lineBaseChange sq₁ hX hS hY hT hf hp
      let b₂ := lineBaseChange sq₂ hY hT hZ hV hp hq
      let b := lineBaseChange sq hX hS hZ hV hf hq
      (etaleModuleCompIso k l hX hY hZ).hom.app D.line ≫
        (P(E[l,hY,hZ])).map b₁.hom ≫ b₂.hom = b.hom ∧
      (dmDerivedPullbackCompIso g h hS hT hV).hom.app (nodalLineImage f hX hS D.line) ≫
          (L(E[h,hT,hV])).map
            (nodalCartesianTraceBaseChange sq₁ D.line D'.line b₁.hom) ≫
          nodalCartesianTraceBaseChange sq₂ D'.line D''.line b₂.hom =
        nodalCartesianTraceBaseChange sq D.line D''.line b.hom) :
    ∀ {X S Y T Z V : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} {h : StackInGroupoids.Hom V T}
    {l : StackInGroupoids.Hom Z Y} {q : StackInGroupoids.Hom Z V}
    (sq₁ : Square[Y.toSchPseudofunctor; k, p; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; l, q; p, h])
    (sq : Square[Z.toSchPseudofunctor; l.vcomp k, q; f, h.vcomp g]),
    let pasted := Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
      (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom
    cartesianSquareCell sq = (@asIso _ _ _ _ pasted
      (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
        (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom)) →
    ∀ (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
      (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
      (hZ : IsDeligneMumford Z) (hV : IsDeligneMumford V)
      (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p)
      (hq : hasAffineNodalSchemeCharts q)
      (hg : IsRepresentableWith (HoldsViaSome @Flat) g)
      (hh : IsRepresentableWith (HoldsViaSome @Flat) h)
      (hhg : IsRepresentableWith (HoldsViaSome @Flat) (h.vcomp g)),
      let D := (descent f hX hS hf).data
      let D' := (descent p hY hT hp).data
      let D'' := (descent q hZ hV hq).data
      let c₁ := D.sheafPullbackComparison g hT
      let c₂ := D'.sheafPullbackComparison h hV
      let c := D.sheafPullbackComparison (h.vcomp g) hV
      letI : IsIso c₁ := (sheafTraceBaseChange sq₁ hX hS hY hT hf hp hg).1
      letI : IsIso c₂ := (sheafTraceBaseChange sq₂ hY hT hZ hV hp hq hh).1
      letI : IsIso c := (sheafTraceBaseChange sq hX hS hZ hV hf hq hhg).1
      let F₁ := modulePullback (Oet[S]) (Oet[T]) E[g,hS,hT]
      let F₂ := modulePullback (Oet[T]) (Oet[V]) E[h,hT,hV]
      let F := modulePullback (Oet[S]) (Oet[V]) E[h.vcomp g,hS,hV]
      let M := (H₀[S]).obj (nodalLineImage f hX hS D.line)
      let N := (H₀[T]).obj (nodalLineImage p hY hT D'.line)
      let Q := (H₀[V]).obj (nodalLineImage q hZ hV D''.line)
      let τ₁ : F₁.obj M ⟶ N := inv c₁ ≫ (H₀[T]).map (nodalCartesianTraceBaseChange sq₁ D.line D'.line
        (lineBaseChange sq₁ hX hS hY hT hf hp).hom)
      let τ₂ : F₂.obj N ⟶ Q := inv c₂ ≫ (H₀[V]).map (nodalCartesianTraceBaseChange sq₂ D'.line D''.line
        (lineBaseChange sq₂ hY hT hZ hV hp hq).hom)
      let τ : F.obj M ⟶ Q := inv c ≫ (H₀[V]).map (nodalCartesianTraceBaseChange sq D.line D''.line
        (lineBaseChange sq hX hS hZ hV hf hq).hom)
      letI := modulePullbackMonoidal (Oet[S]) (Oet[T]) E[g,hS,hT]
      letI := modulePullbackMonoidal (Oet[T]) (Oet[V]) E[h,hT,hV]
      letI := modulePullbackMonoidal (Oet[S]) (Oet[V]) E[h.vcomp g,hS,hV]
      let comp : F ⟶ F₁ ⋙ F₂ := (etaleModuleCompIso g h hS hT hV).hom
      comp.app M ≫ F₂.map τ₁ ≫ τ₂ = τ ∧
      comp.app (SheafOfModules.unit (ringCatSheaf (Oet[S]))) ≫
        F₂.map (Functor.OplaxMonoidal.η F₁) ≫ Functor.OplaxMonoidal.η F₂ =
          Functor.OplaxMonoidal.η F := by
  intro X S Y T Z V f g k p h l q sq₁ sq₂ sq pasted hpasted hX hS hY hT hZ hV hf hp hq hg hh hhg
    D D' D'' c₁ c₂ c F₁ F₂ F M N Q τ₁ τ₂ τ comp
  have : IsIso c₁ := (sheafTraceBaseChange sq₁ hX hS hY hT hf hp hg).1
  have : IsIso c₂ := (sheafTraceBaseChange sq₂ hY hT hZ hV hp hq hh).1
  have : IsIso c := (sheafTraceBaseChange sq hX hS hZ hV hf hq hhg).1
  let _ := modulePullbackMonoidal (Oet[S]) (Oet[T]) E[g,hS,hT]
  let _ := modulePullbackMonoidal (Oet[T]) (Oet[V]) E[h,hT,hV]
  let _ := modulePullbackMonoidal (Oet[S]) (Oet[V]) E[h.vcomp g,hS,hV]
  constructor
  · -- object part
    let K := nodalLineImage f hX hS D.line
    let K' := nodalLineImage p hY hT D'.line
    let K'' := nodalLineImage q hZ hV D''.line
    let πS : K ⟶ (DerivedCategory.singleFunctor (Mod[S]) 0).obj M :=
      ((DerivedCategory.TStructure.t (C := Mod[S])).truncGEπ 0).app K ≫ D.truncation.hom
    let πT : K' ⟶ (DerivedCategory.singleFunctor (Mod[T]) 0).obj N :=
      ((DerivedCategory.TStructure.t (C := Mod[T])).truncGEπ 0).app K' ≫ D'.truncation.hom
    let t₁ : (L(E[g,hS,hT])).obj K ⟶ K' :=
      nodalCartesianTraceBaseChange sq₁ D.line D'.line
        (lineBaseChange sq₁ hX hS hY hT hf hp).hom
    let t₂ : (L(E[h,hT,hV])).obj K' ⟶ K'' :=
      nodalCartesianTraceBaseChange sq₂ D'.line D''.line
        (lineBaseChange sq₂ hY hT hZ hV hp hq).hom
    let t : (L(E[h.vcomp g,hS,hV])).obj K ⟶ K'' :=
      nodalCartesianTraceBaseChange sq D.line D''.line
        (lineBaseChange sq hX hS hZ hV hf hq).hom
    have hpast :
        (dmDerivedPullbackCompIso g h hS hT hV).hom.app K ≫
          (L(E[h,hT,hV])).map t₁ ≫ t₂ = t :=
      (pasting sq₁ sq₂ sq hpasted hX hS hY hT hZ hV hf hp hq).2
    let _ : (modulePullback (Oet[S]) (Oet[T]) E[g,hS,hT]).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso (Oet[S]) (Oet[T]) E[g,hS,hT]).choose
    let _ : Functor.HasLeftDerivedFunctor
        ((modulePullback (Oet[S]) (Oet[T]) E[g,hS,hT]).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso (Oet[S]) (Oet[T]) E[g,hS,hT]).choose_spec.2
    let _ : (modulePullback (Oet[T]) (Oet[V]) E[h,hT,hV]).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso (Oet[T]) (Oet[V]) E[h,hT,hV]).choose
    let _ : Functor.HasLeftDerivedFunctor
        ((modulePullback (Oet[T]) (Oet[V]) E[h,hT,hV]).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso (Oet[T]) (Oet[V]) E[h,hT,hV]).choose_spec.2
    let _ : (modulePullback (Oet[S]) (Oet[V]) E[h.vcomp g,hS,hV]).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso (Oet[S]) (Oet[V]) E[h.vcomp g,hS,hV]).choose
    let _ : Functor.HasLeftDerivedFunctor
        ((modulePullback (Oet[S]) (Oet[V]) E[h.vcomp g,hS,hV]).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso (Oet[S]) (Oet[V]) E[h.vcomp g,hS,hV]).choose_spec.2
    let _ : (modulePullback (Oet[S]) (Oet[V])
        (Sheaf.RingedToposMorphism.comp E[g,hS,hT] E[h,hT,hV])).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso (Oet[S]) (Oet[V])
        (Sheaf.RingedToposMorphism.comp E[g,hS,hT] E[h,hT,hV])).choose
    let _ : Functor.HasLeftDerivedFunctor
        ((modulePullback (Oet[S]) (Oet[V])
          (Sheaf.RingedToposMorphism.comp E[g,hS,hT] E[h,hT,hV])).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso (Oet[S]) (Oet[V])
        (Sheaf.RingedToposMorphism.comp E[g,hS,hT] E[h,hT,hV])).choose_spec.2
    have hcomp :
        ringedToposSinglePullbackComparison
            (Sheaf.RingedToposMorphism.comp E[g,hS,hT] E[h,hT,hV]) 0 M ≫
          (DerivedCategory.singleFunctor (Mod[V]) 0).map
            ((CategoryTheory.Sheaf.modulePullbackCompIso E[g,hS,hT] E[h,hT,hV]).hom.app M ≫
              F₂.map τ₁) =
        (totalPullbackCompositionComparison.{u + 1} E[g,hS,hT] E[h,hT,hV]).hom.app
            ((DerivedCategory.singleFunctor (Mod[S]) 0).obj M) ≫
          (L(E[h,hT,hV])).map (ringedToposSinglePullbackComparison E[g,hS,hT] 0 M) ≫
          ringedToposSinglePullbackComparison E[h,hT,hV] 0 (F₁.obj M) ≫
          (DerivedCategory.singleFunctor (Mod[V]) 0).map (F₂.map τ₁) :=
      HodgeAtoms.Stack.ringedToposSinglePullbackComparison_comp
        E[g,hS,hT] E[h,hT,hV] 0 M (F₂.map τ₁)
    have hdmApp :
        (dmDerivedPullbackCompIso g h hS hT hV).hom.app
            ((DerivedCategory.singleFunctor (Mod[S]) 0).obj M) =
          (totalPullbackTwoMorphismComparison.{u + 1}
            (etaleRingedToposCompositionIso g h hS hT hV)).hom.app
              ((DerivedCategory.singleFunctor (Mod[S]) 0).obj M) ≫
          (totalPullbackCompositionComparison.{u + 1} E[g,hS,hT] E[h,hT,hV]).hom.app
              ((DerivedCategory.singleFunctor (Mod[S]) 0).obj M) := by
      rw [HodgeAtoms.Stack.dmDerivedPullbackCompIso_eq, Iso.trans_hom, NatTrans.comp_app]
    have htwo := HodgeAtoms.Stack.ringedToposSinglePullbackComparison_two
      (etaleRingedToposCompositionIso g h hS hT hV) 0 M
      ((CategoryTheory.Sheaf.modulePullbackCompIso E[g,hS,hT] E[h,hT,hV]).hom.app M ≫
        F₂.map τ₁)
    have hsingle :
        ringedToposSinglePullbackComparison E[h.vcomp g,hS,hV] 0 M ≫
          (DerivedCategory.singleFunctor (Mod[V]) 0).map (comp.app M ≫ F₂.map τ₁) =
        (dmDerivedPullbackCompIso g h hS hT hV).hom.app
            ((DerivedCategory.singleFunctor (Mod[S]) 0).obj M) ≫
          (L(E[h,hT,hV])).map
            (ringedToposSinglePullbackComparison E[g,hS,hT] 0 M ≫
              (DerivedCategory.singleFunctor (Mod[T]) 0).map τ₁) ≫
          ringedToposSinglePullbackComparison E[h,hT,hV] 0 N := by
      rw [← Category.assoc
        ((CategoryTheory.Sheaf.modulePullbackTwoIso
          (etaleRingedToposCompositionIso g h hS hT hV)).hom.app M),
        ← HodgeAtoms.etaleModuleCompIso_hom_app g h hS hT hV M] at htwo
      rw [hcomp, ← Category.assoc, ← hdmApp] at htwo
      rw [← htwo, Functor.map_comp (L(E[h,hT,hV])),
        Category.assoc ((L(E[h,hT,hV])).map (ringedToposSinglePullbackComparison E[g,hS,hT] 0 M)),
        HodgeAtoms.Stack.ringedToposSinglePullbackComparison_naturality E[h,hT,hV] 0 τ₁]
    have hdmNat := (dmDerivedPullbackCompIso g h hS hT hV).hom.naturality πS
    simp only [Functor.comp_map, dmStackDerivedPullback_eq] at hdmNat
    have hLg : ((L(E[g,hS,hT])).obj K).IsLE 0 :=
      (HodgeAtoms.Stack.derivedPullbackTopHomology_isIso E[g,hS,hT] K 0 D.imageLE).choose
    have hΩ :
        (L(E[g,hS,hT])).map πS ≫
          ringedToposSinglePullbackComparison E[g,hS,hT] 0 M ≫
          (DerivedCategory.singleFunctor (Mod[T]) 0).map τ₁ =
        t₁ ≫ πT := by
      apply (HodgeAtoms.Stack.homologyToSingleAddEquiv _ 0 hLg N).injective
      rw [HodgeAtoms.Stack.homologyToSingleAddEquiv_apply,
        HodgeAtoms.Stack.homologyToSingleAddEquiv_apply]
      have hnatT := (DerivedCategory.singleFunctorCompHomologyFunctorIso
        (Mod[T]) 0).hom.naturality τ₁
      simp only [Functor.comp_map, Functor.id_map] at hnatT
      calc (H₀[T]).map ((L(E[g,hS,hT])).map πS ≫
              ringedToposSinglePullbackComparison E[g,hS,hT] 0 M ≫
              (DerivedCategory.singleFunctor (Mod[T]) 0).map τ₁) ≫
            (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[T]) 0).hom.app N
          = (H₀[T]).map (((L(E[g,hS,hT])).map πS ≫
              ringedToposSinglePullbackComparison E[g,hS,hT] 0 M) ≫
              (DerivedCategory.singleFunctor (Mod[T]) 0).map τ₁) ≫
            (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[T]) 0).hom.app N := by
            rw [Category.assoc]
        _ = (H₀[T]).map ((L(E[g,hS,hT])).map πS ≫
              ringedToposSinglePullbackComparison E[g,hS,hT] 0 M) ≫
            ((H₀[T]).map ((DerivedCategory.singleFunctor (Mod[T]) 0).map τ₁) ≫
              (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[T]) 0).hom.app N) := by
            rw [Functor.map_comp (H₀[T]), Category.assoc]
        _ = (H₀[T]).map ((L(E[g,hS,hT])).map πS ≫
              ringedToposSinglePullbackComparison E[g,hS,hT] 0 M) ≫
            (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[T]) 0).hom.app
              (F₁.obj M) ≫ τ₁ := by
            rw [hnatT]
        _ = ((H₀[T]).map ((L(E[g,hS,hT])).map πS ≫
              ringedToposSinglePullbackComparison E[g,hS,hT] 0 M) ≫
            (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[T]) 0).hom.app
              (F₁.obj M)) ≫ τ₁ := by
            rw [Category.assoc]
        _ = c₁ ≫ τ₁ := by
            rw [← NodalTraceData.sheafPullbackComparison_def D g hT]
        _ = (H₀[T]).map t₁ := by
            dsimp only [τ₁]
            rw [← Category.assoc, IsIso.hom_inv_id c₁, Category.id_comp]
        _ = (H₀[T]).map t₁ ≫
            ((H₀[T]).map πT ≫
              (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[T]) 0).hom.app N) := by
            rw [D'.normalized, Category.comp_id]
        _ = (H₀[T]).map (t₁ ≫ πT) ≫
            (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[T]) 0).hom.app N := by
            rw [Functor.map_comp (H₀[T]) t₁ πT, Category.assoc]
    have hDerived :
        (L(E[h.vcomp g,hS,hV])).map πS ≫
          ringedToposSinglePullbackComparison E[h.vcomp g,hS,hV] 0 M ≫
          (DerivedCategory.singleFunctor (Mod[V]) 0).map (comp.app M ≫ F₂.map τ₁) =
        ((dmDerivedPullbackCompIso g h hS hT hV).hom.app K ≫ (L(E[h,hT,hV])).map t₁) ≫
          ((L(E[h,hT,hV])).map πT ≫ ringedToposSinglePullbackComparison E[h,hT,hV] 0 N) := by
      calc (L(E[h.vcomp g,hS,hV])).map πS ≫
            ringedToposSinglePullbackComparison E[h.vcomp g,hS,hV] 0 M ≫
            (DerivedCategory.singleFunctor (Mod[V]) 0).map (comp.app M ≫ F₂.map τ₁)
          = ((L(E[h.vcomp g,hS,hV])).map πS ≫
              (dmDerivedPullbackCompIso g h hS hT hV).hom.app
                ((DerivedCategory.singleFunctor (Mod[S]) 0).obj M)) ≫
            (L(E[h,hT,hV])).map
              (ringedToposSinglePullbackComparison E[g,hS,hT] 0 M ≫
                (DerivedCategory.singleFunctor (Mod[T]) 0).map τ₁) ≫
            ringedToposSinglePullbackComparison E[h,hT,hV] 0 N := by
            rw [hsingle, ← Category.assoc]
        _ = ((dmDerivedPullbackCompIso g h hS hT hV).hom.app K ≫
              (L(E[h,hT,hV])).map ((L(E[g,hS,hT])).map πS)) ≫
            (L(E[h,hT,hV])).map
              (ringedToposSinglePullbackComparison E[g,hS,hT] 0 M ≫
                (DerivedCategory.singleFunctor (Mod[T]) 0).map τ₁) ≫
            ringedToposSinglePullbackComparison E[h,hT,hV] 0 N := by
            rw [hdmNat]
        _ = (dmDerivedPullbackCompIso g h hS hT hV).hom.app K ≫
            (L(E[h,hT,hV])).map
              ((L(E[g,hS,hT])).map πS ≫
                ringedToposSinglePullbackComparison E[g,hS,hT] 0 M ≫
                (DerivedCategory.singleFunctor (Mod[T]) 0).map τ₁) ≫
            ringedToposSinglePullbackComparison E[h,hT,hV] 0 N := by
            rw [Category.assoc,
              ← Category.assoc ((L(E[h,hT,hV])).map ((L(E[g,hS,hT])).map πS)),
              ← Functor.map_comp (L(E[h,hT,hV]))]
        _ = (dmDerivedPullbackCompIso g h hS hT hV).hom.app K ≫
            (L(E[h,hT,hV])).map (t₁ ≫ πT) ≫
            ringedToposSinglePullbackComparison E[h,hT,hV] 0 N := by
            rw [hΩ]
        _ = ((dmDerivedPullbackCompIso g h hS hT hV).hom.app K ≫ (L(E[h,hT,hV])).map t₁) ≫
            ((L(E[h,hT,hV])).map πT ≫ ringedToposSinglePullbackComparison E[h,hT,hV] 0 N) := by
            rw [Functor.map_comp (L(E[h,hT,hV])), Category.assoc, Category.assoc]
    have hcComp :
        c ≫ comp.app M ≫ F₂.map τ₁ =
          (H₀[V]).map ((dmDerivedPullbackCompIso g h hS hT hV).hom.app K ≫
            (L(E[h,hT,hV])).map t₁) ≫ c₂ := by
      have hnatV := (DerivedCategory.singleFunctorCompHomologyFunctorIso
        (Mod[V]) 0).hom.naturality (comp.app M ≫ F₂.map τ₁)
      simp only [Functor.comp_map, Functor.id_map] at hnatV
      calc c ≫ comp.app M ≫ F₂.map τ₁
          = (H₀[V]).map ((L(E[h.vcomp g,hS,hV])).map πS ≫
              ringedToposSinglePullbackComparison E[h.vcomp g,hS,hV] 0 M) ≫
            ((DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[V]) 0).hom.app (F.obj M) ≫
              (comp.app M ≫ F₂.map τ₁)) := by
            rw [show c = D.sheafPullbackComparison (h.vcomp g) hV from rfl,
              NodalTraceData.sheafPullbackComparison_def, Category.assoc]
        _ = (H₀[V]).map ((L(E[h.vcomp g,hS,hV])).map πS ≫
              ringedToposSinglePullbackComparison E[h.vcomp g,hS,hV] 0 M) ≫
            (H₀[V]).map ((DerivedCategory.singleFunctor (Mod[V]) 0).map
              (comp.app M ≫ F₂.map τ₁)) ≫
            (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[V]) 0).hom.app
              (F₂.obj N) := by
            rw [← hnatV]
        _ = (H₀[V]).map (((L(E[h.vcomp g,hS,hV])).map πS ≫
              ringedToposSinglePullbackComparison E[h.vcomp g,hS,hV] 0 M) ≫
              (DerivedCategory.singleFunctor (Mod[V]) 0).map (comp.app M ≫ F₂.map τ₁)) ≫
            (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[V]) 0).hom.app
              (F₂.obj N) := by
            rw [← Category.assoc, ← Functor.map_comp (H₀[V])]
        _ = (H₀[V]).map (((dmDerivedPullbackCompIso g h hS hT hV).hom.app K ≫
              (L(E[h,hT,hV])).map t₁) ≫
              ((L(E[h,hT,hV])).map πT ≫ ringedToposSinglePullbackComparison E[h,hT,hV] 0 N)) ≫
            (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[V]) 0).hom.app
              (F₂.obj N) := by
            rw [Category.assoc ((L(E[h.vcomp g,hS,hV])).map πS), hDerived]
        _ = (H₀[V]).map ((dmDerivedPullbackCompIso g h hS hT hV).hom.app K ≫
              (L(E[h,hT,hV])).map t₁) ≫
            ((H₀[V]).map ((L(E[h,hT,hV])).map πT ≫
              ringedToposSinglePullbackComparison E[h,hT,hV] 0 N) ≫
            (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[V]) 0).hom.app
              (F₂.obj N)) := by
            rw [Functor.map_comp (H₀[V]), Category.assoc]
        _ = (H₀[V]).map ((dmDerivedPullbackCompIso g h hS hT hV).hom.app K ≫
              (L(E[h,hT,hV])).map t₁) ≫ c₂ := by
            rw [← NodalTraceData.sheafPullbackComparison_def D' h hV]
    have hkey : c ≫ (comp.app M ≫ F₂.map τ₁ ≫ τ₂) = (H₀[V]).map t := by
      calc c ≫ (comp.app M ≫ F₂.map τ₁ ≫ τ₂)
          = (c ≫ comp.app M ≫ F₂.map τ₁) ≫ τ₂ := by
            simp only [Category.assoc]
        _ = (H₀[V]).map ((dmDerivedPullbackCompIso g h hS hT hV).hom.app K ≫
              (L(E[h,hT,hV])).map t₁) ≫ (c₂ ≫ τ₂) := by
            rw [hcComp, Category.assoc]
        _ = (H₀[V]).map ((dmDerivedPullbackCompIso g h hS hT hV).hom.app K ≫
              (L(E[h,hT,hV])).map t₁) ≫ (H₀[V]).map t₂ := by
            dsimp only [τ₂]
            rw [← Category.assoc c₂ (inv c₂), IsIso.hom_inv_id c₂, Category.id_comp]
        _ = (H₀[V]).map (((dmDerivedPullbackCompIso g h hS hT hV).hom.app K ≫
              (L(E[h,hT,hV])).map t₁) ≫ t₂) := by
            rw [← Functor.map_comp (H₀[V])]
        _ = (H₀[V]).map t := by
            rw [Category.assoc, hpast]
    calc comp.app M ≫ F₂.map τ₁ ≫ τ₂
        = (inv c ≫ c) ≫ (comp.app M ≫ F₂.map τ₁ ≫ τ₂) := by
          rw [IsIso.inv_hom_id c, Category.id_comp]
      _ = inv c ≫ (c ≫ (comp.app M ≫ F₂.map τ₁ ≫ τ₂)) := by
          rw [Category.assoc]
      _ = τ := by
          rw [hkey]
  · -- unit part
    have _ : NatTrans.IsMonoidal (etaleModuleCompIso g h hS hT hV).inv :=
      etaleModuleCompIso_inv_isMonoidal (F := g) (k := h) (hY := hS) (hX := hT) (hZ := hV)
    change (etaleModuleCompIso g h hS hT hV).hom.app (𝟙_ (Mod[S])) ≫
        F₂.map (Functor.OplaxMonoidal.η F₁) ≫ Functor.OplaxMonoidal.η F₂ =
          Functor.OplaxMonoidal.η F
    simp only [← Functor.Monoidal.εIso_inv]
    have hu := NatTrans.IsMonoidal.unit (F₁ := F₁ ⋙ F₂) (F₂ := F)
      (τ := (etaleModuleCompIso g h hS hT hV).inv)
    rw [Functor.LaxMonoidal.comp_ε] at hu
    simp only [Category.assoc, ← Functor.Monoidal.εIso_hom] at hu
    have h1 : F₂.map (Functor.Monoidal.εIso F₁).hom ≫
          (etaleModuleCompIso g h hS hT hV).inv.app (𝟙_ (Mod[S])) =
        (Functor.Monoidal.εIso F₂).inv ≫ (Functor.Monoidal.εIso F).hom := by
      rw [← hu, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have h2 : (etaleModuleCompIso g h hS hT hV).inv.app (𝟙_ (Mod[S])) =
        F₂.map (Functor.Monoidal.εIso F₁).inv ≫ (Functor.Monoidal.εIso F₂).inv ≫
          (Functor.Monoidal.εIso F).hom := by
      rw [← h1, ← Category.assoc, ← Functor.map_comp F₂,
        Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    have ha := CategoryTheory.Iso.hom_inv_id_app (etaleModuleCompIso g h hS hT hV) (𝟙_ (Mod[S]))
    rw [h2] at ha
    calc (etaleModuleCompIso g h hS hT hV).hom.app (𝟙_ (Mod[S])) ≫
          F₂.map (Functor.Monoidal.εIso F₁).inv ≫ (Functor.Monoidal.εIso F₂).inv
        = ((etaleModuleCompIso g h hS hT hV).hom.app (𝟙_ (Mod[S])) ≫
          F₂.map (Functor.Monoidal.εIso F₁).inv ≫ (Functor.Monoidal.εIso F₂).inv) ≫
            ((Functor.Monoidal.εIso F).hom ≫ (Functor.Monoidal.εIso F).inv) := by
          rw [Iso.hom_inv_id, Category.comp_id]
      _ = ((etaleModuleCompIso g h hS hT hV).hom.app (𝟙_ (Mod[S])) ≫
          F₂.map (Functor.Monoidal.εIso F₁).inv ≫ (Functor.Monoidal.εIso F₂).inv ≫
            (Functor.Monoidal.εIso F).hom) ≫ (Functor.Monoidal.εIso F).inv := by
          simp only [Category.assoc]
      _ = (Functor.Monoidal.εIso F).inv := by
          rw [ha, Category.id_comp]

end HodgeAtoms
