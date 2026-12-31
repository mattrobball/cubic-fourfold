module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pushforward_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleLine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison

@[expose] public noncomputable section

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

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)






local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "As[" C "," p "]" => Functor.obj (ShiftS[C]) ωs[p]


-- The generic descent lemmas below range over arbitrary category-valued pseudofunctors, so
-- they use the shared `TwoCartesianSquare` provider directly rather than the stack-only
-- `IsTwoCartesian` predicate. This subtype records its chosen provider witness and only the
-- apex and projection identifications needed to read that witness as the named boundary maps.


/-- The total image of the shifted line used in the relative trace. -/
def nodalLineImage
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (ω : Mod[X]) :
    DerivedCategory.{u+1} (Mod[S]) :=
  (R(E[f,hS,hX])).obj ((Shift[X]).obj ω)

open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)






/-- For a scheme chart, compare the descended line, shifted line, and total image
with the actual relative scheme construction, transported to the small étale site. -/
structure NodalTraceChartComparison
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S} (ω : Mod[X])
    (U : NodalSchemeChart f) where
  /-- An isomorphism in the category of étale sheaves of modules on `C`. -/
  line : (P(E[U.toCurve,hX,DM[U.curve]])).obj ω ≅ U.etaleLine
  /-- An isomorphism in the derived category of étale sheaves of modules on `C`. -/
  shifted :
    letI := U.prestable
    (L(E[U.toCurve,hX,DM[U.curve]])).obj ((Shift[X]).obj ω) ≅
      (J[U.curve]).obj As[U.curve,U.family]
  /-- An isomorphism in the derived category of étale sheaves of modules on `T`. -/
  image :
    letI := U.prestable
    let q := U.family
    let Rq := Stacks.Duality.derivedPushforward q
    (L(E[U.toBase,hS,DM[U.base]])).obj (nodalLineImage f hX hS ω) ≅
      (J[U.base]).obj (Rq.obj As[U.curve, q])


@[blueprint "HodgeAtoms.NodalTraceChartComparison.normalizedImage", no_expose]
def NodalTraceChartComparison.normalizedImage
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S} {ω : Mod[X]}
    {U : NodalSchemeChart f}
    (c : NodalTraceChartComparison (f := f) (hX := hX) (hS := hS) ω U) : Prop := by
  letI : PrestableFamily U.family := U.prestable
  let q := U.family
  let qE := E[schemeStackMap q,DM[U.base],DM[U.curve]]
  let pushComp := (nativeEtaleDerivedPushforwardComparison q).app As[U.curve,q]
  exact IsIso pushComp ∧
    let m := nodalCartesianDerivedComparison U.cartesian hX hS (DM[U.curve]) (DM[U.base])
        ((Shift[X]).obj ω)
    IsIso m ∧ c.image.hom ≫ pushComp = m ≫ (R(qE)).map c.shifted.hom


























end HodgeAtoms
