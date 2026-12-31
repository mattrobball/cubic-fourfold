module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
import HodgeAtoms.Nodes.«def».SchemeModuleRightDerivedPushforward.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward
public import Mathlib.LinearAlgebra.Matrix.Dual

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedPushforwardBaseChange pullback pushforward)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "α[" f "]" =>
  @Functor.totalLeftDerivedCounit _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
set_option quotPrecheck false in
local notation "β[" f "]" => Scheme.Modules.rightDerivedPushforwardUnit f

local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
local notation "K[" X ", " n "]" => CochainComplex.singleFunctor (Scheme.Modules X) n

/-- The restriction of a scheme trace to a specified affine quotient presentation,
in the supplied trivializations of its conormal orientation and its target. The Koszul
top evaluation is at the sign `(-1) ^ (c * (c - 1) / 2)`: with the kernel-first conormal
orientation and the ordered top Čech class, this is the normalization under which the
composite projective trace does not depend on the codimension of the embedding. -/
@[blueprint "is_scheme_affine_koszul_trace"]
noncomputable def IsSchemeAffineKoszulTrace
    {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules) (T : P.Modules) {c : ℕ}
    (τ : R[i].obj ((D[C, -1]).obj L) ⟶ (D[P, -1 - c]).obj T)
    {A : Type u} [CommRing A] (r : Fin c → A)
    (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a] :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := A ⧸ I
    let X := Spec (CommRingCat.of A)
    let Y := Spec (CommRingCat.of B)
    let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
    let i' := Spec.map q
    ∀ (k : Y ⟶ C) (_ : IsPullback k i' i a)
      (ℓ : (pullback k).obj L ≅ tilde (ModuleCat.of B (ULift.{u} B)))
      (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A)), Prop := by
  intro I B X Y q i' k sq ℓ t
  let pullSingle {V W : Scheme.{u}} (j : V ⟶ W) (n : ℤ)
      {M : W.Modules} {N : V.Modules} (e : (pullback j).obj M ≅ N) :=
    α[j].app ((K[W, n]).obj M) ≫
      DerivedCategory.Q.map
        (((HomologicalComplex.singleMapHomologicalComplex (pullback j)
          (ComplexShape.up ℤ) n).app M).hom ≫ (K[V, n]).map e.hom)
  let L' := ModuleCat.of B (ULift.{u} B)
  let B' := ModuleCat.of A (ULift.{u} B)
  let A' := ModuleCat.of A A
  let F := tilde.functor (CommRingCat.of A)
  letI : F.Additive := ⟨fun {X Y} f g => tilde.map_add f g⟩
  letI : Limits.PreservesFiniteLimits F := preservesFiniteLimits_tildeFunctor
  letI : F.IsLeftAdjoint := (tilde.adjunction (R := CommRingCat.of A)).isLeftAdjoint
  letI : Limits.PreservesFiniteColimits F := inferInstance
  let e := tildeRestrictScalarsIsoPushforward q L'
  let η : (D[X, -1]).obj (F.obj B') ⟶
      R[i'].obj ((D[Y, -1]).obj (tilde L')) :=
    (D[X, -1]).map e.hom ≫
      DerivedCategory.Q.map
        (((HomologicalComplex.singleMapHomologicalComplex (pushforward i')
          (ComplexShape.up ℤ) (-1)).app (tilde L')).inv) ≫
      β[i'].app ((K[Y, -1]).obj (tilde L'))
  let m := (derivedPushforwardBaseChange i i' a k ⟨sq.w⟩).app ((D[C, -1]).obj L) ≫
    R[i'].map (pullSingle k (-1) ℓ)
  exact ∃ (hm : IsIso m) (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj B' ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj A'),
    IsKoszulTopEvaluation A r A' ((-1 : A) ^ (c * (c - 1) / 2)) σ ∧
      η ≫ (@asIso _ _ _ _ m hm).inv ≫ L[a].map τ ≫
        pullSingle a (-1 - c) t =
      (F.mapDerivedCategorySingleFunctor (-1)).inv.app B' ≫
        F.mapDerivedCategory.map σ ≫ (F.mapDerivedCategorySingleFunctor (-1 - c)).hom.app A'

end HodgeAtoms
