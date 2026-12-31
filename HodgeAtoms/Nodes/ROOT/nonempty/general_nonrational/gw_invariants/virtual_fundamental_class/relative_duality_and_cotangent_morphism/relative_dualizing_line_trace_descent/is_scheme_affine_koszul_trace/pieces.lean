module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.«def».SchemeModuleRightDerivedPushforward.api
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

/-- The derived pullback of a one-term complex along `j : V ⟶ W` in degree `n`,
followed by the map `e.hom` identifying the pulled-back module with `N`. -/
noncomputable def isSchemeAffinePullSingle {V W : Scheme.{u}} (j : V ⟶ W) (n : ℤ)
    {M : W.Modules} {N : V.Modules} (e : (pullback j).obj M ≅ N) :
    L[j].obj ((D[W, n]).obj M) ⟶ (D[V, n]).obj N :=
  α[j].app ((K[W, n]).obj M) ≫
    DerivedCategory.Q.map
      (((HomologicalComplex.singleMapHomologicalComplex (pullback j)
        (ComplexShape.up ℤ) n).app M).hom ≫ (K[V, n]).map e.hom)

/-- The structure-sheaf comparison in the affine Koszul trace local condition:
the associated-sheaf image of the restriction-of-scalars comparison, followed
by the comparison from the ordinary to the derived direct image. -/
noncomputable def isSchemeAffineKoszulEta
    {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := A ⧸ I
    let X := Spec (CommRingCat.of A)
    let Y := Spec (CommRingCat.of B)
    let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
    let i' := Spec.map q
    let L' := ModuleCat.of B (ULift.{u} B)
    let B' := ModuleCat.of A (ULift.{u} B)
    let F := tilde.functor (CommRingCat.of A)
    (D[X, -1]).obj (F.obj B') ⟶
      R[i'].obj ((D[Y, -1]).obj (tilde L')) := by
  intro I B X Y q i' L' B' F
  let e := TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward q L'
  exact (D[X, -1]).map e.hom ≫
    DerivedCategory.Q.map
      (((HomologicalComplex.singleMapHomologicalComplex (pushforward i')
        (ComplexShape.up ℤ) (-1)).app (tilde L')).inv) ≫
    β[i'].app ((K[Y, -1]).obj (tilde L'))

/-- The affine base-change comparison followed by the pulled-back trivialization:
the base-change map of direct images applied to `L` in degree `-1`, followed by
the direct image along `i'` of the pulled-back one-term map. -/
noncomputable def isSchemeAffineBaseChangeMap
    {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules) {c : ℕ}
    {A : Type u} [CommRing A] (r : Fin c → A)
    (a : Spec (CommRingCat.of A) ⟶ P) :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := A ⧸ I
    let X := Spec (CommRingCat.of A)
    let Y := Spec (CommRingCat.of B)
    let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
    let i' := Spec.map q
    ∀ (k : Y ⟶ C) (sq : IsPullback k i' i a)
      (ℓ : (pullback k).obj L ≅ tilde (ModuleCat.of B (ULift.{u} B))),
      L[a].obj (R[i].obj ((D[C, -1]).obj L)) ⟶
        R[i'].obj ((D[Y, -1]).obj (tilde (ModuleCat.of B (ULift.{u} B)))) := by
  intro I B X Y q i' k sq ℓ
  exact (derivedPushforwardBaseChange i i' a k ⟨sq.w⟩).app ((D[C, -1]).obj L) ≫
    R[i'].map (isSchemeAffinePullSingle k (-1) ℓ)

/-- The right-hand side of the affine Koszul trace equation: the associated-sheaf
image of the module map `σ` between one-term complexes, transported between the
derived single-term functors along the tilde functor. -/
noncomputable def isSchemeAffineKoszulModelMap
    (A : Type u) [CommRing A] {c : ℕ} (r : Fin c → A)
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
          (ModuleCat.of A (ULift.{u} (A ⧸
            Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj
          (ModuleCat.of A A)) :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := A ⧸ I
    let X := Spec (CommRingCat.of A)
    let B' := ModuleCat.of A (ULift.{u} B)
    let A' := ModuleCat.of A A
    let F := tilde.functor (CommRingCat.of A)
    (D[X, -1]).obj (F.obj B') ⟶ (D[X, -1 - c]).obj (F.obj A') := by
  intro I B X B' A' F
  letI : F.Additive := ⟨fun {X Y} f g => tilde.map_add f g⟩
  letI : Limits.PreservesFiniteLimits F := preservesFiniteLimits_tildeFunctor
  letI : F.IsLeftAdjoint := (tilde.adjunction (R := CommRingCat.of A)).isLeftAdjoint
  letI : Limits.PreservesFiniteColimits F := inferInstance
  exact (F.mapDerivedCategorySingleFunctor (-1)).inv.app B' ≫
    F.mapDerivedCategory.map σ ≫ (F.mapDerivedCategorySingleFunctor (-1 - c)).hom.app A'

end HodgeAtoms
