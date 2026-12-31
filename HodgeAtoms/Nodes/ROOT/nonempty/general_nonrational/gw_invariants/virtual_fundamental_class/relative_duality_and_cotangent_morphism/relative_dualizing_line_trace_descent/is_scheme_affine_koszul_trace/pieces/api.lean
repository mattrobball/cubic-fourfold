module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces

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

section

variable {C D : Type*} [Category C] [Category D]

/-- The composite of a component of a natural transformation with a further map depends only on the
transformation, the object and the map: replacing each by an equal one gives an equal composite. -/
theorem appComp_heq {F G F' G' : C ⥤ D} {η : F ⟶ G} {η' : F' ⟶ G'}
    {X X' : C} {Z Z' : D} {g : G.obj X ⟶ Z} {g' : G'.obj X' ⟶ Z'}
    (hF : F = F') (hG : G = G') (hX : X = X') (hZ : Z = Z')
    (h1 : HEq η η') (h2 : HEq g g') : HEq (η.app X ≫ g) (η'.app X' ≫ g') := by
  subst hF hG hX hZ; cases h1; cases h2; rfl

/-- An equation between a composite with the inverse of an isomorphism and a member of a family of
maps may be rewritten by replacing each map in it by an equal one. -/
theorem traceEquation_congr {S M N U V S' M' N' U' V' : D} {J : Type*} {Q : J → Prop}
    {n : S ⟶ N} {m : M ⟶ N} {x : M ⟶ U} {y : U ⟶ V} {w : J → (S ⟶ V)}
    {n' : S' ⟶ N'} {m' : M' ⟶ N'} {x' : M' ⟶ U'} {y' : U' ⟶ V'} {w' : J → (S' ⟶ V')}
    (hS : S = S') (hM : M = M') (hN : N = N') (hU : U = U') (hV : V = V')
    (en : HEq n n') (em : HEq m m') (ex : HEq x x') (ey : HEq y y') (ew : ∀ j, HEq (w j) (w' j)) :
    (∃ (hm : IsIso m) (j : J), Q j ∧ n ≫ (@asIso _ _ _ _ m hm).inv ≫ x ≫ y = w j) ↔
      ∃ (_ : IsIso m') (j : J), Q j ∧ n' ≫ inv m' ≫ x' ≫ y' = w' j := by
  subst hS hM hN hU hV; cases en; cases em; cases ex; cases ey
  obtain rfl : w = w' := funext fun j => eq_of_heq (ew j)
  exact Iff.rfl

end

/-- The affine Koszul trace condition in terms of its named pieces: the base-change map is an
isomorphism, and the composite of the structure-sheaf comparison, the inverse of the base-change
map, the pullback of `τ` and the frame of the target is the map of sheaves attached to a normalized
Koszul map of modules. -/
theorem isSchemeAffineKoszulTrace_iff
    {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules) (T : P.Modules) {c : ℕ}
    (τ : R[i].obj ((D[C, -1]).obj L) ⟶ (D[P, -1 - c]).obj T)
    {A : Type u} [CommRing A] (r : Fin c → A)
    (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a] :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := A ⧸ I
    let Y := Spec (CommRingCat.of B)
    let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
    let i' := Spec.map q
    ∀ (k : Y ⟶ C) (sq : IsPullback k i' i a)
      (ℓ : (pullback k).obj L ≅ tilde (ModuleCat.of B (ULift.{u} B)))
      (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A)),
      IsSchemeAffineKoszulTrace i L T τ r a k sq ℓ t ↔
      ∃ (_ : IsIso (isSchemeAffineBaseChangeMap i L r a k sq ℓ))
        (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
            (ModuleCat.of A (ULift.{u} B)) ⟶
          (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj (ModuleCat.of A A)),
        IsKoszulTopEvaluation A r (ModuleCat.of A A) ((-1 : A) ^ (c * (c - 1) / 2)) σ ∧
        isSchemeAffineKoszulEta r ≫ inv (isSchemeAffineBaseChangeMap i L r a k sq ℓ) ≫
          L[a].map τ ≫ isSchemeAffinePullSingle a (-1 - c) t =
          isSchemeAffineKoszulModelMap A r σ := by
  intro I B Y q i' k sq ℓ t
  refine traceEquation_congr rfl rfl rfl rfl rfl HEq.rfl ?_ HEq.rfl HEq.rfl fun σ => HEq.rfl
  exact appComp_heq rfl rfl rfl rfl HEq.rfl HEq.rfl

/-- The base-change map of the affine Koszul trace condition is the base-change map of derived direct
images followed by the direct image of the frame. -/
theorem isSchemeAffineBaseChangeMap_eq
    {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules) {c : ℕ}
    {A : Type u} [CommRing A] (r : Fin c → A)
    (a : Spec (CommRingCat.of A) ⟶ P) :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := A ⧸ I
    let Y := Spec (CommRingCat.of B)
    let i' := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    ∀ (k : Y ⟶ C) (sq : IsPullback k i' i a)
      (ℓ : (pullback k).obj L ≅ tilde (ModuleCat.of B (ULift.{u} B))),
      isSchemeAffineBaseChangeMap i L r a k sq ℓ =
        (derivedPushforwardBaseChange i i' a k ⟨sq.w⟩).app ((D[C, -1]).obj L) ≫
          R[i'].map (isSchemeAffinePullSingle k (-1) ℓ) :=
  fun _ _ _ => eq_of_heq (appComp_heq rfl rfl rfl rfl HEq.rfl HEq.rfl)

end HodgeAtoms
