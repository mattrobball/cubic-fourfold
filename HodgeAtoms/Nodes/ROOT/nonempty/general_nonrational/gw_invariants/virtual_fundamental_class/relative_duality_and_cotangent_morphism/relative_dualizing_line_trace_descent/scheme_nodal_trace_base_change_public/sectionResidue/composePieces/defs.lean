module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedAdjunction_public.derivedAdjunction

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback derivedPushforwardCompIso derivedAdjunction pushforward)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n

/-- For a ring map `φ : A → B` and a `B`-module `M`, the map from the sheaf of the `A`-module `M` in
degree `n` to the derived direct image of the sheaf of `M` in degree `n`. -/
noncomputable def affineDirectImageUnit {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (n : ℤ)
    (M : ModuleCat.{u} B) :
    (D[Spec (CommRingCat.of A), n]).obj
        ((tilde.functor (CommRingCat.of A)).obj ((ModuleCat.restrictScalars φ).obj M)) ⟶
      R[Spec.map (CommRingCat.ofHom φ)].obj ((D[Spec (CommRingCat.of B), n]).obj
        ((tilde.functor (CommRingCat.of B)).obj M)) :=
  (D[Spec (CommRingCat.of A), n]).map
      (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom φ) M).hom ≫
    DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex
      (pushforward (Spec.map (CommRingCat.ofHom φ))) (ComplexShape.up ℤ) n).app (tilde M)).inv) ≫
    (Scheme.Modules.rightDerivedPushforwardUnit (Spec.map (CommRingCat.ofHom φ))).app
      ((CochainComplex.singleFunctor (Scheme.Modules _) n).obj (tilde M))

/-- The map of sheaves in the derived category of `Spec A` given by a map of modules in the derived
category of `A`, both modules placed in one degree. -/
noncomputable def tildeDerivedMap {A : Type u} [CommRing A] {M N : ModuleCat.{u} A} {a b : ℤ}
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) a).obj M ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) b).obj N) :
    (D[Spec (CommRingCat.of A), a]).obj ((tilde.functor (CommRingCat.of A)).obj M) ⟶
      (D[Spec (CommRingCat.of A), b]).obj ((tilde.functor (CommRingCat.of A)).obj N) := by
  let F := tilde.functor (CommRingCat.of A)
  letI : F.Additive := ⟨fun {X Y} f g => tilde.map_add f g⟩
  letI : Limits.PreservesFiniteLimits F := preservesFiniteLimits_tildeFunctor
  letI : F.IsLeftAdjoint := (tilde.adjunction (R := CommRingCat.of A)).isLeftAdjoint
  letI : Limits.PreservesFiniteColimits F := inferInstance
  exact (F.mapDerivedCategorySingleFunctor a).inv.app M ≫
    F.mapDerivedCategory.map σ ≫ (F.mapDerivedCategorySingleFunctor b).hom.app N

/-- The shift by one of a map between modules placed in one degree. -/
noncomputable def shiftedSingleMap {A : Type u} [CommRing A] {M N : ModuleCat.{u} A} {a a' b b' : ℤ}
    (ha : 1 + a' = a) (hb : 1 + b' = b)
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) a).obj M ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) b).obj N) :
    (DerivedCategory.singleFunctor (ModuleCat.{u} A) a').obj M ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) b').obj N :=
  ((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso 1 a' a ha).inv.app M ≫
    (shiftFunctor _ (1 : ℤ)).map σ ≫
      ((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso 1 b' b hb).hom.app N

/-- For a map `w : Spec B' → Spec B` and `j : Spec B → X` with composite `j'`, the comparison of the
derived direct images along `j` and `j'` of the structure sheaves in degree `-1`. -/
noncomputable def directImageReindex {X : Scheme.{u}} {B B' : Type u} [CommRing B] [CommRing B']
    (w : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B)) (j : Spec (CommRingCat.of B) ⟶ X)
    (j' : Spec (CommRingCat.of B') ⟶ X) (hw : w ≫ j = j') :
    R[j].obj ((D[Spec (CommRingCat.of B), -1]).obj ((tilde.functor (CommRingCat.of B)).obj (ModuleCat.of B (ULift.{u} B)))) ⟶
      R[j'].obj ((D[Spec (CommRingCat.of B'), -1]).obj ((tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B')))) :=
  R[j].map ((derivedAdjunction w).homEquiv _ _ (isSchemeAffinePullSingle w (-1) (affineUnitFrame w))) ≫
    (derivedPushforwardCompIso j' w j hw).inv.app _

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

/-- For a commutative square and a frame `e` of the pullback of `L`, the base change map of the derived
direct image of `L` in degree `n` followed by the direct image of the frame. -/
noncomputable def directImageBaseChange {C P Y X : Scheme.{u}} (i : C ⟶ P) (i' : Y ⟶ X) (a : X ⟶ P)
    (k : Y ⟶ C) (h : CommSq k i' i a) (n : ℤ) {L : C.Modules} {N : Y.Modules}
    (e : (pullback k).obj L ≅ N) :
    L[a].obj (R[i].obj ((D[C, n]).obj L)) ⟶ R[i'].obj ((D[Y, n]).obj N) :=
  (Scheme.Modules.derivedPushforwardBaseChange i i' a k h).app ((D[C, n]).obj L) ≫
    R[i'].map (isSchemeAffinePullSingle k n e)

/-- The formula of `directImageBaseChange`. -/
theorem directImageBaseChange_eq {C P Y X : Scheme.{u}} (i : C ⟶ P) (i' : Y ⟶ X) (a : X ⟶ P)
    (k : Y ⟶ C) (h : CommSq k i' i a) (n : ℤ) {L : C.Modules} {N : Y.Modules}
    (e : (pullback k).obj L ≅ N) :
    directImageBaseChange i i' a k h n e =
      (Scheme.Modules.derivedPushforwardBaseChange i i' a k h).app ((D[C, n]).obj L) ≫
        R[i'].map (isSchemeAffinePullSingle k n e) :=
  (rfl)

end HodgeAtoms
