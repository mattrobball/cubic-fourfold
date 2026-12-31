module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.Localization.Module
public import TauCeti.LinearAlgebra.Graded.LinearMap
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Algebra

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
/-- The direct sum of the rational equivariant Chow groups over all degrees, as a module. -/
def equivariantChowTotalModule (Z : AffineEquivariantDMStack k r) : ModuleCat.{u + 1} ℚ :=
  ModuleCat.of ℚ (⨁ i : ℤ, EquivariantChowGroup Z i)

local notation "AH" Z:max => (equivariantChowTotalModule (k := k) (r := r) Z : Type _)
/-- The map on total equivariant Chow modules whose restriction to summand `i` is
`F i` followed by inclusion of the target summand `degree i`. -/
def equivariantChowTotalMap (Z Y : AffineEquivariantDMStack k r) (degree : ℤ → ℤ)
    (F : ∀ i, EquivariantChowGroup Z i →ₗ[ℚ] EquivariantChowGroup Y (degree i)) :
    AH Z →ₗ[ℚ] AH Y :=
  DirectSum.toModule ℚ ℤ (AH Y) fun i =>
    (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Y j) (degree i)).comp (F i)

/-- Total flat pullback for a pure-dimensional flat equivariant map. -/
def equivariantChowTotalFlat (Z Y : AffineEquivariantDMStack k r)
    (h : Z.action.action ⟶ Y.action.action)
    (hf : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action h).left)
    (d : ℕ) (hd : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action h).left d) :
    AH Y →ₗ[ℚ] AH Z :=
  equivariantChowTotalMap Y Z (fun i : ℤ => i + (d : ℤ))
    (fun i => equivariantChowFlatPullback Z Y h hf d hd i)

/-- Total refined Gysin for an equivariant regular immersion and a 2-Cartesian test square.
The map `α` exhibits `W` as the equivariant 2-fiber product, and `hCartesian` records
that this map induces equivalences on the action groupoids. -/
def equivariantChowTotalGysin (Y' Y Z W : AffineEquivariantDMStack k r)
    (j : Y'.action.action ⟶ Y.action.action) (g : Z.action.action ⟶ Y.action.action)
    (d : ℕ) (hj : IsStackRegularClosedImmersionOfCodimension d
      (coherentActionUnderlyingMap Tgrp Y'.stack Y'.action Y.stack Y.action j).left)
    (α : W.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp) g j)
    (hCartesian : ∀ x, (α.app x).toFunctor.IsEquivalence) :
    AH Z →ₗ[ℚ] AH W :=
  equivariantChowTotalMap Z W (fun i : ℤ => i - (d : ℤ))
    (fun i => equivariantChowRefinedGysin Y' Y Z W j g d hj α hCartesian i)

/-- An equivariant map to `X` from a separated finite-type Deligne–Mumford stack over
the same base scheme, with an action of the same split torus. -/
structure EquivariantChowTest {S : Scheme.{u}} {T : {T : Grp (Over S) // IsSplitTorusOver T}}
    (X : EquivariantDMStack S T) where
  source : EquivariantDMStack S T
  hom : source.action.action ⟶ X.action.action

/-- A testwise family acts on the total equivariant Chow homology of each test. -/
abbrev EquivariantChowOperators (X : AffineEquivariantDMStack k r) :=
  (a : EquivariantChowTest X) → Module.End ℚ (AH a.source)

/-- Evaluate a family on a given equivariant test. -/
def equivariantChowOperatorAt {X : AffineEquivariantDMStack k r} (c : EquivariantChowOperators X)
    (Z : AffineEquivariantDMStack k r) (g : Z.action.action ⟶ X.action.action) :
    Module.End ℚ (AH Z) :=
  c (EquivariantChowTest.mk Z g)

/-- Test families are invariant under isomorphisms of test maps and commute with the
equivariant Chow operations. In the refined Gysin clause, `j` is the regular immersion,
`gY` maps the test to its target, and `α` exhibits `W` as the 2-Cartesian pullback. -/
def EquivariantChowTestMap (X : AffineEquivariantDMStack k r)
    (c : EquivariantChowOperators X) : Prop :=
  (∀ (Z : AffineEquivariantDMStack k r) (g g' : Z.action.action ⟶ X.action.action),
    Nonempty (g ≅ g') → c (EquivariantChowTest.mk Z g) = c (EquivariantChowTest.mk Z g')) ∧
  (∀ (Z' Z : AffineEquivariantDMStack k r) (h : Z'.action.action ⟶ Z.action.action)
    (hh : IsProperMorphismDMStacks Z'.isDM Z.isDM
      (coherentActionUnderlyingMap Tgrp Z'.stack Z'.action Z.stack Z.action h))
    (g : Z.action.action ⟶ X.action.action),
    let f := equivariantChowTotalMap Z' Z id (equivariantChowPushforward Z' Z h hh)
    ∀ x : AH Z', (equivariantChowOperatorAt c Z g).toFun (f.toFun x) =
      f.toFun ((equivariantChowOperatorAt c Z' (h ≫ g)).toFun x)) ∧
  (∀ (Z' Z : AffineEquivariantDMStack k r) (h : Z'.action.action ⟶ Z.action.action)
    (hf : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp Z'.stack Z'.action Z.stack Z.action h).left)
    (d : ℕ) (hd : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp Z'.stack Z'.action Z.stack Z.action h).left d)
    (g : Z.action.action ⟶ X.action.action),
    let f := equivariantChowTotalFlat (k := k) (r := r) Z' Z h hf d hd
    ∀ x : AH Z, (equivariantChowOperatorAt c Z' (h ≫ g)).toFun (f.toFun x) =
      f.toFun ((equivariantChowOperatorAt c Z g).toFun x)) ∧
  (∀ (Y' Y Z W : AffineEquivariantDMStack k r)
    (j : Y'.action.action ⟶ Y.action.action) (gY : Z.action.action ⟶ Y.action.action)
    (d : ℕ) (hj : IsStackRegularClosedImmersionOfCodimension d
      (coherentActionUnderlyingMap Tgrp Y'.stack Y'.action Y.stack Y.action j).left)
    (α : W.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp) gY j)
    (hCartesian : ∀ x, (α.app x).toFunctor.IsEquivalence)
    (g : Z.action.action ⟶ X.action.action),
    let f := equivariantChowTotalGysin (k := k) (r := r) Y' Y Z W j gY d hj α hCartesian
    let h := coherentActionFibreProjection (yonedaGrp.obj Tgrp) gY j α
    ∀ x : AH Z, (equivariantChowOperatorAt c W (h ≫ g)).toFun (f.toFun x) =
      f.toFun ((equivariantChowOperatorAt c Z g).toFun x))

/-- If a linear map intertwines two pairs of operators, it intertwines their products and sums. -/
private theorem intertwine_mul_add {M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N]
    [Module ℚ N] (f : M →ₗ[ℚ] N) {a a' : Module.End ℚ M} {b b' : Module.End ℚ N}
    (h : ∀ x, b.toFun (f.toFun x) = f.toFun (a.toFun x))
    (h' : ∀ x, b'.toFun (f.toFun x) = f.toFun (a'.toFun x)) (x : M) :
    (b * b').toFun (f.toFun x) = f.toFun ((a * a').toFun x) ∧
      (b + b').toFun (f.toFun x) = f.toFun ((a + a').toFun x) :=
  ⟨(congrArg b.toFun (h' x)).trans (h (a'.toFun x)),
    (congrArg₂ (· + ·) (h x) (h' x)).trans (f.map_add (a.toFun x) (a'.toFun x)).symm⟩

/-- A linear map intertwines multiplication by a rational number on source and target. -/
private theorem intertwine_algebraMap {M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N]
    [Module ℚ N] (f : M →ₗ[ℚ] N) (q : ℚ) (x : M) :
    (algebraMap ℚ (Module.End ℚ N) q).toFun (f.toFun x) =
      f.toFun ((algebraMap ℚ (Module.End ℚ M) q).toFun x) :=
  (f.map_smul q x).symm

/-- Intertwining is unchanged when the two operators are replaced by equal ones. -/
private theorem intertwine_congr {M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N]
    [Module ℚ N] (f : M →ₗ[ℚ] N) {a a' : Module.End ℚ M} {b b' : Module.End ℚ N}
    (ha : a = a') (hb : b = b') (h : ∀ x, b.toFun (f.toFun x) = f.toFun (a.toFun x)) (x : M) :
    b'.toFun (f.toFun x) = f.toFun (a'.toFun x) := by
  subst ha hb
  exact h x

/-- Sums and composites of natural operators are natural, so they form a subalgebra. -/
theorem equivariantNaturalChowOperators_exists (X : AffineEquivariantDMStack k r) :
    ∃ A : Subalgebra ℚ (EquivariantChowOperators X),
      ∀ c, c ∈ A ↔ EquivariantChowTestMap X c := by
  refine ⟨{ carrier := {c | EquivariantChowTestMap X c}
            mul_mem' := ?_
            add_mem' := ?_
            algebraMap_mem' := ?_ }, fun c => Iff.rfl⟩
  · rintro c c' ⟨h1, h2, h3, h4⟩ ⟨h1', h2', h3', h4'⟩
    exact ⟨fun Z g g' h => congrArg₂ (· * ·) (h1 Z g g' h) (h1' Z g g' h),
      fun Z' Z h hh g x => (intertwine_mul_add _ (h2 Z' Z h hh g) (h2' Z' Z h hh g) x).1,
      fun Z' Z h hf d hd g x =>
        (intertwine_mul_add _ (h3 Z' Z h hf d hd g) (h3' Z' Z h hf d hd g) x).1,
      fun Y' Y Z W j gY d hj α hC g x =>
        (intertwine_mul_add _ (h4 Y' Y Z W j gY d hj α hC g)
          (h4' Y' Y Z W j gY d hj α hC g) x).1⟩
  · rintro c c' ⟨h1, h2, h3, h4⟩ ⟨h1', h2', h3', h4'⟩
    exact ⟨fun Z g g' h => congrArg₂ (· + ·) (h1 Z g g' h) (h1' Z g g' h),
      fun Z' Z h hh g x => (intertwine_mul_add _ (h2 Z' Z h hh g) (h2' Z' Z h hh g) x).2,
      fun Z' Z h hf d hd g x =>
        (intertwine_mul_add _ (h3 Z' Z h hf d hd g) (h3' Z' Z h hf d hd g) x).2,
      fun Y' Y Z W j gY d hj α hC g x =>
        (intertwine_mul_add _ (h4 Y' Y Z W j gY d hj α hC g)
          (h4' Y' Y Z W j gY d hj α hC g) x).2⟩
  · intro q
    exact ⟨fun _ _ _ _ => rfl,
      fun Z' Z h hh _ x => intertwine_algebraMap
        (equivariantChowTotalMap Z' Z id (equivariantChowPushforward Z' Z h hh)) q x,
      fun Z' Z h hf d hd _ x => intertwine_algebraMap
        (equivariantChowTotalFlat (k := k) (r := r) Z' Z h hf d hd) q x,
      fun Y' Y Z W j gY d hj α hC _ x => intertwine_algebraMap
        (equivariantChowTotalGysin (k := k) (r := r) Y' Y Z W j gY d hj α hC) q x⟩

/-- The algebra of testwise families commuting with the Chow maps, before the
finite-degree-support condition is imposed. -/
def equivariantNaturalChowOperators (X : AffineEquivariantDMStack k r) :
    Subalgebra ℚ (EquivariantChowOperators X) :=
  Classical.choose (equivariantNaturalChowOperators_exists X)

/-- The rational vector space of compatible families of degree `p`. -/
@[blueprint "Concepts.cb7e60ecb3a37d9e66566772"]
def EquivariantOperationalChowClass (X : AffineEquivariantDMStack k r) (p : ℤ) :
    Submodule ℚ (EquivariantChowOperators X) :=
  let piece (Z : AffineEquivariantDMStack k r) (i : ℤ) : Submodule ℚ (AH Z) :=
    LinearMap.range (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i)
  (equivariantNaturalChowOperators X).toSubmodule ⊓
    Submodule.pi Set.univ (fun a : EquivariantChowTest X =>
      LinearMap.homogeneousSubmodule (S := ℚ) (R := ℚ) (piece a.source) (piece a.source) (-p))

/-- The ring of finite sums of homogeneous operational Chow classes. Multiplication is
testwise composition. -/
def equivariantOperationalChowRing (X : AffineEquivariantDMStack k r) :
    Subalgebra ℚ (EquivariantChowOperators X) :=
  Algebra.adjoin ℚ (⋃ p : ℤ, (EquivariantOperationalChowClass X p : Set _))

/-- Evaluation on the identity test gives cap on total equivariant Chow homology. -/
def equivariantOpCap (X : AffineEquivariantDMStack k r) :
    equivariantOperationalChowRing X →ₐ[ℚ] Module.End ℚ (AH X) := by
  with_reducible exact
    (Pi.evalAlgHom ℚ (fun a : EquivariantChowTest X => Module.End ℚ (AH a.source))
      (EquivariantChowTest.mk X (𝟙 X.action.action))).comp (equivariantOperationalChowRing X).val

/-- Precomposing test morphisms defines a homomorphism of the ambient operator algebras. -/
def equivariantChowFamilyPullback {X' X : AffineEquivariantDMStack k r}
    (f : X'.action.action ⟶ X.action.action) :
    EquivariantChowOperators X →ₐ[ℚ] EquivariantChowOperators X' :=
  { toFun := fun c a => c (EquivariantChowTest.mk a.source (a.hom ≫ f))
    map_one' := by
      funext a
      simp only [Pi.one_apply]
    map_mul' := by
      intro c d
      funext a
      simp only [Pi.mul_apply]
    map_zero' := by
      funext a
      simp only [Pi.zero_apply]
    map_add' := by
      intro c d
      funext a
      simp only [Pi.add_apply]
    commutes' := by
      intro q
      funext a
      simp only [Pi.algebraMap_apply] }

/-- Precomposing the tests with a fixed equivariant map preserves naturality. -/
private theorem equivariantChowTestMap_pullback {X' X : AffineEquivariantDMStack k r}
    (f : X'.action.action ⟶ X.action.action) (c : EquivariantChowOperators X)
    (hc : EquivariantChowTestMap X c) :
    EquivariantChowTestMap X' (equivariantChowFamilyPullback f c) := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have assoc : ∀ (Z' Z : AffineEquivariantDMStack k r) (h : Z'.action.action ⟶ Z.action.action)
      (g : Z.action.action ⟶ X'.action.action),
      c (EquivariantChowTest.mk Z' (h ≫ g ≫ f)) = c (EquivariantChowTest.mk Z' ((h ≫ g) ≫ f)) :=
    fun Z' Z h g => h1 Z' _ _ ⟨(Bicategory.associator h g f).symm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro Z g g' ⟨i⟩
    exact h1 Z _ _ ⟨Bicategory.whiskerRightIso i f⟩
  · intro Z' Z h hh g
    exact intertwine_congr (equivariantChowTotalMap Z' Z id (equivariantChowPushforward Z' Z h hh))
      (assoc Z' Z h g) rfl (h2 Z' Z h hh (g ≫ f))
  · intro Z' Z h hf d hd g
    exact intertwine_congr (equivariantChowTotalFlat (k := k) (r := r) Z' Z h hf d hd)
      rfl (assoc Z' Z h g) (h3 Z' Z h hf d hd (g ≫ f))
  · intro Y' Y Z W j gY d hj α hC g
    exact intertwine_congr
      (equivariantChowTotalGysin (k := k) (r := r) Y' Y Z W j gY d hj α hC)
      rfl (assoc W Z (coherentActionFibreProjection (yonedaGrp.obj Tgrp) gY j α) g)
      (h4 Y' Y Z W j gY d hj α hC (g ≫ f))

/-- Precomposing the tests with a fixed equivariant map sends classes of degree `p` to classes of
degree `p`. -/
private theorem equivariantChowFamilyPullback_mem_class {X' X : AffineEquivariantDMStack k r}
    (f : X'.action.action ⟶ X.action.action) (p : ℤ) (c : EquivariantChowOperators X)
    (hc : c ∈ EquivariantOperationalChowClass X p) :
    equivariantChowFamilyPullback f c ∈ EquivariantOperationalChowClass X' p := by
  obtain ⟨hn, hd⟩ := Submodule.mem_inf.1 hc
  refine Submodule.mem_inf.2 ⟨?_, Submodule.mem_pi.2 fun a _ =>
    Submodule.mem_pi.1 hd (EquivariantChowTest.mk a.source (a.hom ≫ f)) trivial⟩
  exact (Classical.choose_spec (equivariantNaturalChowOperators_exists X') _).2
    (equivariantChowTestMap_pullback f c
      ((Classical.choose_spec (equivariantNaturalChowOperators_exists X) c).1 hn))

/-- Precomposition preserves both naturality and homogeneous degree, and hence
preserves the algebra generated by the homogeneous operations. -/
theorem equivariantChowFamilyPullback_mem {X' X : AffineEquivariantDMStack k r}
    (f : X'.action.action ⟶ X.action.action)
    (c : equivariantOperationalChowRing X) :
    equivariantChowFamilyPullback f c.val ∈ equivariantOperationalChowRing X' := by
  have h : equivariantOperationalChowRing X ≤
      (equivariantOperationalChowRing X').comap (equivariantChowFamilyPullback f) := by
    refine Algebra.adjoin_le fun a ha => ?_
    obtain ⟨p, hp⟩ := Set.mem_iUnion.1 ha
    exact Algebra.subset_adjoin
      (Set.mem_iUnion.2 ⟨p, equivariantChowFamilyPullback_mem_class f p a hp⟩)
  exact h c.2

/-- Precomposition of test maps gives the pullback of operational Chow classes. -/
def equivariantOpPullback {X' X : AffineEquivariantDMStack k r}
    (f : X'.action.action ⟶ X.action.action) :
    equivariantOperationalChowRing X →ₐ[ℚ] equivariantOperationalChowRing X' :=
  ((equivariantChowFamilyPullback f).comp (equivariantOperationalChowRing X).val).codRestrict _
    (equivariantChowFamilyPullback_mem f)

end HodgeAtoms.Stack

