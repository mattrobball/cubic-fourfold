module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.stage
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex

public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pullbacks of a finite locally free module along two composites of two maps which are
isomorphic have isomorphic carriers. -/
theorem pullback_two_carrier_iso {A B B' D : StackInGroupoids.{u}}
    (a : StackInGroupoids.Hom A B) (b : StackInGroupoids.Hom B D)
    (a' : StackInGroupoids.Hom A B') (b' : StackInGroupoids.Hom B' D)
    (σ : @Iso (A.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (a.vcomp b) (a'.vcomp b'))
    (E : StackFiniteLocallyFreeModule D) :
    Nonempty ((stackFiniteLocallyFree_pullback a (stackFiniteLocallyFree_pullback b E)).carrier ≅
      (stackFiniteLocallyFree_pullback a' (stackFiniteLocallyFree_pullback b' E)).carrier) := by
  obtain ⟨i⟩ := pullback_carrier_iso_of_modification σ E
  exact ⟨stackFiniteLocallyFree_pullbackCompIso a b E ≪≫ i.symm ≪≫
    (stackFiniteLocallyFree_pullbackCompIso a' b' E).symm⟩

/-- The same comparison for a composite of three maps against a composite of two. -/
theorem pullback_three_two_carrier_iso {A B C C' D : StackInGroupoids.{u}}
    (m : StackInGroupoids.Hom A B) (t : StackInGroupoids.Hom B C) (g : StackInGroupoids.Hom C D)
    (t' : StackInGroupoids.Hom A C') (h : StackInGroupoids.Hom C' D)
    (σ : @Iso (A.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((m.vcomp t).vcomp g) (t'.vcomp h))
    (E : StackFiniteLocallyFreeModule D) :
    Nonempty ((stackFiniteLocallyFree_pullback m (stackFiniteLocallyFree_pullback t
        (stackFiniteLocallyFree_pullback g E))).carrier ≅
      (stackFiniteLocallyFree_pullback t' (stackFiniteLocallyFree_pullback h E)).carrier) := by
  obtain ⟨i⟩ := pullback_two_carrier_iso (m.vcomp t) g t' h σ E
  exact ⟨stackFiniteLocallyFree_pullbackCompIso m t (stackFiniteLocallyFree_pullback g E) ≪≫ i⟩

/-- The same comparison for two composites of three maps. -/
theorem pullback_three_carrier_iso {A B C B' C' D : StackInGroupoids.{u}}
    (a : StackInGroupoids.Hom A B) (b : StackInGroupoids.Hom B C) (c : StackInGroupoids.Hom C D)
    (a' : StackInGroupoids.Hom A B') (b' : StackInGroupoids.Hom B' C')
    (c' : StackInGroupoids.Hom C' D)
    (σ : @Iso (A.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((a.vcomp b).vcomp c) ((a'.vcomp b').vcomp c'))
    (E : StackFiniteLocallyFreeModule D) :
    Nonempty ((stackFiniteLocallyFree_pullback a (stackFiniteLocallyFree_pullback b
        (stackFiniteLocallyFree_pullback c E))).carrier ≅
      (stackFiniteLocallyFree_pullback a' (stackFiniteLocallyFree_pullback b'
        (stackFiniteLocallyFree_pullback c' E))).carrier) := by
  obtain ⟨i⟩ := pullback_two_carrier_iso (a.vcomp b) c (a'.vcomp b') c' σ E
  exact ⟨stackFiniteLocallyFree_pullbackCompIso a b (stackFiniteLocallyFree_pullback c E) ≪≫ i ≪≫
    (stackFiniteLocallyFree_pullbackCompIso a' b' (stackFiniteLocallyFree_pullback c' E)).symm⟩

/-- In a bicategory, a commutative square `m ≫ t ≅ t' ≫ f` and a comparison `f ≫ g ≅ h` give
`(m ≫ t) ≫ g ≅ t' ≫ h`. -/
theorem nonempty_square_paste_iso {B : Type*} [Bicategory B] {a b c c' d : B}
    (m : a ⟶ b) (t : b ⟶ c) (g : c ⟶ d) (t' : a ⟶ c') (f : c' ⟶ c) (h : c' ⟶ d)
    (α : Nonempty (m ≫ t ≅ t' ≫ f)) (β : Nonempty (f ≫ g ≅ h)) :
    Nonempty ((m ≫ t) ≫ g ≅ t' ≫ h) := by
  obtain ⟨α⟩ := α
  obtain ⟨β⟩ := β
  exact ⟨Bicategory.whiskerRightIso α g ≪≫ Bicategory.associator t' f g ≪≫
    Bicategory.whiskerLeftIso t' β⟩

/-- In a bicategory, `(e ≫ t') ≫ q ≅ (p ≫ t) ≫ g` follows from a commutative square
`m ≫ t ≅ t' ≫ h`, a comparison `h ≫ g ≅ q` and `e ≫ m ≅ p`. -/
theorem nonempty_gysin_paste_iso {B : Type*} [Bicategory B] {a w cw z cz d : B}
    (e : a ⟶ w) (t' : w ⟶ cw) (q : cw ⟶ d) (p : a ⟶ z) (t : z ⟶ cz) (g : cz ⟶ d)
    (m : w ⟶ z) (h : cw ⟶ cz)
    (α : Nonempty (m ≫ t ≅ t' ≫ h)) (β : Nonempty (h ≫ g ≅ q)) (hw : Nonempty (e ≫ m ≅ p)) :
    Nonempty ((e ≫ t') ≫ q ≅ (p ≫ t) ≫ g) := by
  obtain ⟨s⟩ := nonempty_square_paste_iso m t g t' h q α β
  obtain ⟨w⟩ := hw
  exact ⟨Bicategory.associator e t' q ≪≫ Bicategory.whiskerLeftIso e s.symm ≪≫
    Bicategory.whiskerLeftIso e (Bicategory.associator m t g) ≪≫
    (Bicategory.associator e m (t ≫ g)).symm ≪≫
    Bicategory.whiskerRightIso w (t ≫ g) ≪≫ (Bicategory.associator p t g).symm⟩

/-- Pullbacks of a module along two maps related by an isomorphism, precomposed with a
fixed map, have isomorphic carriers. -/
theorem pullback_congr_carrier_iso {A B D : StackInGroupoids.{u}}
    (a : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (b b' : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (σ : @Iso (B.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory b b')
    (E : StackFiniteLocallyFreeModule D) :
    Nonempty ((stackFiniteLocallyFree_pullback a
        (stackFiniteLocallyFree_pullback b E)).carrier ≅
      (stackFiniteLocallyFree_pullback a
        (stackFiniteLocallyFree_pullback b' E)).carrier) :=
  pullback_two_carrier_iso a b a b' (Bicategory.whiskerLeftIso a σ) E

/-- The Gysin paste for isomorphisms of stack morphisms, in vertical-composition form:
from `m ≫ t ≅ t' ≫ h` (as `vcomp`), `h ≫ g ≅ q` and `e ≫ m ≅ p` (as `vcomp`), get
`((e ≫ t') ≫ q) ≅ ((p ≫ t) ≫ g)` (as `vcomp`). -/
theorem nonempty_gysin_paste_iso_vcomp {A W CW Z CZ D : StackInGroupoids.{u}}
    (e : A.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
    (t' : W.toSchPseudofunctor ⟶ CW.toSchPseudofunctor)
    (q : CW.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (p : A.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (t : Z.toSchPseudofunctor ⟶ CZ.toSchPseudofunctor)
    (g : CZ.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (m : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (h : CW.toSchPseudofunctor ⟶ CZ.toSchPseudofunctor)
    (α : Nonempty (@Iso (W.toSchPseudofunctor ⟶ CZ.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (m.vcomp t) (t'.vcomp h)))
    (β : Nonempty (@Iso (CW.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (h ≫ g) q))
    (hw : Nonempty (@Iso (A.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (e.vcomp m) p)) :
    Nonempty (@Iso (A.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((e.vcomp t').vcomp q) ((p.vcomp t).vcomp g)) :=
  nonempty_gysin_paste_iso e t' q p t g m h α β hw

/-- Reindexing along a degree equality of a degree with itself does nothing. -/
theorem rationalChowReindex_self {X : StackInGroupoids.{u}} {a : ℤ} (e : a = a)
    (z : rationalChowGroup X a) : rationalChowReindex e z = z := by
  rfl

/-- A stack mapping from a stack with a geometric point has a geometric point. -/
theorem nonempty_geometricPoint_of_hom {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) (h : Nonempty (GeometricPoint X)) :
    Nonempty (GeometricPoint Y) :=
  h.map fun p =>
    letI := p.instField
    letI := p.instIsAlgClosed
    { K := p.K, point := p.point.vcomp f }

variable {k : Type u} [Field k] {r : ℕ}

local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- Two homogeneous classes in equal degrees give the same element of the total Chow module
once their evaluations at one stable pair agree. -/
theorem lof_eq_lof_of_eval (Z : AffineEquivariantDMStack k r)
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X)) {a b : ℤ} (e : a = b)
    (p : EdidinGrahamStablePair (K := k) r a Z.toStackOver.chowDimension)
    (hb : Z.toStackOver.chowDimension - b < p.codim)
    (u : EquivariantChowGroup Z a) (v : EquivariantChowGroup Z b)
    (h : equivariantChowEval Z b hZ ⟨p.codim, hb, p.pair, p.classifying, p.classifies⟩ v =
      rationalChowReindex (show a + (p.pair.dimension : ℤ) - (r : ℤ) =
        b + (p.pair.dimension : ℤ) - (r : ℤ) by omega) (equivariantChowEval Z a hZ p u)) :
    inc[Z, a] u = inc[Z, b] v := by
  subst e
  have huv : v = u := by
    apply (equivariantChowEval Z a hZ p).injective
    exact h.trans (rationalChowReindex_self _ _)
  rw [huv]

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Evaluating a stage Chern operation at its own stable pair gives the ordinary Chern
operation of the pulled back bundle on the evaluation of the input. -/
theorem eval_stageChern (Z : AffineEquivariantDMStack k r)
    (F : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp Z.stack Z.action).X)
    (j : ℕ) (i : ℤ) (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (b : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (hb : Z.toStackOver.chowDimension - (i - (j : ℤ)) < (b.codim : ℤ))
    (x : EquivariantChowGroup Z i) :
    equivariantChowEval Z (i - (j : ℤ)) hZ ⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩
        (stageChern (Classical.choose (equivariantChernOperations_compatible (K := k)))
          Z F j i hZ b hb x) =
      rationalChowReindex
        (show i + (b.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
          i - (j : ℤ) + (b.pair.dimension : ℤ) - (r : ℤ) by omega)
        ((Classical.choose (equivariantChernOperations_compatible (K := k)))
          (b.mixed (stackActionQuotientForget _ Z.stack Z.action))
          ((Z.comparisons i).mixedDM b)
          (stackFiniteLocallyFree_pullback
            ((b.toQuotient (stackActionQuotientForget _ Z.stack Z.action)).left) F) j
          (i + (b.pair.dimension : ℤ) - (r : ℤ))
          (equivariantChowEval Z i hZ b x)) := by
  rw [stageChern_apply]
  exact LinearEquiv.apply_symm_apply _ _

end HodgeAtoms.Stack
