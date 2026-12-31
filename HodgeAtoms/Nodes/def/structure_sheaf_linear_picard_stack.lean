module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-! # Picard stacks with coherent scalars in a sheaf of rings

All categorical structures are Mathlib structures on the given pseudofunctor and
its actual restriction functors. Scalars act by strong symmetric monoidal functors.
The pointwise tensor and constant unit endofunctor use Mathlib's monoidal functor
category. The component equations express monoidality of the addition and zero
comparisons, coherence of multiplication and addition, both distributivity laws,
and compatibility with restriction and the given pseudofunctor comparisons.

The site is arbitrary: in the geometric application it is the big fppf site of
the base stack, and the ring sheaf is its structure sheaf.
-/

@[expose] public section

universe v u v' u' w

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms

/-- A Picard structure and coherent ring-sheaf scalars on a groupoid-valued stack. -/
@[blueprint "def.structure_sheaf_linear_picard_stack"]
structure StructureSheafLinearPicardStack
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (O : Sheaf J CommRingCat.{w})
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}) where
  [groupoid : ∀ c : C, IsGroupoid (P.obj ⟨op c⟩)]
  [isStack : P.IsStack J]
  [monoidal : ∀ c : C, MonoidalCategory (P.obj ⟨op c⟩)]
  [symmetric : ∀ c : C, SymmetricCategory (P.obj ⟨op c⟩)]
  tensorInvertible (c : C) (x : P.obj ⟨op c⟩) :
    ∃ y : P.obj ⟨op c⟩, Nonempty (x ⊗ y ≅ 𝟙_ (P.obj ⟨op c⟩))
  [restrictionMonoidal : ∀ {c d : LocallyDiscrete Cᵒᵖ} (f : c ⟶ d),
    (P.map f).toFunctor.Monoidal]
  [restrictionIdMonoidal : ∀ c : C,
    NatTrans.IsMonoidal
      (show (P.map (𝟙 (LocallyDiscrete.mk (op c)))).toFunctor ⟶ 𝟭 (P.obj ⟨op c⟩)
        from (P.mapId ⟨op c⟩).hom.toNatTrans)]
  [restrictionCompMonoidal : ∀ {c d e : C} (f : d ⟶ c) (g : e ⟶ d),
    NatTrans.IsMonoidal
      (show (P.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor ⟶
          (P.map f.op.toLoc).toFunctor ⋙ (P.map g.op.toLoc).toFunctor
        from (P.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans)]
  scalar (c : C) : O.obj.obj (op c) → (P.obj ⟨op c⟩ ⥤ P.obj ⟨op c⟩)
  [scalarMonoidal : ∀ (c : C) (s : O.obj.obj (op c)), (scalar c s).Monoidal]
  [scalarBraided : ∀ (c : C) (s : O.obj.obj (op c)), (scalar c s).Braided]
  scalarMul (c : C) (s t : O.obj.obj (op c)) :
    scalar c (s * t) ≅ scalar c t ⋙ scalar c s
  scalarAdd (c : C) (s t : O.obj.obj (op c)) :
    scalar c (s + t) ≅ scalar c s ⊗ scalar c t
  scalarOne (c : C) : scalar c 1 ≅ 𝟭 (P.obj ⟨op c⟩)
  scalarZero (c : C) : scalar c 0 ≅ 𝟙_ (P.obj ⟨op c⟩ ⥤ P.obj ⟨op c⟩)
  /- The four scalar comparisons preserve the Picard addition in each fibre. -/
  [scalarMulMonoidal : ∀ (c : C) (s t : O.obj.obj (op c)),
    NatTrans.IsMonoidal (scalarMul c s t).hom]
  [scalarOneMonoidal : ∀ c : C, NatTrans.IsMonoidal (scalarOne c).hom]
  scalarAdd_unit (c : C) (s t : O.obj.obj (op c)) :
    Functor.LaxMonoidal.ε (scalar c (s + t)) ≫
        (scalarAdd c s t).hom.app (𝟙_ (P.obj ⟨op c⟩)) =
      (λ_ (𝟙_ (P.obj ⟨op c⟩))).inv ≫
        (Functor.LaxMonoidal.ε (scalar c s) ⊗ₘ Functor.LaxMonoidal.ε (scalar c t))
  scalarAdd_tensor (c : C) (s t : O.obj.obj (op c)) (x y : P.obj ⟨op c⟩) :
    Functor.LaxMonoidal.μ (scalar c (s + t)) x y ≫
        (scalarAdd c s t).hom.app (x ⊗ y) =
      ((scalarAdd c s t).hom.app x ⊗ₘ (scalarAdd c s t).hom.app y) ≫
        tensorμ ((scalar c s).obj x) ((scalar c t).obj x)
          ((scalar c s).obj y) ((scalar c t).obj y) ≫
        (Functor.LaxMonoidal.μ (scalar c s) x y ⊗ₘ
          Functor.LaxMonoidal.μ (scalar c t) x y)
  scalarZero_unit (c : C) :
    Functor.LaxMonoidal.ε (scalar c 0) ≫
        (scalarZero c).hom.app (𝟙_ (P.obj ⟨op c⟩)) = 𝟙 _
  scalarZero_tensor (c : C) (x y : P.obj ⟨op c⟩) :
    Functor.LaxMonoidal.μ (scalar c 0) x y ≫ (scalarZero c).hom.app (x ⊗ y) =
      ((scalarZero c).hom.app x ⊗ₘ (scalarZero c).hom.app y) ≫
        (λ_ (𝟙_ (P.obj ⟨op c⟩))).hom
  /- Multiplication and addition are coherent, including their units and zeros. -/
  mul_assoc (c : C) (s t r : O.obj.obj (op c)) (x : P.obj ⟨op c⟩) :
    (scalarMul c (s * t) r).hom.app x ≫
        (scalarMul c s t).hom.app ((scalar c r).obj x) =
      eqToHom (congrArg (fun a => (scalar c a).obj x) (_root_.mul_assoc s t r)) ≫
        (scalarMul c s (t * r)).hom.app x ≫
        (scalar c s).map ((scalarMul c t r).hom.app x)
  one_mul (c : C) (s : O.obj.obj (op c)) (x : P.obj ⟨op c⟩) :
    (scalarMul c 1 s).hom.app x ≫ (scalarOne c).hom.app ((scalar c s).obj x) =
      eqToHom (congrArg (fun a => (scalar c a).obj x) (_root_.one_mul s))
  mul_one (c : C) (s : O.obj.obj (op c)) (x : P.obj ⟨op c⟩) :
    (scalarMul c s 1).hom.app x ≫ (scalar c s).map ((scalarOne c).hom.app x) =
      eqToHom (congrArg (fun a => (scalar c a).obj x) (_root_.mul_one s))
  add_assoc (c : C) (s t r : O.obj.obj (op c)) (x : P.obj ⟨op c⟩) :
    (scalarAdd c (s + t) r).hom.app x ≫
        ((scalarAdd c s t).hom.app x ▷ (scalar c r).obj x) ≫
        (α_ ((scalar c s).obj x) ((scalar c t).obj x) ((scalar c r).obj x)).hom =
      eqToHom (congrArg (fun a => (scalar c a).obj x) (_root_.add_assoc s t r)) ≫
        (scalarAdd c s (t + r)).hom.app x ≫
        ((scalar c s).obj x ◁ (scalarAdd c t r).hom.app x)
  zero_add (c : C) (s : O.obj.obj (op c)) (x : P.obj ⟨op c⟩) :
    (scalarAdd c 0 s).hom.app x ≫
        ((scalarZero c).hom.app x ▷ (scalar c s).obj x) ≫
        (λ_ ((scalar c s).obj x)).hom =
      eqToHom (congrArg (fun a => (scalar c a).obj x) (_root_.zero_add s))
  add_zero (c : C) (s : O.obj.obj (op c)) (x : P.obj ⟨op c⟩) :
    (scalarAdd c s 0).hom.app x ≫
        ((scalar c s).obj x ◁ (scalarZero c).hom.app x) ≫
        (ρ_ ((scalar c s).obj x)).hom =
      eqToHom (congrArg (fun a => (scalar c a).obj x) (_root_.add_zero s))
  add_comm (c : C) (s t : O.obj.obj (op c)) (x : P.obj ⟨op c⟩) :
    (scalarAdd c s t).hom.app x ≫
        (β_ ((scalar c s).obj x) ((scalar c t).obj x)).hom =
      eqToHom (congrArg (fun a => (scalar c a).obj x) (_root_.add_comm s t)) ≫
        (scalarAdd c t s).hom.app x
  mul_add (c : C) (s t r : O.obj.obj (op c)) (x : P.obj ⟨op c⟩) :
    (scalarMul c s (t + r)).hom.app x ≫
        (scalar c s).map ((scalarAdd c t r).hom.app x) ≫
        Functor.OplaxMonoidal.δ (scalar c s) ((scalar c t).obj x) ((scalar c r).obj x) =
      eqToHom (congrArg (fun a => (scalar c a).obj x) (_root_.mul_add s t r)) ≫
        (scalarAdd c (s * t) (s * r)).hom.app x ≫
        ((scalarMul c s t).hom.app x ⊗ₘ (scalarMul c s r).hom.app x)
  add_mul (c : C) (s t r : O.obj.obj (op c)) (x : P.obj ⟨op c⟩) :
    (scalarMul c (s + t) r).hom.app x ≫
        (scalarAdd c s t).hom.app ((scalar c r).obj x) =
      eqToHom (congrArg (fun a => (scalar c a).obj x) (_root_.add_mul s t r)) ≫
        (scalarAdd c (s * r) (t * r)).hom.app x ≫
        ((scalarMul c s r).hom.app x ⊗ₘ (scalarMul c t r).hom.app x)
  mul_zero (c : C) (s : O.obj.obj (op c)) (x : P.obj ⟨op c⟩) :
    (scalarMul c s 0).hom.app x ≫
        (scalar c s).map ((scalarZero c).hom.app x) ≫
        Functor.OplaxMonoidal.η (scalar c s) =
      eqToHom (congrArg (fun a => (scalar c a).obj x) (MulZeroClass.mul_zero s)) ≫
        (scalarZero c).hom.app x
  zero_mul (c : C) (s : O.obj.obj (op c)) (x : P.obj ⟨op c⟩) :
    (scalarMul c 0 s).hom.app x ≫ (scalarZero c).hom.app ((scalar c s).obj x) =
      eqToHom (congrArg (fun a => (scalar c a).obj x) (MulZeroClass.zero_mul s)) ≫
        (scalarZero c).hom.app x
  /- Restriction respects all four scalar comparisons, identities and composition. -/
  scalarRestriction {c d : C} (f : d ⟶ c) (s : O.obj.obj (op c)) :
    scalar c s ⋙ (P.map f.op.toLoc).toFunctor ≅
      (P.map f.op.toLoc).toFunctor ⋙ scalar d (O.obj.map f.op s)
  [scalarRestrictionMonoidal : ∀ {c d : C} (f : d ⟶ c) (s : O.obj.obj (op c)),
    NatTrans.IsMonoidal (scalarRestriction f s).hom]
  restriction_mul {c d : C} (f : d ⟶ c) (s t : O.obj.obj (op c))
      (x : P.obj ⟨op c⟩) :
    (scalarRestriction f (s * t)).hom.app x ≫
        eqToHom (congrArg
          (fun a => (scalar d a).obj ((P.map f.op.toLoc).toFunctor.obj x))
          (map_mul (O.obj.map f.op).hom s t)) ≫
        (scalarMul d (O.obj.map f.op s) (O.obj.map f.op t)).hom.app
          ((P.map f.op.toLoc).toFunctor.obj x) =
      (P.map f.op.toLoc).toFunctor.map ((scalarMul c s t).hom.app x) ≫
        (scalarRestriction f s).hom.app ((scalar c t).obj x) ≫
        (scalar d (O.obj.map f.op s)).map ((scalarRestriction f t).hom.app x)
  restriction_add {c d : C} (f : d ⟶ c) (s t : O.obj.obj (op c))
      (x : P.obj ⟨op c⟩) :
    (scalarRestriction f (s + t)).hom.app x ≫
        eqToHom (congrArg
          (fun a => (scalar d a).obj ((P.map f.op.toLoc).toFunctor.obj x))
          (map_add (O.obj.map f.op).hom s t)) ≫
        (scalarAdd d (O.obj.map f.op s) (O.obj.map f.op t)).hom.app
          ((P.map f.op.toLoc).toFunctor.obj x) =
      (P.map f.op.toLoc).toFunctor.map ((scalarAdd c s t).hom.app x) ≫
        Functor.OplaxMonoidal.δ (P.map f.op.toLoc).toFunctor
          ((scalar c s).obj x) ((scalar c t).obj x) ≫
        ((scalarRestriction f s).hom.app x ⊗ₘ (scalarRestriction f t).hom.app x)
  restriction_one {c d : C} (f : d ⟶ c) (x : P.obj ⟨op c⟩) :
    (scalarRestriction f 1).hom.app x ≫
        eqToHom (congrArg
          (fun a => (scalar d a).obj ((P.map f.op.toLoc).toFunctor.obj x))
          (map_one (O.obj.map f.op).hom)) ≫
        (scalarOne d).hom.app ((P.map f.op.toLoc).toFunctor.obj x) =
      (P.map f.op.toLoc).toFunctor.map ((scalarOne c).hom.app x)
  restriction_zero {c d : C} (f : d ⟶ c) (x : P.obj ⟨op c⟩) :
    (scalarRestriction f 0).hom.app x ≫
        eqToHom (congrArg
          (fun a => (scalar d a).obj ((P.map f.op.toLoc).toFunctor.obj x))
          (map_zero (O.obj.map f.op).hom)) ≫
        (scalarZero d).hom.app ((P.map f.op.toLoc).toFunctor.obj x) =
      (P.map f.op.toLoc).toFunctor.map ((scalarZero c).hom.app x) ≫
        Functor.OplaxMonoidal.η (P.map f.op.toLoc).toFunctor
  restriction_id (c : C) (s : O.obj.obj (op c)) (x : P.obj ⟨op c⟩) :
    (scalarRestriction (𝟙 c) s).hom.app x ≫
        eqToHom (congrArg
          (fun a => (scalar c a).obj ((P.map (𝟙 c).op.toLoc).toFunctor.obj x))
          (O.obj.map_id_apply (op c) s)) ≫
        (scalar c s).map ((P.mapId ⟨op c⟩).hom.toNatTrans.app x) =
      (P.mapId ⟨op c⟩).hom.toNatTrans.app ((scalar c s).obj x)
  restriction_comp {c d e : C} (f : d ⟶ c) (g : e ⟶ d)
      (s : O.obj.obj (op c)) (x : P.obj ⟨op c⟩) :
    (scalarRestriction (g ≫ f) s).hom.app x ≫
        eqToHom (congrArg
          (fun a => (scalar e a).obj ((P.map (g ≫ f).op.toLoc).toFunctor.obj x))
          (O.obj.map_comp_apply f.op g.op s)) ≫
        (scalar e (O.obj.map g.op (O.obj.map f.op s))).map
          ((P.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x) =
      (P.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app ((scalar c s).obj x) ≫
        (P.map g.op.toLoc).toFunctor.map ((scalarRestriction f s).hom.app x) ≫
        (scalarRestriction g (O.obj.map f.op s)).hom.app
          ((P.map f.op.toLoc).toFunctor.obj x)

end HodgeAtoms
