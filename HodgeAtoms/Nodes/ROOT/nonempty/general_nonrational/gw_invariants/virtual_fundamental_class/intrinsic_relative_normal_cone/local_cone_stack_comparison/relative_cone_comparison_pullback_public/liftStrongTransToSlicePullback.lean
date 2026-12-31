module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceOverMapFiberFunctor.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceOverMapFiberFunctor_liftObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceOverMapLiftHom.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceOverMapLiftObj_g
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.sliceOverMapShrink
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.liftStrongTransOfFaithfulFac
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.WithTerminal.Cone
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.UniformSpace.UniformEmbedding
import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.FiberedCategory.FiberedInGroupoids
public import TauCeti.CategoryTheory.Sites.Descent.Discrete

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits Bicategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v w w' a b

attribute [local instance] CategoryTheory.uliftCategory

/-! ### Generic bicategorical helpers for strong transformations into `Cat` -/





/-! ### Abstract lifting of strong transformations along a fibrewise faithful transformation -/

section AbstractLift

variable {C : Type*} [Category* C]
  {K L₁ L₂ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{a, b}}
  (π : L₁ ⟶ L₂) (α : K ⟶ L₂)


variable (SameBase : ∀ V : LocallyDiscrete Cᵒᵖ, L₁.obj V → L₁.obj V → Prop)
  (hSymm : ∀ V {a b : L₁.obj V}, SameBase V a b → SameBase V b a)
  (hFaithful : ∀ V {a b : L₁.obj V} {φ ψ : a ⟶ b},
    (π.app V).toFunctor.map φ = (π.app V).toFunctor.map ψ → φ = ψ)
  (hLiftHom : ∀ V {a b : L₁.obj V}, SameBase V a b →
    ∀ ψ : (π.app V).toFunctor.obj a ⟶ (π.app V).toFunctor.obj b,
      { φ : a ⟶ b // (π.app V).toFunctor.map φ = ψ })
  (objLift : ∀ V : LocallyDiscrete Cᵒᵖ, K.obj V → L₁.obj V)
  (objIso : ∀ V (x : K.obj V), (π.app V).toFunctor.obj (objLift V x) ≅ (α.app V).toFunctor.obj x)
  (hSameMap : ∀ V {x y : K.obj V}, (x ⟶ y) → SameBase V (objLift V x) (objLift V y))
  (hSameNat : ∀ {V V' : LocallyDiscrete Cᵒᵖ} (f : V ⟶ V') (x : K.obj V),
    SameBase V' (objLift V' ((K.map f).toFunctor.obj x))
      ((L₁.map f).toFunctor.obj (objLift V x)))







end AbstractLift

/-! ### Slice-extension base change along `r : W ⟶ T` -/



section SlicePullback

variable {C : Type u} [Category.{v} C] {T W : C}
  (r : W ⟶ T) (F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{w, w'})
  (hLoc : ∀ U, LocallySmall.{v} (F.obj U))
  {K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max u v w'}}
  (α : letI : ∀ U, LocallySmall.{v} (F.obj U) := hLoc
      K ⟶ sliceExtension (Pseudofunctor.shrinkHoms F :
        LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{v, w'}))
  (hK : K ⟶ Pseudofunctor.ofPresheaf.{max u v w'} (yoneda.obj W))
  (hBase : ∀ (V : LocallyDiscrete Cᵒᵖ) (x : K.obj V),
      letI : ∀ U, LocallySmall.{v} (F.obj U) := hLoc
      SliceExtension.g (show (totalProj (Pseudofunctor.shrinkHoms F :
            LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{v, w'})).Fiber V.as.unop from
          (α.app V).toFunctor.obj x) =
        ((hK.app V).toFunctor.obj x).down.as ≫ r)

/-- Lift `α : K ⟶ sliceExtension (Pseudofunctor.shrinkHoms F)` along the canonical slice
projection `sliceOverMapShrink r F hLoc`. At each `V` and `x : K.obj V`, the lifted object has
base map `((hK.app V).toFunctor.obj x).down.as : V ⟶ W`; its fibre datum is the fibre datum
of `(α.app V).toFunctor.obj x`, transported along `hBase V x`. Its arrows and strong
naturality isomorphisms are the lifts whose images under the corresponding fibre functors of
`sliceOverMapShrink r F hLoc` are the arrows and naturality isomorphisms of `α`. -/
def liftStrongTransToSlicePullback :
    K ⟶ sliceExtension (shrinkOverMap r F hLoc) :=
  liftStrongTransOfFaithful
    (sliceOverMapShrink r F hLoc) α
    (fun V a b =>
      SliceExtension.g (show (totalProj (shrinkOverMap r F hLoc)).Fiber V.as.unop from a) =
        SliceExtension.g (show (totalProj (shrinkOverMap r F hLoc)).Fiber V.as.unop from b))
    (fun _ _ _ h => h.symm)
    (fun V _ _ _ _ h => sliceOverMapFiberFunctor_map_injective r F hLoc V.as.unop h)
    (fun V _ _ hg ψ => ⟨sliceOverMapLiftHom r F hLoc V.as.unop hg ψ,
      sliceOverMapFiberFunctor_map_liftHom r F hLoc V.as.unop hg ψ⟩)
    (fun V x => sliceOverMapLiftObj r F hLoc (((hK.app V).toFunctor.obj x).down.as)
      ((α.app V).toFunctor.obj x) (hBase V x))
    (fun V x => eqToIso (sliceOverMapFiberFunctor_liftObj r F hLoc _ _ (hBase V x)))
    (fun V _ _ u => (sliceOverMapLiftObj_g r F hLoc _ _ _).trans
      ((Discrete.eq_of_hom ((hK.app V).toFunctor.map u)).trans
        (sliceOverMapLiftObj_g r F hLoc _ _ _).symm))
    (fun {_ _} f x => (sliceOverMapLiftObj_g r F hLoc _ _ _).trans
      (Discrete.eq_of_hom ((hK.naturality f).hom.toNatTrans.app x)))

/-- The canonical identification `liftStrongTransToSlicePullback ≫ sliceOverMapShrink ≅ α`. -/
@[no_expose] def liftStrongTransToSlicePullbackFac :
    liftStrongTransToSlicePullback r F hLoc α hK hBase ≫ sliceOverMapShrink r F hLoc ≅ α := by
  unfold liftStrongTransToSlicePullback
  exact liftStrongTransOfFaithfulFac
      (sliceOverMapShrink r F hLoc) α
      (fun V a b =>
        SliceExtension.g (show (totalProj (shrinkOverMap r F hLoc)).Fiber V.as.unop from a) =
          SliceExtension.g (show (totalProj (shrinkOverMap r F hLoc)).Fiber V.as.unop from b))
      (fun _ _ _ h => h.symm)
      (fun V _ _ _ _ h => sliceOverMapFiberFunctor_map_injective r F hLoc V.as.unop h)
      (fun V _ _ hg ψ => ⟨sliceOverMapLiftHom r F hLoc V.as.unop hg ψ,
        sliceOverMapFiberFunctor_map_liftHom r F hLoc V.as.unop hg ψ⟩)
      (fun V x => sliceOverMapLiftObj r F hLoc (((hK.app V).toFunctor.obj x).down.as)
        ((α.app V).toFunctor.obj x) (hBase V x))
      (fun V x => eqToIso (sliceOverMapFiberFunctor_liftObj r F hLoc _ _ (hBase V x)))
      (fun V _ _ u => (sliceOverMapLiftObj_g r F hLoc _ _ _).trans
        ((Discrete.eq_of_hom ((hK.app V).toFunctor.map u)).trans
          (sliceOverMapLiftObj_g r F hLoc _ _ _).symm))
      (fun {_ _} f x => (sliceOverMapLiftObj_g r F hLoc _ _ _).trans
        (Discrete.eq_of_hom ((hK.naturality f).hom.toNatTrans.app x)))

end SlicePullback

/-! ### Base change on the affine-line action domain -/


end HodgeAtoms.Stack
