module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_cart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api

import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

public noncomputable section

open CategoryTheory.Limits
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)


set_option backward.isDefEq.respectTransparency false in
/-- For two atlases of the same stack the split relation is the self-pullback
of the map of represented nerves in each degree. -/
theorem smoothAtlasSplitPair_identity_cartesian {X : StackInGroupoids.{u}}
    (hX : IsAlgebraicStack X) (a b : SmoothAtlas X.toSchPseudofunctor) (j : b.U ⟶ a.U)
    (c : SchemeMap j ≫ a.map ≅ b.map ≫ 𝟙 X.toSchPseudofunctor) :
    let U := representedSmoothCech X hX b
    let V := representedSmoothCech X hX a
    let t := smoothAtlasCechMap (𝟙 X.toSchPseudofunctor) hX hX a b j c
    let D := smoothAtlasSplitPair (𝟙 X.toSchPseudofunctor) hX hX a b j c
    ∀ n, @IsTwoCartesian (ofAlgSpace (D.W.obj n)) (ofAlgSpace (U.obj n))
      (ofAlgSpace (U.obj n)) (ofAlgSpace (V.obj n))
      (SpaceMap (D.p₂.app n)) (SpaceMap (D.p₁.app n)) (SpaceMap (t.app n)) (SpaceMap (t.app n)) := by
  intro U V t D n
  obtain ⟨q, hq, P, hA, hF, hS, _⟩ := D.relativeAtlasPullback n
  refine atlasSelfPullback_of_pointwise (D.p₁.app n) (D.p₂.app n) (t.app n)
    (NatTrans.congr_app D.ht n) q ?_ ?_ P hA hF hS
  · intro T x y
    let E := (relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) a n).1.2
    have := E.isEquivalence_hom_app ⟨T⟩
    exact ⟨fun f g => (E.hom.app ⟨T⟩).toFunctor.map_injective (Subsingleton.elim _ _)⟩
  · intro T x y hxy
    let i := 𝟙 X.toSchPseudofunctor
    let e : i ≫ i ≅ i ≫ i :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) i).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) i).symm
    have he : e = Iso.refl _ := by
      apply Iso.ext
      simp [e, i]
    obtain ⟨_, hpts⟩ := relativeCechSquareSourceMap_hasPoints hX hX i i
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X) i i e a b j c
    have hs := relativeCechSquareSourceHasPointsAtForStacks_iff.mp
      (((relativeCechSquareHasPoints_iff.mp hpts) n T).1)
    let E := (relativeCechAlgebraicSpaceModels hX i (stackIdentity_isRepresentable X) a n).1.2
    have bridge (z : (U.obj n).obj.obj T) :
        Nonempty (((E.inv.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((t.app n).hom.app T z)))) ≅
          (q.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk z))) := by
      refine ⟨(hs z).some ≪≫ ?_⟩
      rw [he]
      exact (hq ⟨T⟩ (ULift.up (Discrete.mk z))).some.symm
    exact ⟨(bridge x).some.symm ≪≫ eqToIso (by rw [hxy]) ≪≫ (bridge y).some⟩

end HodgeAtoms.Stack
