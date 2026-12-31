module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_iso_over_point
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_scheme_base_change
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If a scheme point `t_W : h_W ⟶ F` factors, up to invertible modification, through a scheme
morphism `s : W ⟶ U` to the atlas scheme followed by the smooth atlas map `V.map`, then the
2-fibre product of any scheme point `a : h_A ⟶ F` with `t_W` is represented by an algebraic
space: it is the base change of the representation of `V.map` along `a` (Stacks Project,
Tag 05UL). -/
@[blueprint "def.stack_layer.smooth_atlas.space_rep_of_atlas_lift"]
theorem SmoothAtlas.spaceRep_of_atlasLift (F : StackInGroupoids.{u})
    (V : SmoothAtlas F.toSchPseudofunctor) {A W : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack A) F) (s : W ⟶ V.U)
    (tW : StackInGroupoids.Hom (schemeStack W) F)
    (h : Nonempty ((show (schemeStack W).toSchPseudofunctor ⟶ F.toSchPseudofunctor from
      (schemeStackMap s).vcomp V.map) ≅
        (show (schemeStack W).toSchPseudofunctor ⟶ F.toSchPseudofunctor from tW))) :
    Nonempty (SpaceRep a tW) := by
  obtain ⟨e⟩ := h
  obtain ⟨R0, _⟩ := V.isSmooth.2.2 A a
  obtain ⟨Rswap⟩ : Nonempty (SpaceRep a V.map) := by
    refine ⟨{
      space := R0.space
      isAlgebraicSpace := R0.isAlgebraicSpace
      equiv := fun b => R0.equiv b ⋙
        ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} V.map a).app ⟨b⟩).toFunctor
      isEquivalence := fun b => by
        have h1 := R0.isEquivalence b
        have h2 := TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u}
          (α := V.map) (β := a) ⟨b⟩
        exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h1 h2
      naturality := fun {b b'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R0.naturality u) _ ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R0.equiv b)
            (Cat.Hom.toNatIso
              ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} V.map a).naturality u.toLoc)) ≪≫
          (Functor.associator _ _ _).symm }⟩
  obtain ⟨R1, _⟩ := exists_spaceRep_schemeStackMap_vcomp a V.map Rswap s
  obtain ⟨R2, _⟩ := SpaceRep.iso_congr_point (P := fun _ _ _ => True) e R1 trivial
  exact ⟨R2⟩

end HodgeAtoms.Stack
