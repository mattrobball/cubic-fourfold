module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.catHom_eq_of_pt
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Monoidal.Subcategory

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj
open CategoricalPullback

namespace HodgeAtoms

universe u r





/-- Pair an object of a stack `M` over `S` with the identity point of `T` over its structure map.
The comparison with restriction is induced by restriction of that point and the identity on the
restricted object of `M`. -/
def sliceExtensionUnitSection {S : Scheme.{u}} (T : Grp (Over S)) (M : StackOver S) :
    StackInGroupoids.Hom M.X (groupSchemeActionProduct T.X M).X := by
  let unit := schemeStackMap (η[T.X]).left
  let point := M.toBase.vcomp unit
  let id := Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor
  let lhs := point.vcomp (schemeOverStack T.X).toBase
  let rhs := id.vcomp M.toBase
  have h : lhs = rhs := by
    have happ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) : lhs.app V = rhs.app V := by
      rcases V with ⟨⟨V⟩⟩
      apply catHom_eq_of_pt (P := yoneda.obj S)
      intro a
      change (M.str a ≫ (η[T.X]).left) ≫ T.X.hom = M.str a
      have he : (η[T.X]).left ≫ T.X.hom = 𝟙 S := Over.w (η[T.X])
      rw [Category.assoc, he, Category.comp_id]
    refine cat_strongTrans_ext happ ?_
    intro V W u a
    have hom_heq {x y x' y' : (schemeStack S).toSchPseudofunctor.obj W}
        (hx : x = x') (hy : y = y') (f : x ⟶ y) (g : x' ⟶ y') : HEq f g := by
      subst x'
      subst y'
      exact heq_of_eq Discrete.hom_eq
    apply hom_heq
    · exact congrArg (fun k => k.toFunctor.obj ((M.X.toSchPseudofunctor.map u).toFunctor.obj a))
        (happ W)
    · exact congrArg (fun k => ((schemeStack S).toSchPseudofunctor.map u).toFunctor.obj
        (k.toFunctor.obj a)) (happ V)
  exact schemeStackPullbackPair point id h












end HodgeAtoms
