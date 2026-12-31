module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj
open CategoricalPullback

namespace HodgeAtoms

universe u r

/-- Pair an object `a` over `V` in any stack `M` with a `V`-point of `T` over `M.str a`,
forming an object of `T ×_S M` over `V`. -/
def stackActionPair {S : Scheme.{u}} (T : Grp (Over S)) (M : StackOver S)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (a : M.X.toSchPseudofunctor.obj V)
    (g : (yonedaGrp.obj T).obj (op (Over.mk (M.str a)))) :
    (groupSchemeActionProduct T.X M).X.toSchPseudofunctor.obj V :=
  { fst := ⟨⟨(g : Over.mk (M.str a) ⟶ T.X).left⟩⟩
    snd := a
    iso := eqToIso (by
      apply ULift.ext
      apply Discrete.ext
      exact Over.w (g : Over.mk (M.str a) ⟶ T.X)) }
















end HodgeAtoms
