module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import Mathlib.Algebra.Category.Ring.Under.Basic
public import Mathlib.CategoryTheory.Comma.CardinalArrow
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w











/-- Restriction of a quotient along a slice, with the identification of its two
sheaves given by the specified isomorphism of arrows. -/
def isPicardQuotientSliceComparison {C : Type*} [Category* C]
    (J : GrothendieckTopology C) (V : C)
    [∀ W : Over V, HasWeakSheafify ((J.over V).over W) (Type w)]
    [∀ W : Over V, ((J.over V).over W).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w}))
    (d' : Arrow (Sheaf (J.over V) AddCommGrpCat.{w}))
    (e : d' ≅ (J.overPullback AddCommGrpCat.{w} V).mapArrow.obj d)
    (comparison : abelianQuotientStack (J.over V) d'.left d'.right d'.hom ⟶
      (Over.forget V).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)) : Prop :=
  let sliceComparison := abelianQuotientStackSliceRestriction J d.left d.right d.hom V
  let pushforward := (selectedPushforwardStackCoherence J V)
    d'.hom ((J.overPullback AddCommGrpCat.{w} V).map d.hom)
    e.hom.left e.hom.right e.hom.w.symm
  Nonempty (comparison ≫ sliceComparison ≅ pushforward)




end HodgeAtoms.Stack
