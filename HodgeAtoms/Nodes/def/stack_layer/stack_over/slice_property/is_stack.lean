module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_property
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import TauCeti.CategoryTheory.Sites.Descent.Over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono

/-! # The slice pseudofunctor of a stack over `S` is a stack in groupoids on `Sch/S` -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- Whether a point of `X` over `T` lies over `h : T ⟶ S` can be checked on an fppf cover. -/
private theorem sliceProperty_isLocal {S : Scheme.{u}} (X : StackOver S) :
    HodgeAtoms.SmoothArtin.IsLocalObjectProperty (Scheme.fppfTopology.over S)
      X.sliceProperty := by
  intro T x R hR hx
  obtain ⟨⟨g⟩, hg⟩ : ∃ g : Discrete (T.left ⟶ S),
      (X.toBase.app ⟨op T.left⟩).toFunctor.obj x = ⟨g⟩ := ⟨_, rfl⟩
  rw [GrothendieckTopology.mem_over_iff] at hR
  have key : g = T.hom := by
    refine ((GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
      (J := Scheme.fppfTopology) (yoneda.obj S)) _ hR).isSeparatedFor.ext ?_
    intro Z f hf
    have h1 := (X.sliceProperty_iff (Over.mk (f ≫ T.hom)) _).1
      (hx (Over.homMk f : Over.mk (f ≫ T.hom) ⟶ T) ((Sieve.overEquiv_iff R f).1 hf))
    have h2 := eq_of_hom_schemeFibre
      ((X.toBase.naturality f.op.toLoc).hom.toNatTrans.app x)
    have h3 := h2.symm.trans h1
    have h4 : (⟨⟨f ≫ g⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op Z⟩) = ⟨⟨f ≫ T.hom⟩⟩ :=
      (congrArg (((schemeStack S).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj)
        hg).symm.trans h3
    exact congrArg (fun k => k.down.as) h4
  refine (X.sliceProperty_iff T x).2 (hg.trans ?_)
  rw [key]

/-- The fibres of the slice pseudofunctor of a stack over `S` are groupoids. -/
@[blueprint "stack_over_slice_property_is_groupoid"]
theorem StackOver.sliceProperty_isGroupoid {S : Scheme.{u}} (X : StackOver S)
    (U : (Over S)ᵒᵖ) : IsGroupoid (X.sliceProperty.fullsubcategory.obj ⟨U⟩) := by
  have := X.X.isGroupoid U.unop.left
  refine ⟨fun {x y} φ => ?_⟩
  have hφ : IsIso ((X.sliceProperty.prop ⟨U⟩).ι.map φ) :=
    IsGroupoid.all_isIso (C := X.X.toSchPseudofunctor.obj ⟨op U.unop.left⟩) _
  exact (X.sliceProperty.prop ⟨U⟩).fullyFaithfulι.isIso_of_isIso_map φ

/-- Let `X` be a stack over `S`. The pseudofunctor on `S`-schemes sending `g : T ⟶ S` to the
category of points of `X` over `T` lying over `g` is a stack for the fppf topology. -/
@[blueprint "stack_over_slice_property_is_stack"]
theorem StackOver.sliceProperty_isStack {S : Scheme.{u}} (X : StackOver S) :
    X.sliceProperty.fullsubcategory.IsStack (Scheme.fppfTopology.over S) := by
  have : X.X.toSchPseudofunctor.IsStack Scheme.fppfTopology := X.X.isStack
  exact (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff _
    (fun U => X.X.isGroupoid U.unop.left) _).2 (sliceProperty_isLocal X)

end HodgeAtoms.Stack
