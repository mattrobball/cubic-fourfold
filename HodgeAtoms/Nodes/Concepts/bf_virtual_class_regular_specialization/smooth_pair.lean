module
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_chart_str
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- The two structure morphisms to the field agree along the centre. -/
theorem regularSpecialization_smoothPair {K : Type} [Field K]
    {B' B : StackOver (Spec (.of K))} {d d' : ℤ}
    (hB : SmoothAlgebraicStackOfDimension B d)
    (hB' : SmoothAlgebraicStackOfDimension B' d')
    (i : StackOver.Hom B' B)
    {C P : Scheme.{0}} (j : C ⟶ P)
    (m : StackInGroupoids.Hom (schemeStack C) B'.X)
    (a : StackInGroupoids.Hom (schemeStack P) B.X)
    (ha : IsRepresentableWith (HoldsViaSome @Smooth) a)
    (sq : IsTwoCartesian m (schemeStackMap j) i.left a) :
    ∃ p : P ⟶ Spec (.of K), Smooth p ∧ Smooth (j ≫ p) := by
  have hm := isRepresentableWith_fst_of_isTwoCartesian sq ha
  obtain ⟨e, _⟩ := sq.exists_lift_isEquivalence
  let one : (schemeStack C).toSchPseudofunctor.obj ⟨op C⟩ :=
    show ULift.{1} (Discrete (C ⟶ C)) from ⟨⟨𝟙 _⟩⟩
  have he := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op C⟩)).app one
  have h₁ := StacksBridge.str_eq_of_hom B he.hom
  have h₂ := StackOver.Hom.str_app i C ((m.app ⟨op C⟩).toFunctor.obj one)
  have h₃ := str_schemeStack_app B a (𝟙 C ≫ j)
  have h : B'.str ((m.app ⟨op C⟩).toFunctor.obj one) =
      j ≫ B.str ((a.app ⟨op P⟩).toFunctor.obj
        (show ULift.{1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 _⟩⟩)) := by
    rw [← h₂]
    refine h₁.trans (h₃.trans ?_)
    rw [Category.id_comp]
  refine ⟨_, smooth_str_of_smooth_chart B hB.1 hB.2.1 a ha, ?_⟩
  rw [← h]
  exact smooth_str_of_smooth_chart B' hB'.1 hB'.2.1 m hm

end HodgeAtoms.Stack
