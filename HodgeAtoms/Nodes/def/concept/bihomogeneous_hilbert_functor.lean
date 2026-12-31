module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_condition_base_change_public.hilbertConditionBaseChange
@[expose] public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

/-- The subfunctor of the base change ideal sheaf functor consisting of flat, locally finitely presented closed subschemes with the given geometric fiber bihomogeneous Hilbert polynomial. -/
@[blueprint "def.concept.bihomogeneous_hilbert_functor"]
noncomputable def bihomogeneousHilbertSubfunctor {S : Scheme.{u}} (W : Scheme.{u}) (w : W ⟶ S)
    [IsGrothendieckProjective w]
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf W)
    (poly : MvPolynomial (Fin 2) ℚ) :
    Subfunctor (TauCeti.AlgebraicGeometry.baseChangeIdealSheafFunctor w) where
  obj T := {I | hilbertFiberCondition W w L₁ L₂ poly T.unop I}
  map φ I h := private hilbertConditionBaseChange W w L₁ L₂ poly φ I h
