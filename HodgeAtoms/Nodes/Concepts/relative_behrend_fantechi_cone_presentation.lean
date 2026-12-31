module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.graded_algebra_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_embedding_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_type.pushforward_finite_type_for_coherent_module.local_finite_type_from_open_cover_public.instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
public import HodgeAtoms.Nodes.«def».chow.stack_chow_group.api
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import Mathlib.CategoryTheory.Preadditive.Comma

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

attribute [local instance] smallEtaleHasDerivedCategory

/-- The geometric hypotheses for applying relative intrinsic-cone descent to the
presented obstruction theory, over an arbitrary base scheme. -/
structure RelativePerfectObstructionTheory.ConeHypotheses
    {S : Scheme} {X B : StackOver S} {b : ℤ}
    (hX : DM X) (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) (r₁ r₀ : ℕ) : Prop where
  locallyFiniteType : ∀ (T : Scheme) (t : StackInGroupoids.Hom (schemeStack T) B.X)
      (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct p.left t)),
    LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
      (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p.left t))))
  relativeDM : IsRepresentableWith (HoldsViaSome (@FormallyUnramified ⊓ @LocallyOfFiniteType))
    (relativeStackDiagonal p.left)
  charts : ∀ (T : Scheme) (t : StackInGroupoids.Hom (schemeStack T) X.X) (x : T),
    ∃ (W : RelativeConeEmbeddingChart p.left) (R : SpaceRep W.toSource t)
      (y : Points R.space), Points.map R.toBase y = schemePoint T x
  perfect : PerfectAmplitudeComplex X.X hX.1 (DerivedCategory.Q.obj E.resolution)
  ranks : E.HasRanks r₁ r₀






end HodgeAtoms.Stack
