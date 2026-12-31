module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.def.stack_layer.smooth_algebraic_stack_of_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.represented_evaluation_open_geometry_open_locus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.represented_evaluation_open_geometry_scheme_stack_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.represented_evaluation_open_geometry_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.represented_evaluation_open_geometry_source_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- A smooth scheme representing the inverse image of an open gives smooth open stack charts. -/
@[blueprint "represented_evaluation_open_geometry"]
theorem representedEvaluationOpenGeometry
    {k : Type} [Field k]
    (M : StackOver (Spec (CommRingCat.of k))) (hM : IsSeparatedDMFiniteType M)
    (S : Over (Spec (CommRingCat.of k))) (W : S.left.Opens)
    (ev : StackOver.Hom M ⟨schemeStack S.left, schemeStackMap S.hom⟩)
    {T : Scheme.{0}} (f : T ⟶ (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 6 f] :
    let SStack : StackOver (Spec (CommRingCat.of k)) := ⟨schemeStack S.left, schemeStackMap S.hom⟩
    let WStack : StackOver (Spec (CommRingCat.of k)) := ⟨schemeStack W.toScheme, schemeStackMap (W.ι ≫ S.hom)⟩
    let openMap : StackOver.Hom WStack SStack :=
      StackOver.Hom.mk' (schemeStackMap W.ι) (fun Q a =>
        Category.assoc (pt (yoneda.obj W.toScheme) a) W.ι S.hom)
    let U := StackOver.twoFibreProduct ev openMap
    let j := StackOver.twoFibreProductFst ev openMap
    let TStack : StackOver (Spec (CommRingCat.of k)) := ⟨schemeStack T, schemeStackMap f⟩
    ∀ (Φ : StackOver.Hom TStack U),
      (∀ Q : Scheme.{0}, ((Φ.left.app ⟨op Q⟩).toFunctor).IsEquivalence) →
      let jT : StackOver.toOver TStack ⟶ StackOver.toOver M := Φ ≫ j
    IsSeparatedDMFiniteType U ∧
        representableOpenImmersion M.X.toSchPseudofunctor U.X.toSchPseudofunctor j.left ∧
        IsFlatMorphismDMStacks j.left ∧
        IsPureRelativeDimensionDMStacks j.left 0 ∧
        SmoothAlgebraicStackOfDimension U 6 ∧
        IsSeparatedDMFiniteType TStack ∧
        representableOpenImmersion M.X.toSchPseudofunctor TStack.X.toSchPseudofunctor jT.left ∧
        IsFlatMorphismDMStacks jT.left ∧
        IsPureRelativeDimensionDMStacks jT.left 0 ∧
        SmoothAlgebraicStackOfDimension TStack 6 := by
  classical
  intro SStack WStack openMap U j TStack Φ hΦ jT
  have hOpen := representedEvaluationOpenGeometryOpenLocus M hM S W ev
  rcases hOpen with ⟨hU, hJ, hFlat, hPure⟩
  have hTSmooth := representedEvaluationOpenGeometrySchemeStackSmooth f
  have hEq := representedEvaluationOpenGeometryEquivalence Φ
    ((TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff Φ.left).mpr hΦ) hU hTSmooth
  rcases hEq with ⟨hTDM, hUSmooth⟩
  have hSource := representedEvaluationOpenGeometrySourceMap j Φ hΦ hJ
  rcases hSource with ⟨hJT, hFlatT, hPureT⟩
  exact ⟨hU, hJ, hFlat, hPure, hUSmooth, hTDM, hJT, hFlatT, hPureT, hTSmooth⟩

end HodgeAtoms
