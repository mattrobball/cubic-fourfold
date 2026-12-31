module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_atlas_dimension
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.atlas_base_change
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_scheme_smooth_pure_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.of_moduli_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.fibre_rank
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import StacksFrontier.AlgebraicGeometry.Curves.SingularGenusZero

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A smooth scheme over a field whose stack has dimension `d` is smooth of relative dimension `d`:
the dimension of the stack at a geometric point is measured on the scheme itself. -/
theorem smoothOfRelativeDimension_of_schemeStack {k : Type} [Field k] {Y : Scheme.{0}}
    (f : Y ⟶ Spec (CommRingCat.of k)) [Smooth f] (d : ℕ)
    (h : SmoothAlgebraicStackOfDimension ⟨schemeStack Y, schemeStackMap f⟩ (d : ℤ)) :
    SmoothOfRelativeDimension d f := by
  refine (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension f).mpr
    ⟨inferInstance, pureRelativeDimension_of_field_of_forall_topologicalKrullDimAt_eq f fun y => ?_⟩
  let K := AlgebraicClosure (Y.residueField y)
  let ι : Spec (CommRingCat.of K) ⟶ Y :=
    Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) K)) ≫ Y.fromSpecResidueField y
  have hι : ι.base (IsLocalRing.closedPoint K) = y :=
    Stacks.AlgebraicGeometry.specMap_comp_fromSpecResidueField_apply y _ _
  let x : GeometricPoint (schemeStack Y) := ⟨K, schemeStackMap ι⟩
  obtain ⟨n, hn, hd⟩ := topologicalKrullDimAt_eq_of_hasDimensionAt_etale_atlas
    ⟨schemeStack Y, schemeStackMap f⟩ h.1 (Over.mk f)
    (𝟙 (StackOver.toOver ⟨schemeStack Y, schemeStackMap f⟩))
    (inferInstanceAs (LocallyOfFiniteType f))
    (schemeStack_id_isRepresentableWith Y).1 (schemeStack_id_isRepresentableWith Y).2 x (h.2.2 x) ι
    (eqToIso (congrArg (fun a : Spec (CommRingCat.of K) ⟶ Y =>
      (⟨⟨a⟩⟩ : ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ Y)))) (Category.id_comp ι).symm))
  obtain rfl : d = n := by exact_mod_cast hd
  rw [tauCeti_topologicalKrullDimAt_eq_stacks]
  exact (congrArg (Stacks.topologicalKrullDimAt Y) hι).symm.trans hn

/-- A smooth algebraic stack of dimension `d` over a scheme `B` which is smooth over `S` is a smooth
algebraic stack of dimension `d` over `S`. -/
theorem SmoothAlgebraicStackOfDimension.comp_base {B S : Scheme.{0}} (s : B ⟶ S) [Smooth s]
    {𝒳 : StackOver B} {d : ℤ} (h : SmoothAlgebraicStackOfDimension 𝒳 d) :
    SmoothAlgebraicStackOfDimension ⟨𝒳.X, 𝒳.toBase.vcomp (schemeStackMap s)⟩ d := by
  refine ⟨h.1, ?_, fun x => ?_⟩
  · obtain ⟨A, hA⟩ := h.2.1
    have hA' : Smooth (𝒳.atlasStr A) := hA
    have hs : Smooth (𝒳.atlasStr A ≫ s) := inferInstance
    exact ⟨A, hs⟩
  · have hx := h.2.2 x
    rw [hasDimensionAt_def] at hx ⊢
    obtain ⟨A, hA, hx⟩ := hx
    have hs : LocallyOfFiniteType (𝒳.atlasStr A ≫ s) := inferInstance
    exact ⟨A, hs, hx⟩

end HodgeAtoms.Stack
