module
import TauCeti.Topology.KrullDimension.Irreducible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.ambient_dimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.affine_ambient
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.embedding_chart_cover
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.base_change
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_lift
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.extract_tangent_action
import TauCeti.AlgebraicGeometry.Sites.Fpqc

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
variable {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
set_option backward.isDefEq.respectTransparency false

theorem coneSpecialization_smallerAmbient
    (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
    {P : Scheme} [AlgebraicGeometry.IsIntegral P] (t : P ⟶ Spec (.of K)) (n : ℕ)
    (hn : SmoothOfRelativeDimension n t) (c : RelativeConeEmbeddingChart p.left) (x : c.U)
    (j : c.P ⟶ P) (hj : Topology.IsInducing j) (hnd : ¬ DenseRange j) :
    ∃ d : ℕ, d < n ∧ ∃ (a : RelativeConeEmbeddingChart p.left) (y : a.U),
      StackPoints.ofScheme a.toSource y = StackPoints.ofScheme c.toSource x ∧
      IsAffine a.U ∧ IsAffine a.P ∧ AlgebraicGeometry.IsIntegral a.P ∧
      ∃ (s : a.P ⟶ Spec (.of K)),
        a.toTarget.vcomp B.toBase = schemeStackMap s ∧ SmoothOfRelativeDimension d s := by
  have hP : topologicalKrullDim P = n :=
    TauCeti.isPureDimensional_iff_topologicalKrullDim_eq.mp
      ((pureRelativeDimension_iff_of_field t).mp
        ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension t).mp hn).2).2
  have hfin : topologicalKrullDim c.P < ⊤ :=
    lt_of_le_of_lt hj.topologicalKrullDim_le (by rw [hP]; exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top n))
  obtain ⟨s,hs,hsm⟩ := coneSpecialization_ambientStr (p := p) hB c
  obtain ⟨V,r,d,v,ho,hv,hd,heq⟩ := smoothOfRelativeDimension_near s (c.i x)
  have hlt := lt_of_le_of_lt (TauCeti.topologicalKrullDimAt_le (c.i x))
    (hj.topologicalKrullDim_lt hnd hfin.ne)
  rw [heq,hP] at hlt
  have hdn : d < n := by exact_mod_cast hlt
  have hstr : ((schemeStackMap r).vcomp c.toTarget).vcomp B.toBase = schemeStackMap (r ≫ s) := by
    rw [schemeStackMap_comp_eq, ← hs]
    exact (vcomp_assoc_schemeStack (schemeStackMap r) c.toTarget B.toBase).symm
  let := c.isClosedImmersion
  obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := r) (g := c.i) v x hv
  obtain ⟨a,y,hy,t,ht,hdt⟩ := coneSpecialization_changeAmbient c r
    (pullback.snd r c.i) (pullback.fst r c.i) pullback.condition
    (compositionRepresentableSmooth _ _ (schemeStackMap_isRepresentableWith_smooth r) c.smooth) z
    (fun P q => ∃ t : P ⟶ Spec (.of K), q.vcomp B.toBase = schemeStackMap t ∧
      SmoothOfRelativeDimension d t) ⟨r ≫ s,hstr,hd⟩
  rw [hz] at hy
  obtain ⟨a',y',he,h⟩ := coneSpecialization_affineAmbient (p := p) a y t ht d hdt
  exact ⟨d,hdn,a',y',he.trans hy,h⟩

end HodgeAtoms.Stack
