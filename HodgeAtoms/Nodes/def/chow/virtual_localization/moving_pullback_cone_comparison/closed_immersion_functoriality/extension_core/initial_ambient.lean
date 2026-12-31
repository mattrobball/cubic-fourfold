module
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

theorem coneSpecialization_pointedAmbient (hX : IsSeparatedDMFiniteType X)
    (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B) (η : StackPoints X.X) :
    ∃ (c : RelativeConeEmbeddingChart p.left) (x : c.U), StackPoints.ofScheme c.toSource x = η := by
  obtain ⟨L,hl,_,hL,q,hq⟩ := η.exists_isAlgClosed_rep
  let z : X.X.toSchPseudofunctor.CoGrothendieck := ⟨Spec (.of L), q⟩
  have hbase := (sliceModel_baseChange (M := X) p.left (Over.w p) hX.1 hX.2.2 hB.1).1
  obtain ⟨R,hR,h⟩ := exists_embeddingChartPointCover (p := p.left) hX.1 hB.1
    (fun T t => (hbase T t).2) z
  obtain ⟨T,f,hf,t,_⟩ := Scheme.exists_mem_range_of_mem_fppfTopology hR (IsLocalRing.closedPoint L)
  obtain ⟨c,⟨φ⟩⟩ := h f hf
  refine ⟨c,φ.base t,?_⟩
  rw [StackPoints.ofScheme_eq_ofObj]
  have hφ := X.X.isGroupoid T
  refine (ofObj_map φ.base c.point.fiber t).symm.trans ?_
  refine (ofObj_eq_of_iso (asIso φ.fiber).symm t).trans ?_
  exact (ofObj_map f z.fiber t).trans ((StackPoints.ofObj_eq_mk hL q (f t)).trans hq)

theorem coneSpecialization_initialAmbient (hX : IsSeparatedDMFiniteType X)
    (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B) (η : StackPoints X.X) :
    ∃ (d : ℕ) (c : RelativeConeEmbeddingChart p.left) (x : c.U),
      StackPoints.ofScheme c.toSource x = η ∧ IsAffine c.U ∧ IsAffine c.P ∧
      AlgebraicGeometry.IsIntegral c.P ∧ ∃ (s : c.P ⟶ Spec (.of K)),
        c.toTarget.vcomp B.toBase = schemeStackMap s ∧ SmoothOfRelativeDimension d s := by
  obtain ⟨c,x,hx⟩ := coneSpecialization_pointedAmbient hX hB p η
  obtain ⟨s,hs,hsm⟩ := coneSpecialization_ambientStr (p := p) hB c
  obtain ⟨V,d,hV,hd⟩ := s.exists_smoothOfRelativeDimension_ι_comp_of_smooth (c.i x)
  let r := V.ι
  have hstr : ((schemeStackMap r).vcomp c.toTarget).vcomp B.toBase = schemeStackMap (r ≫ s) := by
    rw [schemeStackMap_comp_eq, ← hs]
    exact (vcomp_assoc_schemeStack (schemeStackMap r) c.toTarget B.toBase).symm
  let := c.isClosedImmersion
  obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := r) (g := c.i) ⟨c.i x,hV⟩ x rfl
  obtain ⟨a,y,hy,t,ht,hdt⟩ := coneSpecialization_changeAmbient c r
    (pullback.snd r c.i) (pullback.fst r c.i) pullback.condition
    (compositionRepresentableSmooth _ _ (schemeStackMap_isRepresentableWith_smooth r) c.smooth) z
    (fun P q => ∃ t : P ⟶ Spec (.of K), q.vcomp B.toBase = schemeStackMap t ∧
      SmoothOfRelativeDimension d t) ⟨r ≫ s,hstr,hd⟩
  rw [hz,hx] at hy
  obtain ⟨a',y',he,h⟩ := coneSpecialization_affineAmbient (p := p) a y t ht d hdt
  exact ⟨d,a',y',he.trans hy,h⟩

end HodgeAtoms.Stack
