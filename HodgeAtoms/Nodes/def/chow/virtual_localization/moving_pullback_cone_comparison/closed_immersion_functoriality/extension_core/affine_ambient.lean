module
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.change_ambient
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_dimension
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.smooth_neighborhood
import HodgeAtoms.Nodes.«def».stack_layer.smooth_chart_str
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.ambient_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_projection_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.extract_tangent_action
import Mathlib.AlgebraicGeometry.AffineSpace
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
namespace HodgeAtoms.Stack
variable {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))}
  {p : StackOver.Hom X B}
set_option backward.isDefEq.respectTransparency false

theorem coneSpecialization_ambientStr {b : ℤ} (hB : SmoothAlgebraicStackOfDimension B b)
    (c : RelativeConeEmbeddingChart p.left) :
    ∃ s : c.P ⟶ Spec (.of K), c.toTarget.vcomp B.toBase = schemeStackMap s ∧ Smooth s := by
  obtain ⟨s, hs⟩ := exists_schemeStackMap_eq_vcomp B.toBase c.toTarget
  refine ⟨s, hs.symm, ?_⟩
  have he := congrArg (fun m : StackInGroupoids.Hom (schemeStack c.P) (schemeStack (Spec (.of K))) =>
    ((m.app ⟨op c.P⟩).toFunctor.obj ⟨⟨𝟙 c.P⟩⟩).down.as) hs
  change 𝟙 c.P ≫ s = B.str ((c.toTarget.app ⟨op c.P⟩).toFunctor.obj ⟨⟨𝟙 c.P⟩⟩) at he
  rw [Category.id_comp] at he
  rw [he]
  exact smooth_str_of_smooth_chart B hB.1 hB.2.1 c.toTarget c.smooth

theorem coneSpecialization_affineAmbient (c : RelativeConeEmbeddingChart p.left)
    (x : c.U) (s : c.P ⟶ Spec (.of K)) (hs : c.toTarget.vcomp B.toBase = schemeStackMap s)
    (d : ℕ) (hd : SmoothOfRelativeDimension d s) :
    ∃ (a : RelativeConeEmbeddingChart p.left) (y : a.U),
      StackPoints.ofScheme a.toSource y = StackPoints.ofScheme c.toSource x ∧
      IsAffine a.U ∧ IsAffine a.P ∧ AlgebraicGeometry.IsIntegral a.P ∧
      ∃ t : a.P ⟶ Spec (.of K), a.toTarget.vcomp B.toBase = schemeStackMap t ∧
        SmoothOfRelativeDimension d t := by
  let := c.isClosedImmersion
  have := SmoothOfRelativeDimension.smooth d s
  obtain ⟨H,hH,hI,r,_,hr,_,_,hx⟩ := regularSpecialization_smoothNeighborhood s
    (𝟙 c.P) (𝟙 c.P) (c.i x) ⟨_,rfl⟩ ⟨_,rfl⟩
  rw [Category.comp_id] at hx
  obtain ⟨u,hu⟩ := hx
  obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback u x hu
  have h0 : SmoothOfRelativeDimension 0 r := (Etale.iff_smoothOfRelativeDimension_zero _).mp hr
  have hdim : SmoothOfRelativeDimension d (r ≫ s) := by
    simpa only [zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + d) (r ≫ s))
  have hstr : ((schemeStackMap r).vcomp c.toTarget).vcomp B.toBase = schemeStackMap (r ≫ s) := by
    rw [schemeStackMap_comp_eq, ← hs]
    exact (vcomp_assoc_schemeStack (schemeStackMap r) c.toTarget B.toBase).symm
  obtain ⟨a, y, hy, ha, hi, ht⟩ := coneSpecialization_changeAmbient c r
    (pullback.snd r c.i) (pullback.fst r c.i) pullback.condition
    (compositionRepresentableSmooth _ _ (schemeStackMap_isRepresentableWith_smooth r) c.smooth) z
    (fun P q => IsAffine P ∧ AlgebraicGeometry.IsIntegral P ∧ ∃ t : P ⟶ Spec (.of K),
      q.vcomp B.toBase = schemeStackMap t ∧ SmoothOfRelativeDimension d t)
    ⟨hH,hI,r ≫ s,hstr,hdim⟩
  rw [hz] at hy
  let := a.isClosedImmersion
  exact ⟨a,y,hy,isAffine_of_isAffineHom a.i,ha,hi,ht⟩

theorem coneSpecialization_padAmbient (c : RelativeConeEmbeddingChart p.left)
    (x : c.U) (s : c.P ⟶ Spec (.of K)) (hs : c.toTarget.vcomp B.toBase = schemeStackMap s)
    (d : ℕ) (hd : SmoothOfRelativeDimension d s) (n : ℕ) :
    ∃ (a : RelativeConeEmbeddingChart p.left) (y : a.U),
      StackPoints.ofScheme a.toSource y = StackPoints.ofScheme c.toSource x ∧
      IsAffine a.U ∧ IsAffine a.P ∧ AlgebraicGeometry.IsIntegral a.P ∧
      ∃ t : a.P ⟶ Spec (.of K), a.toTarget.vcomp B.toBase = schemeStackMap t ∧
        SmoothOfRelativeDimension (n + d) t := by
  let V := 𝔸(ULift.{0} (Fin n); c.P)
  let r := V ↘ c.P
  let j : c.U ⟶ V := AffineSpace.homOfVector c.i (fun _ => 0)
  have hj : j ≫ r = c.i := AffineSpace.homOfVector_over _ _
  have hci : AlgebraicGeometry.IsClosedImmersion (j ≫ r) := hj.symm ▸ c.isClosedImmersion
  have hjc := AlgebraicGeometry.IsClosedImmersion.of_comp j r
  have hn : SmoothOfRelativeDimension n r := AffineSpace.smoothOfRelativeDimension_fin n
  have := SmoothOfRelativeDimension.smooth n r
  have hstr : ((schemeStackMap r).vcomp c.toTarget).vcomp B.toBase = schemeStackMap (r ≫ s) := by
    rw [schemeStackMap_comp_eq, ← hs]
    exact (vcomp_assoc_schemeStack (schemeStackMap r) c.toTarget B.toBase).symm
  obtain ⟨a,y,hy,t,ht,hdt⟩ := coneSpecialization_changeAmbient c r (𝟙 c.U) j
    (by rw [hj,Category.id_comp])
    (compositionRepresentableSmooth _ _ (schemeStackMap_isRepresentableWith_smooth r) c.smooth) x
    (fun P q => ∃ t : P ⟶ Spec (.of K), q.vcomp B.toBase = schemeStackMap t ∧
      SmoothOfRelativeDimension (n+d) t) ⟨r ≫ s,hstr,inferInstance⟩
  obtain ⟨a', y', he, h⟩ := coneSpecialization_affineAmbient (p := p) a y t ht _ hdt
  exact ⟨a',y',he.trans hy,h⟩
end HodgeAtoms.Stack
