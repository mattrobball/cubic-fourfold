module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
public import HodgeAtoms.Nodes.def.chow.virtual_localization.fixed_point_free.cartesian_point_range
public import HodgeAtoms.Nodes.def.chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.def.chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.def.chow.transverse_gysin.open_part
import HodgeAtoms.Nodes.def.chow.stack_point_of_scheme.api.ofObj_app_schemeMap
import HodgeAtoms.Nodes.def.stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.point_lift
import TauCeti.AlgebraicGeometry.Sites.Fpqc

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Coverage by a scheme chart pulls back across both Cartesian squares. -/
theorem regularSpecialization_chartCover {N V X : StackInGroupoids.{0}} {U Y H : Scheme.{0}}
    (π : StackInGroupoids.Hom V X) (w : StackInGroupoids.Hom N V)
    (W : StackInGroupoids.Hom (schemeStack U) X) (v : StackInGroupoids.Hom (schemeStack Y) V)
    (n : StackInGroupoids.Hom (schemeStack H) N) {i : Y ⟶ U} {j : H ⟶ Y}
    (hv : IsTwoCartesian v (schemeStackMap i) π W) (hn : IsTwoCartesian n (schemeStackMap j) w v)
    (z : StackPoints N) (hz : stackPointsMap π (stackPointsMap w z) ∈ Set.range (StackPoints.ofScheme W)) :
    z ∈ Set.range (StackPoints.ofScheme n) := by
  have h : z ∈ Set.range (stackPointsMap n) := by
    apply (stackPointsMap_mem_range_iff_of_isTwoCartesian _ _ _ _ hn _).mp
    apply (stackPointsMap_mem_range_iff_of_isTwoCartesian _ _ _ _ hv _).mp
    obtain ⟨x, hx⟩ := hz
    exact ⟨StackPoints.ofScheme (𝟙 (schemeStack U).toSchPseudofunctor) x,
      (stackPointsMap_ofScheme_id W x).trans hx⟩
  obtain ⟨q, rfl⟩ := h
  obtain ⟨⟨T,hT,⟨⟨f⟩⟩⟩,rfl⟩ := q.exists_rep
  obtain ⟨t⟩ := nonempty_of_isSpecOfField hT
  refine ⟨(show T ⟶ H from f) t, ?_⟩
  exact (StackPoints.ofObj_app_schemeMap n f t).symm.trans
    ((StackPoints.ofObj_eq_mk (X := N) hT _ t).trans (stackPointsMap_mk n T hT ⟨⟨f⟩⟩).symm)

set_option backward.isDefEq.respectTransparency false in
/-- An fppf cover by good frames supplies a good embedding chart through every point. -/
theorem regularSpecialization_initialChart {X B : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X B} {M₁ : StackFiniteLocallyFreeModule X}
    (Good : ∀ (c : RelativeConeEmbeddingChart p) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (_ : Fin n → M₁.carrier.val.obj (op c.point)), Prop)
    (hGood : ∀ x : X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
      ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
    (z : StackPoints X) :
    ∃ c n w s, Good c n w s ∧
      ∃ x : c.U, StackPoints.ofScheme c.toSource x = z := by
  obtain ⟨⟨T,hT,o⟩,rfl⟩ := z.exists_rep
  obtain ⟨t⟩ := nonempty_of_isSpecOfField hT
  obtain ⟨R,hR,h⟩ := hGood ⟨T,o⟩
  obtain ⟨Y,f,hf,y,_⟩ := Scheme.exists_mem_range_of_mem_fppfTopology hR t
  obtain ⟨c,n,w,s,hc,⟨a⟩⟩ := h f hf
  refine ⟨c,n,w,s,hc,a.base y,?_⟩
  rw [StackPoints.ofScheme_eq_ofObj]
  exact (ofObj_map (X := X) a.base c.point.fiber y).symm.trans
    ((ofObj_eq_of_iso (X := X) (asIso a.fiber) y).symm.trans
      ((ofObj_map (X := X) f o y).trans (StackPoints.ofObj_eq_mk hT o (f y))))

end HodgeAtoms.Stack
