module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.decent_algebraic_space
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_points_quasisober
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.etale_generic_point_backward.decent_etale_same_fiber_specialization_eq
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.decent_etale_points_generalizing
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etale_points_isOpenMap
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.scheme_dense_open_dimension_eq
import TauCeti.Topology.KrullDimension.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] specializationPreorder in
/-- An étale map from a scheme to a decent algebraic space sends proper specializations to proper
specializations of points. -/
private theorem decentEtale_points_strictMono {M : AlgSpace.{u}}
    (hDecent : decentAlgebraicSpace M) {W : Scheme.{u}} (a : yoneda.obj W ⟶ M.obj)
    (ha : MorphismProperty.presheaf @Etale a) :
    StrictMono (fun y : W => Points.map a (schemePoint W y)) := by
  have hCont : Continuous (fun y : W => Points.map a (schemePoint W y)) :=
    continuous_iSup_rng (i := W) (continuous_iSup_rng (i := a) continuous_coinduced_rng)
  intro x y hxy
  have hyx : y ⤳ x := hxy.le
  refine lt_of_le_not_ge (hyx.map hCont) fun hge => ?_
  obtain ⟨z, hzy, hzmap⟩ := decentEtale_points_generalizing M hDecent W a ha hge
  have hzEq : z = x :=
    decentEtale_sameFiber_specialization_eq M hDecent W a ha (hzy.trans hyx) hzmap
  exact hxy.not_ge (hzEq ▸ hzy)

attribute [local instance] specializationPreorder in
/-- One direction of the dimension comparison between an étale presentation and the point space
of a decent algebraic space. -/
private theorem etalePresentation_dimension_le_points_of_decentAlgebraicSpace
    {M : AlgSpace.{u}} (hDecent : decentAlgebraicSpace M)
    (π : EtalePresentation M.obj) :
    topologicalKrullDim π.U ≤ topologicalKrullDim (Points M.obj) := by
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
  exact iSup_le fun x => (WithBot.coe_le_coe.mpr (Order.coheight_le_coheight_apply_of_strictMono _
    (decentEtale_points_strictMono hDecent π.a π.isEtaleAtlas.etale) x)).trans
      (TauCeti.coheight_le_topologicalKrullDim _)

/-- The reverse direction of the dimension comparison between an étale presentation and the point
space of a decent algebraic space. -/
private theorem points_dimension_le_etalePresentation_of_decentAlgebraicSpace
    {M : AlgSpace.{u}} (hDecent : decentAlgebraicSpace M)
    (π : EtalePresentation M.obj) :
    topologicalKrullDim (Points M.obj) ≤ topologicalKrullDim π.U := by
  let f : π.U → Points M.obj := fun y => Points.map π.a (schemePoint π.U y)
  have hCont : Continuous f := by
    exact continuous_iSup_rng (i := π.U)
      (continuous_iSup_rng (i := π.a) continuous_coinduced_rng)
  have hGen : GeneralizingMap f :=
    decentEtale_points_generalizing M hDecent π.U π.a π.isEtaleAtlas.etale
  have hSurj : Function.Surjective f := etaleAtlas_points_surjective π.a π.isEtaleAtlas
  haveI : QuasiSober (Points M.obj) := decent_points_quasisober M hDecent
  exact hGen.topologicalKrullDim_le_of_surjective hCont hSurj

attribute [local instance] specializationPreorder in
/-- One direction of the dimension comparison between a dense open chart and an étale
presentation. -/
private theorem denseOpenScheme_dimension_le_etalePresentation {k : Type u} [Field k]
    {M : AlgSpace.{u}} {V : Scheme.{u}}
    (q : M.obj ⟶ yoneda.obj (Spec (CommRingCat.of k)))
    (hFT : HoldsViaSome @LocallyOfFiniteType q)
    (hDecent : decentAlgebraicSpace M)
    (j : yoneda.obj V ⟶ M.obj) (hOpen : (@IsOpenImmersion).presheaf j)
    (hDense : DenseRange (Points.map j)) (π : EtalePresentation M.obj) :
    topologicalKrullDim V ≤ topologicalKrullDim π.U := by
  have hEtale : MorphismProperty.presheaf @Etale j :=
    MorphismProperty.relative_monotone (fun _ _ f (hf : IsOpenImmersion f) => by
      have := hf; exact (inferInstance : Etale f)) _ hOpen
  refine le_trans ?_ (points_dimension_le_etalePresentation_of_decentAlgebraicSpace hDecent π)
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
  exact iSup_le fun x => (WithBot.coe_le_coe.mpr (Order.coheight_le_coheight_apply_of_strictMono _
    (decentEtale_points_strictMono hDecent j hEtale) x)).trans
      (TauCeti.coheight_le_topologicalKrullDim _)

attribute [local instance] specializationPreorder in
/-- The reverse direction of the dimension comparison between a dense open chart and an étale
presentation. -/
private theorem etalePresentation_dimension_le_denseOpenScheme {k : Type u} [Field k]
    {M : AlgSpace.{u}} {V : Scheme.{u}}
    (q : M.obj ⟶ yoneda.obj (Spec (CommRingCat.of k)))
    (hFT : HoldsViaSome @LocallyOfFiniteType q)
    (hDecent : decentAlgebraicSpace M)
    (j : yoneda.obj V ⟶ M.obj) (hOpen : (@IsOpenImmersion).presheaf j)
    (hDense : DenseRange (Points.map j)) (π : EtalePresentation M.obj) :
    topologicalKrullDim π.U ≤ topologicalKrullDim V := by
  have hEtale : MorphismProperty.presheaf @Etale j :=
    MorphismProperty.relative_monotone (fun _ _ f (hf : IsOpenImmersion f) => by
      have := hf; exact (inferInstance : Etale f)) _ hOpen
  -- It is enough to treat a presentation `ρ` whose scheme is locally of finite type over `k`.
  obtain ⟨ρ, hρ⟩ := hFT
  refine (etalePresentation_dimension_le_points_of_decentAlgebraicSpace hDecent π).trans
    ((points_dimension_le_etalePresentation_of_decentAlgebraicSpace hDecent ρ).trans ?_)
  let f : ρ.U → Points M.obj := fun y => Points.map ρ.a (schemePoint ρ.U y)
  let g : V → Points M.obj := fun v => Points.map j (schemePoint V v)
  have hfOpen : IsOpenMap f := etale_points_isOpenMap ρ.a ρ.isEtaleAtlas.etale
  have hgOpen : IsOpenMap g := etale_points_isOpenMap j hEtale
  have hfCont : Continuous f :=
    continuous_iSup_rng (i := ρ.U) (continuous_iSup_rng (i := ρ.a) continuous_coinduced_rng)
  have hgCont : Continuous g :=
    continuous_iSup_rng (i := V) (continuous_iSup_rng (i := j) continuous_coinduced_rng)
  haveI : QuasiSober (Points M.obj) := decent_points_quasisober M hDecent
  -- The inverse image `W` of `V` in the presentation is a dense open subscheme.
  let W : ρ.U.Opens := ⟨f ⁻¹' Set.range g, hgOpen.isOpen_range.preimage hfCont⟩
  have hW : Dense (W : Set ρ.U) := by
    rw [dense_iff_inter_open]
    rintro O hO ⟨o, ho⟩
    obtain ⟨p, y, hy, hyp⟩ := hDense.exists_mem_open (hfOpen O hO) ⟨f o, o, ho, rfl⟩
    obtain ⟨v, rfl⟩ : ∃ v, schemePoint V v = p := by
      obtain ⟨v, hv⟩ := etaleAtlas_points_surjective (𝟙 (yoneda.obj V))
        (EtaleAtlas.of_isIso _) p
      exact ⟨v, by simpa only [pointsMap_id] using hv⟩
    exact ⟨y, hy, v, hyp.symm⟩
  rw [← scheme_denseOpen_dimension_eq (yoneda.preimage (ρ.a ≫ q)) W hW]
  -- A chain of proper generalizations in `W` maps to one in `|M|`, which lifts along `V → |M|`.
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
  refine iSup_le fun w => ?_
  obtain ⟨v, hv⟩ : f (W.ι w) ∈ Set.range g := w.2
  have hmono : StrictMono (fun w : W.toScheme => f (W.ι w)) := fun x y hxy =>
    decentEtale_points_strictMono hDecent ρ.a ρ.isEtaleAtlas.etale
      (lt_of_le_not_ge (W.ι.isOpenEmbedding.isInducing.specializes_iff.mpr hxy.le)
        fun h => hxy.not_ge (W.ι.isOpenEmbedding.isInducing.specializes_iff.mp h))
  have hle : Order.coheight w ≤ Order.coheight v := by
    refine (Order.coheight_le_coheight_apply_of_strictMono _ hmono w).trans ?_
    show Order.coheight (f (W.ι w)) ≤ _
    rw [← hv]
    exact (decentEtale_points_generalizing M hDecent V j hEtale).coheight_apply_le_coheight
      hgCont v
  exact (WithBot.coe_le_coe.mpr hle).trans (TauCeti.coheight_le_topologicalKrullDim v)

/-- A dense open chart of a locally finite type decent algebraic space has the dimension of an
étale presentation of that space. -/
theorem denseOpenScheme_dimension_eq_etalePresentation {k : Type u} [Field k]
    {M : AlgSpace.{u}} {V : Scheme.{u}}
    (q : M.obj ⟶ yoneda.obj (Spec (CommRingCat.of k)))
    (hFT : HoldsViaSome @LocallyOfFiniteType q)
    (hDecent : decentAlgebraicSpace M)
    (j : yoneda.obj V ⟶ M.obj) (hOpen : (@IsOpenImmersion).presheaf j)
    (hDense : DenseRange (Points.map j)) :
    ∃ π : EtalePresentation M.obj, topologicalKrullDim V = topologicalKrullDim π.U := by
  obtain ⟨U, a, ha⟩ := M.property.exists_etaleAtlas
  let π : EtalePresentation M.obj := ⟨U, a, ha⟩
  refine ⟨π, le_antisymm ?_ ?_⟩
  · exact denseOpenScheme_dimension_le_etalePresentation q hFT hDecent j hOpen hDense π
  · exact etalePresentation_dimension_le_denseOpenScheme q hFT hDecent j hOpen hDense π

/-- A decent algebraic space and any of its étale presentations have the same topological
Krull dimension. -/
theorem etalePresentation_dimension_eq_points_of_decentAlgebraicSpace
    {M : AlgSpace.{u}} (hDecent : decentAlgebraicSpace M)
    (π : EtalePresentation M.obj) :
    topologicalKrullDim π.U = topologicalKrullDim (Points M.obj) := by
  exact le_antisymm
    (etalePresentation_dimension_le_points_of_decentAlgebraicSpace hDecent π)
    (points_dimension_le_etalePresentation_of_decentAlgebraicSpace hDecent π)

end HodgeAtoms.Stack
