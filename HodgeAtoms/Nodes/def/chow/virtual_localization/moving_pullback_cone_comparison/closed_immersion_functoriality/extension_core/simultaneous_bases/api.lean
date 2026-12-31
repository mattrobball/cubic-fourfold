module
import HodgeAtoms.Nodes.def.chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.simultaneous_bases
import all HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.simultaneous_bases
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pull_embedding
public import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.def.chow.transverse_gysin.open_part
import HodgeAtoms.Nodes.def.chow.stack_points_scheme
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_cover
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.pair_base.api
public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
/-- Above a point of the closed substack, both bundles admit bases over every
refinement of one neighbourhood of the given point in the ambient chart. -/
theorem coneSpecialization_basisNeighborhood {X F S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : F.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {w : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (hw : IsClosedImmersion w) (e : w ≫ p ≅ q ≫ 𝟙 S.toSchPseudofunctor)
    (B : StackFiniteLocallyFreeModule X) (U : StackFiniteLocallyFreeModule F)
    (C : RelativeConeEmbeddingChart p) (x : C.U) (η : StackPoints F)
    (hx : StackPoints.ofScheme C.toSource x = stackPointsMap w η) :
    ∃ V : C.U.Opens, x ∈ V ∧ ∃ n l : ℕ,
      ∀ {a : X.toSchPseudofunctor.CoGrothendieck} {b : F.toSchPseudofunctor.CoGrothendieck}
        (t : a ⟶ C.point) (_ : (map w).obj b ⟶ a),
        Set.range t.base ⊆ (V : Set C.U) →
        Nonempty (Module.Basis (Fin n) Γ(a.base, ⊤) (B.carrier.val.obj (op a))) ∧
        Nonempty (Module.Basis (Fin l) Γ(b.base, ⊤) (U.carrier.val.obj (op b))) := by
  obtain ⟨Z,j,hj,i,hi,hc,ov,sq,hh,_,cart,ht⟩ := coneSpecialization_pullEmbedding hw e C
  have hp := mem_range_stackPointsMap_of_isTwoCartesian cart η _
    (hx.symm.trans (stackPointsMap_ofScheme_id C.toSource x).symm)
  rw [range_stackPointsMap_schemeStackMap] at hp
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := hp
  have iz : i z = x := (isHomeomorph_stackPointsOfScheme_id C.U).bijective.injective hz
  obtain ⟨V,hV,n,hB⟩ := coneSpecialization_localAffineBasis B C.point x
  obtain ⟨T,hT,l,hU⟩ := coneSpecialization_localAffineBasis U (schemePointObject j) z
  obtain ⟨D,hD,hd⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp T.isOpen
  have mem : x ∈ D := by rw [← iz]; change z ∈ i ⁻¹' D; rw [hd]; exact hT
  refine ⟨V ⊓ ⟨D,hD⟩,⟨hV,mem⟩,n,l,?_⟩
  intro a b t φ hr
  obtain ⟨s,hs,-⟩ := (terminal_arrow_iff sq.pointMap).mp ht b (φ ≫ t)
  have eq : s.base ≫ i = φ.base ≫ t.base := by
    have he := congrArg Pseudofunctor.CoGrothendieck.Hom.base hs
    change s.base ≫ sq.pointMap.base = _ at he
    rw [sq.pointMap_base, hh] at he
    exact he
  refine ⟨hB t (fun _ h => (hr h).1), hU s ?_⟩
  rw [← hd]
  rintro _ ⟨b',rfl⟩
  exact (hr ⟨φ.base b', (congrArg (fun f : b.base ⟶ C.U => f b') eq).symm⟩).2
end HodgeAtoms.Stack
