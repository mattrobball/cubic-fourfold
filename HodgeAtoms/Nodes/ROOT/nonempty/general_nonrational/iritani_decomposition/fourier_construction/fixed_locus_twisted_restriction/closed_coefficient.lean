module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.closed_components
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.fund_push_decomposition
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_unique_component_length_one
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_immersion_points_map_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.collapse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.is_representable_with_postcomp_of_equivalence_data

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- The generic lengths defining fundamental cycles are unchanged by
viewing a component of a closed substack in the ambient stack. -/
theorem bigJFixed_closed_coefficient {K : Type} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (hX : IsSeparatedDMFiniteType X)
    (C : ClosedSubstack X.X) (hC : IsSeparatedDMFiniteType (C.toStackOver X))
    (hi : IsProperMorphismDMStacks hC hX (C.inclusionOver X)) (d : ℤ)
    (I : {Z : IntegralClosedSubstack (C.toStackOver X) //
      Z.dimension = WithBot.some (d.toNat : ℕ∞) ∧ 0 ≤ d})
    (V : {Z : IntegralClosedSubstack X // Z.dimension = WithBot.some (d.toNat : ℕ∞) ∧ 0 ≤ d})
    (h : ∀ T x, V.1.W.objects.prop T x ↔ ∃ hx : C.objects.prop T x, I.1.W.objects.prop T ⟨x,hx⟩)
    (e : StackOver.Hom (I.1.W.toStackOver (C.toStackOver X)) (V.1.W.toStackOver X))
    (he : e.left.IsFiberwiseEquiv)
    (iso : (e.left ≫ (V.1.W.inclusionOver X).left :
        I.1.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
        (I.1.W.inclusionOver (C.toStackOver X)).left ≫ (C.inclusionOver X).left) :
    (closedSubstackFundamentalCycle_existsUnique (C.toStackOver X) hC
      (ClosedSubstack.top _) d).exists.choose I =
    (closedSubstackFundamentalCycle_existsUnique X hX C d).exists.choose V := by
  let Y := C.toStackOver X
  let W := ClosedSubstack.top Y.X
  let i : StackInGroupoids.Hom I.1.W.toStack C.toStack := (I.1.W.inclusionOver Y).left
  let j : StackInGroupoids.Hom V.1.W.toStack X.X := (V.1.W.inclusionOver X).left
  let k : StackInGroupoids.Hom C.toStack X.X := (C.inclusionOver X).left
  let ee : StackInGroupoids.Hom I.1.W.toStack V.1.W.toStack := e.left
  have m := bigJFixed_closed_components hX C hC hi I.1 V.1 h
  have a := (closedSubstackFundamentalCycle_existsUnique Y hC W d).exists.choose_spec I
  have b := (closedSubstackFundamentalCycle_existsUnique X hX C d).exists.choose_spec V
  by_cases hm : I.1.W ≤ W ∧ ∀ J : IntegralClosedSubstack Y, J.W ≤ W → I.1.W ≤ J.W → J.W ≤ I.1.W
  · obtain ⟨⟨A,hA,p,hp,hs,u,hu,T,t,x,hg,ht⟩, coeff⟩ := a.1 hm
    let w := W.inclusionOver Y
    have hw : w.left.IsFiberwiseEquiv := by
      apply (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr
      intro S
      exact W.inclusion_isEquivalence_of_forall (by
        intro L z
        unfold W
        rw [ClosedSubstack.top_objects_prop]
        trivial) _
    obtain ⟨w', _, ⟨l⟩, ⟨r⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv w hw
    refine (coeff A hA p u hp hs ⟨hu,T,t,x,hg,ht⟩).trans ((b.1 (m.mp hm)).2 A hA
      (p.vcomp w.left) u (isRepresentableWith_postcomp_of_equivalenceData hp w.left w'.left r l)
      (isRepresentableWith_postcomp_of_equivalenceData hs w.left w'.left r l)
      ⟨hu,T,t.vcomp e.left,x,?_,?_⟩).symm
    · let _ := dmFiniteTypeProperStacks.pointsTopology I.1.W.toStack
      let _ := dmFiniteTypeProperStacks.pointsTopology V.1.W.toStack
      let _ := dmFiniteTypeProperStacks.pointsTopology X.X
      let _ := dmFiniteTypeProperStacks.pointsTopology C.toStack
      have hc : Continuous (stackPointsMap ee) := by
        apply (stackPointsMap_isEmbedding_of_isClosedImmersion j V.1.W.isClosedImmersion).isInducing.continuous_iff.mpr
        rw [stackPointsMap_comp_of_iso ee j (i.vcomp k) iso,
          ← stackPointsMap_comp_of_iso i k (i.vcomp k) (Iso.refl _)]
        exact (stackPointsMap_isEmbedding_of_isClosedImmersion k C.isClosedImmersion).continuous.comp
          (stackPointsMap_isEmbedding_of_isClosedImmersion i I.1.W.isClosedImmersion).continuous
      obtain ⟨g, _, ⟨inv⟩, _⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
      have sur : Function.Surjective (stackPointsMap ee) := by
        intro z
        refine ⟨stackPointsMap g.left z, ?_⟩
        exact congrFun ((stackPointsMap_comp_of_iso g.left e.left
          (Pseudofunctor.StrongTrans.id _) inv).trans (stackPointsMap_id _)) z
      have gen := hg.image hc
      rw [Set.image_univ, Set.range_eq_univ.mpr sur, closure_univ, stackPointsMap_pointOfScheme] at gen
      exact gen
    · have eq := congrFun (stackPointsMap_comp_of_iso ee j (i.vcomp k) iso)
        (dmFiniteTypeProperStacks.pointOfScheme I.1.W.toStack T t x)
      exact (stackPointsMap_pointOfScheme (t.vcomp ee) j x).symm.trans
        ((congrArg (stackPointsMap j) (stackPointsMap_pointOfScheme t ee x).symm).trans
          (eq.trans ((stackPointsMap_vcomp_apply i k _).trans
            ((congrArg (stackPointsMap k) ((stackPointsMap_pointOfScheme t i x).trans ht)).trans
              (stackPointsMap_pointOfScheme (p.vcomp w.left) k u)))))
  · exact (a.2 hm).trans (b.2 (mt m.mpr hm)).symm

end HodgeAtoms
