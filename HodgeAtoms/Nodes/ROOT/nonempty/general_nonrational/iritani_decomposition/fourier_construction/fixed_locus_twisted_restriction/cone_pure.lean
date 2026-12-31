module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_pure_dim
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_atlas_dimension
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_scheme_smooth_pure_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.fibre_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_smooth_collision
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart

public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- A constant pointwise dimension on a DM stack over a field gives pure
relative dimension for its structure map, as needed for cone products. -/
theorem bigJFixed_cone_pure {K : Type} [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
    (d : ℕ) (hd : ∀ x : GeometricPoint X.X, HasDimensionAt X x d) :
    IsPureRelativeDimensionDMStacks X.toBase d := by
  obtain ⟨U,p,hp,hs⟩ := hX.1.exists_etale_atlas
  let σ : U ⟶ Spec (CommRingCat.of K) := yoneda.preimage (homOfStrongTrans (p.vcomp X.toBase))
  have eq : p.vcomp X.toBase = schemeStackMap σ :=
    delta_flat_strongTrans_eq_schemeStackMap _
  let q : StackOver.Hom ⟨schemeStack U, schemeStackMap σ⟩ X := Over.homMk p eq
  have lft : LocallyOfFiniteType σ := by
    have h := IntegralSubstack.chart_locallyOfFiniteType X hX.2.2 U p hp
    have e : X.str ((p.app ⟨op U⟩).toFunctor.obj
        (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) = σ := by
      exact congrArg (fun f : ULift.{1} (Discrete (U ⟶ Spec (CommRingCat.of K))) => f.down.as)
        ((congrArg (fun g => (g.app ⟨op U⟩).toFunctor.obj
          (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) eq).trans (schemeStackMap_app_id σ))
    rwa [e] at h
  let _ : U.Over (Spec (CommRingCat.of K)) := ⟨σ⟩
  let _ : LocallyOfFiniteType (U ↘ Spec (CommRingCat.of K)) := lft
  have hpure : TauCeti.IsPureDimensional d U := by
    apply isPureDimensional_of_forall_topologicalKrullDimAt_eq (k := K)
    intro u
    obtain ⟨L,hL,hLc,t,ht⟩ := exists_spec_isAlgClosed U u
    let x : GeometricPoint X.X := { K := L, point := (schemeStackMap t).vcomp p }
    have a := topologicalKrullDimAt_eq_of_hasDimensionAt_etale_atlas X hX.1.isAlgebraicStack
      (Over.mk σ) q lft hp hs x (hd x) t
      ((p.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.mapIso (eqToIso (schemeStackMap_app_id t).symm))
    obtain ⟨n, hn, dn⟩ := a
    have ne : d = n := by exact_mod_cast dn
    subst n
    rw [tauCeti_topologicalKrullDimAt_eq_stacks, ← ht]
    exact hn
  refine isPureRelativeDimensionDMStacks_of_atlas X.toBase p hp hs d ?_ lft
  change PureRelativeDimension d σ
  rw [TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field σ]
  refine ⟨?_, hpure⟩
  rw [TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field σ,
    TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents U]
  refine iSup_le fun C => ?_
  rw [TauCeti.isPureDimensional_iff.mp hpure C.val C.property]

end HodgeAtoms
