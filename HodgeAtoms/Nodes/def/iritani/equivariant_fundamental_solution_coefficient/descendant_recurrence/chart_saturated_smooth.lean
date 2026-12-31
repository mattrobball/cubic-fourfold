module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.fppf_cover_of_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chart_saturated_lift
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_translate
import HodgeAtoms.Nodes.Concepts.torus_fixed_colimit_noetherian_chart.source_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces

/-- Over a reduced test mapping into the saturated substack, the restriction
of the smooth map has a smooth presentation. -/
theorem chart_saturated_smooth
    (Y Q : StackOver (Spec (CommRingCat.of ℂ))) (k : StackInGroupoids.Hom Y.X Q.X)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) k)
    (V : IntegralClosedSubstack Y)
    (C : Set (dmFiniteTypeProperStacks.points Q.X))
    (hV : ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      V.W.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ stackPointsMap k ⁻¹' C)
    (B : Scheme.{0}) [IsReduced B] (b : StackInGroupoids.Hom (schemeStack B) V.W.toStack) :
    let i := (V.W.inclusionOver Y).left
    ∃ R : SpaceRep (i.vcomp k) ((b.vcomp i).vcomp k), HoldsViaSome @Smooth R.toBase := by
  intro i
  let t := (b.vcomp i).vcomp k
  obtain ⟨R, π, hπ⟩ := hs.2.2 B t
  let d := R.objOf (yonedaEquiv π.a)
  have : Smooth (yoneda.preimage (π.a ≫ R.toBase)) := hπ
  have : IsReduced π.U := isReduced_of_smooth (yoneda.preimage (π.a ≫ R.toBase))
  have hd : V.W.objects.prop ⟨op π.U⟩ d.fst := by
    apply saturated_mem_of_arrow (Y := Y.X) (Q := Q.X) k V.W C hV
      (W := π.U) ((b.app ⟨op π.U⟩).toFunctor.obj d.snd) d.fst
    exact (Pseudofunctor.CoGrothendieck.ι Q.X.toSchPseudofunctor π.U).map d.iso.hom
  obtain ⟨S, -⟩ := spaceRep_vcomp_of_representable i k t (V.W.inclusionOver_finite Y) R
  have hff : ∀ c : Scheme.{0}ᵒᵖ, (i.app ⟨c⟩).toFunctor.Full ∧
      (i.app ⟨c⟩).toFunctor.Faithful := fun c =>
    ⟨(closedSubstack_inclusionOver_fullyFaithful Y V.W c).full,
      (closedSubstack_inclusionOver_fullyFaithful Y V.W c).faithful⟩
  obtain ⟨R', e, he⟩ := SpaceRep.exists_of_sourceEmbedding
    (A₁ := V.W.toStack) (A₂ := Y.X) (B := Q.X) (f₂ := k) i hff
    (Pseudofunctor.StrongTrans.Modification.id _) (t := t)
    (fun c a => ⟨⟨a.fst, chart_saturated_lift V.W R π hd c a⟩, ⟨Iso.refl _⟩⟩) S
  obtain ⟨σ, hσ⟩ := holdsViaSome_toBase_of_spaceRep_iso
    (P := @Smooth) (R := R) (R' := R') ⟨π, hπ⟩
  refine ⟨S, ⟨σ.U, σ.a ≫ e.hom, σ.isEtaleAtlas.comp_iso e⟩, ?_⟩
  rw [he, ← Category.assoc] at hσ
  exact hσ

end HodgeAtoms.Stack
