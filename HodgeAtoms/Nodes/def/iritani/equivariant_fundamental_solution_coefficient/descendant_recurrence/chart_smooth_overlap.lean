module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.fppf_cover_of_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chart_reduced_presentation
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_swap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces

/-- The two maps from an étale presentation of the chart overlap are smooth. -/
theorem chart_smooth_overlap
    (Y Q : StackOver (Spec (CommRingCat.of ℂ))) (k : StackInGroupoids.Hom Y.X Q.X)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) k)
    (V : IntegralClosedSubstack Y)
    (C : Set (dmFiniteTypeProperStacks.points Q.X))
    (hV : ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      V.W.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ stackPointsMap k ⁻¹' C)
    (U : Scheme.{0}) [IsIntegral U] (u : StackInGroupoids.Hom (schemeStack U) V.W.toStack)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u) :
    let j := (u.vcomp (V.W.inclusionOver Y).left).vcomp k
    ∃ (R : SpaceRep j j) (π : EtalePresentation R.space),
      Smooth (yoneda.preimage (π.a ≫ R.toSource)) ∧ Smooth (yoneda.preimage (π.a ≫ R.toBase)) := by
  intro j
  obtain ⟨R, π, hπ⟩ := chart_reduced_presentation Y Q k hs V C hV U u hu U u
  refine ⟨R, π, ?_, hπ⟩
  obtain ⟨σ, hσ⟩ := holdsViaSome_toBase_of_spaceRep_iso
    (P := @Smooth) (R := R) (R' := R.swap) ⟨π, hπ⟩
  have h : HoldsViaSome @Smooth R.toSource := by
    refine ⟨⟨σ.U, σ.a ≫ eqToHom R.swap_space, σ.isEtaleAtlas.comp_iso
      (eqToIso R.swap_space)⟩, ?_⟩
    rw [R.swap_toBase, ← Category.assoc] at hσ
    exact hσ
  exact (holdsViaSome_iff_holdsViaEvery (P := @Smooth) (.inl rfl)
    R.isAlgebraicSpace R.toSource).mp h π

end HodgeAtoms.Stack
