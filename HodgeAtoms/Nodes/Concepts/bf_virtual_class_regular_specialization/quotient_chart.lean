module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.two_yoneda_schemeStack

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- On an affine test the pullback of a closed substack is represented
by the spectrum of a quotient, with the quotient map as projection. -/
theorem regularSpecialization_quotientChart {B : Scheme.{0}} {X : StackOver B}
    (L : ClosedSubstack X.X) {R : Type} [CommRing R]
    (u : StackInGroupoids.Hom (schemeStack (Spec (.of R))) X.X) :
    ∃ (I : Ideal R) (s : StackInGroupoids.Hom (schemeStack (Spec (.of (R ⧸ I)))) L.toStack),
      IsTwoCartesian s (schemeStackMap (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))))
        (L.inclusionOver X).left u := by
  obtain ⟨Y, i, j, hi, sq⟩ := exists_scheme_closed_chart (L.inclusionOver X).left L.isClosedImmersion u
  obtain ⟨I, e, he⟩ := AlgebraicGeometry.IsClosedImmersion.Spec_iff.mp hi
  let k := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let S := Spec (.of R)
  have hk : e.inv ≫ i = k ≫ 𝟙 S := by rw [he, Iso.inv_hom_id_assoc, Category.comp_id]
  have h : IsPullback e.inv k i (𝟙 S) := IsPullback.of_horiz_isIso ⟨hk⟩
  have hp := isTwoCartesian_paste_left sq (schemePullbackIsTwoCartesian h) rfl rfl
  let t : (schemeStack S).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := u
  have ht : @Iso _ Pseudofunctor.StrongTrans.homCategory ((schemeStackMap (𝟙 S)).vcomp u) t :=
    strongTrans_iso_of_schemeStack_id _ _ (eqToIso (by
      change (t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S ≫ 𝟙 S⟩⟩ =
        (t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩
      rw [Category.id_comp]))
  exact ⟨I, (schemeStackMap e.inv).vcomp j, isTwoCartesian_of_iso_bottom ht hp⟩

end HodgeAtoms.Stack
