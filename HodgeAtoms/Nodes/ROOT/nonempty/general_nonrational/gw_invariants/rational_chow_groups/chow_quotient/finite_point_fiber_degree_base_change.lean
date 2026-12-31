module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api.finitePointFiberDegree_eq_choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree_base_change_rep
import Hironaka.Scheme.Smooth.ExceptionalBaseChange

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A nonzero finite point fibre degree is invariant under extending its field-valued point to a
scheme that is itself the spectrum of a field. -/
@[blueprint "finite_point_fiber_degree_base_change"]
theorem finitePointFiberDegree_baseChange
    {F : Type u} [Field F]
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    {L : Scheme.{u}} {K : Type u} [Field K]
    (e : L ≅ Spec (CommRingCat.of K))
    (s : L ⟶ Spec (CommRingCat.of F))
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X)
    (hne : finitePointFiberDegree p r ≠ 0) :
    finitePointFiberDegree p r =
      finitePointFiberDegree p ((HodgeAtoms.schemeStackMap (e.inv ≫ s)).vcomp r) := by
  classical
  let φ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of F) := e.inv ≫ s
  let t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K))) X :=
    (HodgeAtoms.schemeStackMap φ).vcomp r
  obtain ⟨R, T, eT, hg, hT⟩ := exists_nonempty_finite_fiber_of_ne_zero p r hne
  let hrep : ∃ (R : SpaceRep p r) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) := ⟨R, T, eT, hg⟩
  let R₁ : SpaceRep p r := hrep.choose
  let T₁ : Scheme.{u} := hrep.choose_spec.choose
  let e₁ : yoneda.obj T₁ ≅ R₁.space := hrep.choose_spec.choose_spec.choose
  let g₁ : T₁ ⟶ Spec (CommRingCat.of F) := yoneda.preimage (e₁.hom ≫ R₁.toBase)
  have hg₁ : IsFinite g₁ := hrep.choose_spec.choose_spec.choose_spec
  have hflat₁ : Flat g₁ := AlgebraicGeometry.flat_of_field g₁
  have hrec : finitePointFiberDegree p r = g₁.finrank (IsLocalRing.closedPoint F) := by
    unfold finitePointFiberDegree
    rw [dite_eq_left hrep]
  have hpre : finitePointFiberDegree p t =
      (CategoryTheory.Limits.pullback.snd g₁ φ).finrank (IsLocalRing.closedPoint K) := by
    obtain ⟨R', e', hfin', heq'⟩ :=
      finitePointFiberDegree_baseChange_rep p φ r R₁ T₁ e₁ hg₁
    have hdeg : finitePointFiberDegree p ((HodgeAtoms.schemeStackMap φ).vcomp r) =
        (yoneda.preimage (e'.hom ≫ R'.toBase)).finrank (IsLocalRing.closedPoint K) :=
      finitePointFiberDegree_eq_of_finiteSpaceRep p _ R' _ e' hfin'
    rw [heq'] at hdeg
    exact hdeg
  have hrank : (CategoryTheory.Limits.pullback.snd g₁ φ).finrank (IsLocalRing.closedPoint K) =
      g₁.finrank (IsLocalRing.closedPoint F) := by
    have hpt : φ (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint F := by
      apply Subsingleton.elim
    rw [Scheme.Hom.finrank_pullback_snd g₁ φ (IsLocalRing.closedPoint K), hpt]
  calc
    finitePointFiberDegree p r = g₁.finrank (IsLocalRing.closedPoint F) := hrec
    _ = (CategoryTheory.Limits.pullback.snd g₁ φ).finrank
        (IsLocalRing.closedPoint K) := hrank.symm
    _ = finitePointFiberDegree p t := hpre.symm
    _ = finitePointFiberDegree p ((HodgeAtoms.schemeStackMap (e.inv ≫ s)).vcomp r) := by
      rfl

end HodgeAtoms.Stack
