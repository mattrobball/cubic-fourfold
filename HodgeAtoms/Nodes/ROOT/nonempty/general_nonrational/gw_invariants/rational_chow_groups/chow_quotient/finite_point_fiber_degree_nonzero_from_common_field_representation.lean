module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_rep_descends_to_point
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A finite representation over a common field descends to a field-valued point. -/
@[blueprint "finite_point_fiber_degree_nonzero_from_common_field_representation"]
theorem finitePointFiberDegree_nonzero_from_common_field_representation
    {F : Type u} [Field F]
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    (hS : IsAlgebraicStack S) (hX : IsAlgebraicStack X)
    {L : Scheme.{u}} (hL : IsSpecOfField L)
    (s : L ⟶ Spec (CommRingCat.of F))
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X)
    (x : X.toSchPseudofunctor.obj ⟨op L⟩)
    (hcompare : Nonempty (((r.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s))) ≅ x))
    (hrep : ∃ (R : SpaceRep p (pointTrans X.toSchPseudofunctor L x))
      (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) ∧ Nonempty T) :
    finitePointFiberDegree p r ≠ 0 := by
  classical
  -- Descent supplies a finite representation over `r`.
  obtain ⟨R', T', e', hfin', hT'ne⟩ :=
    finiteRep_descends_to_point p hS hX hL s r x hcompare hrep
  have hcond : ∃ (R : SpaceRep p r) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) := ⟨R', T', e', hfin'⟩
  have hdeg : finitePointFiberDegree p r =
      (yoneda.preimage (hcond.choose_spec.choose_spec.choose.hom ≫ hcond.choose.toBase)).finrank
        (IsLocalRing.closedPoint F) := by
    unfold finitePointFiberDegree
    rw [dite_eq_left hcond]
  rw [hdeg]
  haveI : IsFinite (yoneda.preimage
      (hcond.choose_spec.choose_spec.choose.hom ≫ hcond.choose.toBase)) :=
    hcond.choose_spec.choose_spec.choose_spec
  -- The representing space of the chosen representation is nonempty over `T'`:
  -- the identity point of the descended representation transports along the isomorphism
  -- of the two representations over the base point.
  obtain ⟨eiso⟩ := space_representation_iso_over_base R' hcond.choose
  -- The identity point of the descended representation, transported along the isomorphism
  -- of the two representations over the base point.
  have hy' : Nonempty (R'.space.obj (op T')) := ⟨e'.hom.app (op T') (𝟙 T')⟩
  obtain ⟨y'⟩ := hy'
  have hpoint : Nonempty (hcond.choose.space.obj (op T')) :=
    ⟨eiso.hom.app (op T') y'⟩
  -- Hence the chosen representing scheme is nonempty, and its structure map to `Spec F`
  -- has positive rank at the closed point.
  obtain ⟨y⟩ := hpoint
  obtain ⟨x0⟩ := hT'ne
  have hTne : Nonempty (hcond.choose_spec.choose) :=
    ⟨((hcond.choose_spec.choose_spec.choose.inv.app (op T') y).op.unop) x0⟩
  -- The rank at the closed point is the dimension of the global sections, which is positive
  -- since the representing scheme is nonempty.
  set gc := yoneda.preimage (hcond.choose_spec.choose_spec.choose.hom ≫ hcond.choose.toBase)
    with hgc
  letI : Algebra F Γ(hcond.choose_spec.choose, ⊤) :=
    ((Scheme.ΓSpecIso (.of F)).inv ≫ gc.appTop).hom.toAlgebra
  haveI : IsAffine (hcond.choose_spec.choose) := isAffine_of_isAffineHom gc
  obtain ⟨t0⟩ := hTne
  haveI : Nontrivial Γ(hcond.choose_spec.choose, ⊤) := by
    refine nontrivial_of_ne (1 : Γ(hcond.choose_spec.choose, ⊤))
      (0 : Γ(hcond.choose_spec.choose, ⊤)) ?_
    intro h10
    have hempty : IsEmpty (PrimeSpectrum Γ(hcond.choose_spec.choose, ⊤)) :=
      PrimeSpectrum.isEmpty_iff_subsingleton.mpr ⟨fun a b =>
        (by rw [← one_mul a, h10, zero_mul] :
          a = (0 : Γ(hcond.choose_spec.choose, ⊤))).trans
          (by rw [← one_mul b, h10, zero_mul])⟩
    exact hempty.false (hcond.choose_spec.choose.isoSpec.hom t0)
  rw [Scheme.Hom.finrank_eq_finrank_of_field gc rfl (IsLocalRing.closedPoint F)]
  have hfin : Module.Finite F Γ(hcond.choose_spec.choose, ⊤) := gc.moduleFinite_appTop rfl
  exact ne_of_gt Module.finrank_pos

end HodgeAtoms.Stack
