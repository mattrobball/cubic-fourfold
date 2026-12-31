module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api.finitePointFiberDegree_eq_choice
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A nonempty finite scheme representation of a fibre over a field-valued
point has nonzero finite point fibre degree: the degree is the finrank of
the representing scheme at the closed point, which is the dimension of its
global sections over the field, positive since the scheme is nonempty and
its ring of global sections is nontrivial. Step of
`stack_flat_proper_generic_fibre_finite`. -/
@[blueprint "finite_point_fiber_degree_ne_zero_of_nonempty_rep"]
theorem finitePointFiberDegree_ne_zero_of_nonempty_rep {F : Type u} [Field F]
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X)
    (R : SpaceRep p t) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space)
    (hfin : IsFinite (yoneda.preimage (e.hom ≫ R.toBase))) (hT : Nonempty T) :
    finitePointFiberDegree p t ≠ 0 := by
  rw [finitePointFiberDegree_eq_of_finiteSpaceRep p t R T e hfin]
  set gc := yoneda.preimage (e.hom ≫ R.toBase) with hgc
  haveI : IsFinite gc := hfin
  letI : Algebra F Γ(T, ⊤) :=
    ((Scheme.ΓSpecIso (.of F)).inv ≫ gc.appTop).hom.toAlgebra
  haveI : IsAffine T := isAffine_of_isAffineHom gc
  haveI : Nontrivial Γ(T, ⊤) := by
    refine nontrivial_of_ne (1 : Γ(T, ⊤)) (0 : Γ(T, ⊤)) ?_
    intro h10
    have hempty : IsEmpty (PrimeSpectrum Γ(T, ⊤)) :=
      PrimeSpectrum.isEmpty_iff_subsingleton.mpr ⟨fun a b =>
        (by rw [← one_mul a, h10, zero_mul] :
          a = (0 : Γ(T, ⊤))).trans
          (by rw [← one_mul b, h10, zero_mul])⟩
    obtain ⟨t0⟩ := hT
    exact hempty.false (T.isoSpec.hom t0)
  rw [Scheme.Hom.finrank_eq_finrank_of_field gc rfl (IsLocalRing.closedPoint F)]
  haveI : Module.Finite F Γ(T, ⊤) := gc.moduleFinite_appTop rfl
  exact ne_of_gt Module.finrank_pos

end HodgeAtoms.Stack
