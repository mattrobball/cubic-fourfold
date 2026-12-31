module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
public import StacksFrontier.AlgebraicGeometry.CartierAffineLocalConverse.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- **The kernel of a marking of a pointed prestable family of schemes is an effective Cartier
divisor.** The marking is a section of the prestable (hence separated) structure morphism lying in
its smooth locus, smooth of relative dimension one there, so TauCeti's section lemma applies;
the resulting local equations convert to Stacks' regularity criterion (Tag 01WS). -/
@[blueprint "def.stack_layer.users.concepts.pointed_prestable_marking_is_effective_cartier"]
theorem pointedPrestableMarking_isEffectiveCartier
    {S : Scheme.{u}} {n : ℕ} (P : PointedPrestableFamily S n) (i : Fin n) :
    Stacks.Divisors.IsEffectiveCartierDivisor (P.marking i).ker := by
  have hpre : PrestableFamily P.toBase := P.prestableFamily
  have hclosed : IsClosedImmersion (P.marking i) :=
    (P.marking i).isClosedImmersion_of_comp_eq_id (P.marking_comp_toBase i)
  have hTC : (P.marking i).ker.IsEffectiveCartier :=
    Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id (P.marking i)
      (P.marking_comp_toBase i) P.toBase.smoothLocus
      (P.range_marking_subset_smoothLocus i)
  refine (Stacks.CartierAffineLocalConverse.isEffectiveCartierDivisor_iff_isRegular _).2
    fun x _ => ?_
  obtain ⟨V, hx, f, hreg, hspan⟩ :=
    (Scheme.IdealSheafData.isEffectiveCartier_iff _).mp hTC x
  exact ⟨V, hx, f, ⟨hreg, fun a b hab => hreg.isLeftRegular (by simpa [mul_comm] using hab)⟩,
    hspan⟩

end HodgeAtoms.Stack
