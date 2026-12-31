module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A scheme of finite type (quasi-compact and locally of finite type) over a Noetherian base
has finitely many irreducible components: it is Noetherian. -/
@[blueprint "dm_scheme_finite_type_finite_components"]
theorem scheme_finite_type_finite_components
    {B : Scheme.{u}} [IsNoetherian B] {S : Scheme.{u}} (q : S ⟶ B)
    (hFT : LocallyOfFiniteType q) (hQC : QuasiCompact q) :
    (irreducibleComponents S).Finite := by
  haveI : LocallyOfFiniteType q := hFT
  haveI : QuasiCompact q := hQC
  haveI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian q
  haveI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace q
  haveI : IsNoetherian S := AlgebraicGeometry.IsNoetherian.mk
  exact finite_irreducibleComponents_of_isNoetherian

end HodgeAtoms.Stack
