module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Localizing the base at any point preserves reducedness of the source.
The proof uses TauCeti's flatness of the local-spectrum map and Mathlib's
stability of surjectivity on stalks under base change. -/
@[blueprint "reduced_pullback_stalk_spectrum"]
theorem isReduced_pullback_fromSpecStalk {X Y : Scheme.{u}} [IsReduced X]
    (f : X ⟶ Y) (y : Y) :
    IsReduced (Limits.pullback f (Y.fromSpecStalk y)) := by
  let p := Limits.pullback.fst f (Y.fromSpecStalk y)
  haveI : Flat p := inferInstanceAs (Flat (Limits.pullback.fst f (Y.fromSpecStalk y)))
  haveI : SurjectiveOnStalks (Y.fromSpecStalk y) :=
    ⟨fun z => (ConcreteCategory.bijective_of_isIso
      ((Y.fromSpecStalk y).stalkMap z)).2⟩
  haveI : SurjectiveOnStalks p :=
    inferInstanceAs (SurjectiveOnStalks (Limits.pullback.fst f (Y.fromSpecStalk y)))
  refine @isReduced_of_isReduced_stalk _ fun z => ?_
  letI : Algebra (X.presheaf.stalk (p z)) ((Limits.pullback f (Y.fromSpecStalk y)).presheaf.stalk z) :=
    (p.stalkMap z).hom.toAlgebra
  haveI : Module.Flat (X.presheaf.stalk (p z))
      ((Limits.pullback f (Y.fromSpecStalk y)).presheaf.stalk z) := Flat.stalkMap p z
  haveI : IsLocalHom (algebraMap (X.presheaf.stalk (p z))
      ((Limits.pullback f (Y.fromSpecStalk y)).presheaf.stalk z)) :=
    inferInstanceAs (IsLocalHom (p.stalkMap z).hom)
  haveI := Module.FaithfullyFlat.of_flat_of_isLocalHom
    (A := X.presheaf.stalk (p z))
    (B := (Limits.pullback f (Y.fromSpecStalk y)).presheaf.stalk z)
  haveI : IsIso (p.stalkMap z) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨FaithfulSMul.algebraMap_injective _ _, p.stalkMap_surjective z⟩
  let e := (asIso (p.stalkMap z)).commRingCatIsoToRingEquiv
  exact isReduced_of_injective e.symm.toRingHom e.symm.injective

end HodgeAtoms
