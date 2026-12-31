module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Normalization.Normal
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffineQuasiFinite
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeNormal

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The relative normalization of an immersion from a normal integral scheme locally of
finite type over a field: it is integral and normal, the projection from the normalization
is finite, and the map into the normalization is an open immersion with dense image. -/
theorem normalization_immersion_props {k : Type u} [Field k] {T P : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of k)) [IsIntegral T]
    [TauCeti.AlgebraicGeometry.IsNormalScheme T] [LocallyOfFiniteType t] [QuasiCompact t]
    (p : P ⟶ Spec (CommRingCat.of k)) [IsSeparated p] [LocallyOfFiniteType p]
    [QuasiCompact p]
    (f : T ⟶ P) [IsImmersion f] [QuasiCompact f] [QuasiSeparated f] (hf : f ≫ p = t) :
    IsIntegral f.normalization ∧ TauCeti.AlgebraicGeometry.IsNormalScheme f.normalization ∧
      IsFinite f.fromNormalization ∧ IsOpenImmersion f.toNormalization ∧
      DenseRange f.toNormalization := by
  have _ := hf
  have hTnorm : Stacks.AlgebraicGeometry.IsNormal T :=
    ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩
  have hloc : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
  have : Stacks.AlgebraicGeometry.IsNormal T := hTnorm
  have hNnorm : Stacks.AlgebraicGeometry.IsNormal f.normalization :=
    Stacks.AlgebraicGeometry.isNormal_normalization f
      (fun U hU ↦
        Stacks.AlgebraicGeometry.finite_irreducibleComponents_of_locallyOfFiniteType k t U hU)
  have hnorm : TauCeti.AlgebraicGeometry.IsNormalScheme f.normalization :=
    TauCeti.AlgebraicGeometry.isNormalScheme_iff_forall_stalk.mpr fun x ↦
      ⟨hNnorm.stalk_isDomain x, hNnorm.stalk_normal x⟩
  refine ⟨inferInstance, hnorm, ?_, ?_, Scheme.Hom.denseRange _⟩
  · exact Stacks.AlgebraicGeometry.isFinite_fromNormalization_of_locallyOfFiniteType f
      (Stacks.AlgebraicGeometry.isNagataScheme_of_locallyOfFiniteType_over_field k p)
  · exact
      (Stacks.AlgebraicGeometry.isOpenImmersion_toNormalization_and_isIntegralHom_fromNormalization
        f).1

end HodgeAtoms
