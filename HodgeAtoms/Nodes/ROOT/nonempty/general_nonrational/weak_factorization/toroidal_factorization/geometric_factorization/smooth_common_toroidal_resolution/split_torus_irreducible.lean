module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

/-- A split torus over `ℂ` of finite rank is geometrically irreducible. -/
@[blueprint "split_torus_geometrically_irreducible"]
theorem splitTorus_geometricallyIrreducible (ι : Type) [Finite ι] :
    GeometricallyIrreducible (Grp.X (TauCeti.SplitTorus.groupScheme ℂ ι)).hom := by
  show GeometricallyIrreducible (TauCeti.DiagonalizableGroup.groupScheme ℂ _).X.hom
  rw [TauCeti.DiagonalizableGroup.groupScheme_def]
  refine (TauCeti.morphismProperty_hopfSpec_obj_X_hom_iff ℂ
    (P := @GeometricallyIrreducible) _).mpr ?_
  rw [GeometricallyIrreducible.eq_geometrically]
  rw [geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  change IrreducibleSpace (Limits.pullback (C := Scheme) (Spec.map (CommRingCat.ofHom
    (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative (ι →₀ ℤ))))))
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ K))))
  have hdom : IsDomain (MonoidAlgebra K (Multiplicative (ι →₀ ℤ))) :=
    NoZeroDivisors.to_isDomain _
  have e : MonoidAlgebra ℂ (Multiplicative (ι →₀ ℤ)) ⊗[ℂ] K ≃ₐ[ℂ]
      MonoidAlgebra K (Multiplicative (ι →₀ ℤ)) :=
    (Algebra.TensorProduct.comm ℂ _ K).trans
      ((MonoidAlgebra.scalarTensorEquiv (R := ℂ) (A := K)).restrictScalars ℂ)
  have : IsDomain (MonoidAlgebra ℂ (Multiplicative (ι →₀ ℤ)) ⊗[ℂ] K) :=
    e.toMulEquiv.isDomain
  have h := (Scheme.homeoOfIso
    (pullbackSpecIso ℂ (MonoidAlgebra ℂ (Multiplicative (ι →₀ ℤ))) K)).symm
  exact h.surjective.irreducibleSpace h.continuous

end HodgeAtoms
