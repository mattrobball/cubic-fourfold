module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_comparison
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Smooth
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec

/-!
# The multiplicative group over a field of characteristic zero
-/

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.DiagonalizableGroup
open scoped TensorProduct

namespace HodgeAtoms

/-- The rank-one split torus over a field is geometrically irreducible. -/
private theorem geometricallyIrreducible_rankOneTorus (K : Type) [Field K] :
    GeometricallyIrreducible (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))).hom := by
  change GeometricallyIrreducible (TauCeti.DiagonalizableGroup.groupScheme K _).X.hom
  rw [TauCeti.DiagonalizableGroup.groupScheme_def]
  refine (TauCeti.morphismProperty_hopfSpec_obj_X_hom_iff K
    (P := @GeometricallyIrreducible) _).mpr ?_
  rw [GeometricallyIrreducible.eq_geometrically]
  rw [geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro L _ _
  change IrreducibleSpace (Limits.pullback (C := Scheme) (Spec.map (CommRingCat.ofHom
    (algebraMap K (MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ))))))
    (Spec.map (CommRingCat.ofHom (algebraMap K L))))
  have hdom : IsDomain (MonoidAlgebra L (Multiplicative (Fin 1 →₀ ℤ))) :=
    NoZeroDivisors.to_isDomain _
  have e : MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ)) ⊗[K] L ≃ₐ[K]
      MonoidAlgebra L (Multiplicative (Fin 1 →₀ ℤ)) :=
    (Algebra.TensorProduct.comm K _ L).trans
      ((MonoidAlgebra.scalarTensorEquiv (R := K) (A := L)).restrictScalars K)
  have : IsDomain (MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ)) ⊗[K] L) :=
    e.toMulEquiv.isDomain
  have h := (Scheme.homeoOfIso
    (pullbackSpecIso K (MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ))) L)).symm
  exact h.surjective.irreducibleSpace h.continuous

local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))

/-- The multiplicative group over a field of characteristic zero is smooth and geometrically
irreducible. -/
theorem smooth_and_geometricallyIrreducible_gm (K : Type) [Field K] [CharZero K] :
    Smooth (Grp.X (multiplicativeGroupScheme K)).hom ∧
      GeometricallyIrreducible (Grp.X (multiplicativeGroupScheme K)).hom := by
  let g := TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁
  have h1 : Smooth (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))).hom :=
    (TauCeti.DiagonalizableGroup.smooth_groupScheme_iff K 1 _).mpr fun g hg => by simpa using hg
  have h2 := geometricallyIrreducible_rankOneTorus K
  have hiso : IsIso g := isIso_gmToSplit K
  have h3 : IsIso ((Grp.forget (Over (Spec (CommRingCat.of K)))).map g) := inferInstance
  have h4 : IsIso g.hom.hom := h3
  have h5 : IsIso g.hom.hom.left := inferInstance
  have h7 : IsPullback g.hom.hom.left (Grp.X (multiplicativeGroupScheme K)).hom
      (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))).hom (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨(Over.w g.hom.hom).trans (Category.comp_id _).symm⟩
  exact ⟨MorphismProperty.of_isPullback h7 h1, MorphismProperty.of_isPullback h7 h2⟩

end HodgeAtoms
