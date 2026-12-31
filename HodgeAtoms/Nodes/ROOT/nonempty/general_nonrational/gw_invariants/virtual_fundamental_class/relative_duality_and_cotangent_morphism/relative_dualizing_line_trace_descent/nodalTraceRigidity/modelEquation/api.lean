module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The model morphism in terms of the two single-complex comparisons. -/
theorem isSchemeAffineKoszulModelMap_eq
    (A : Type u) [CommRing A] {c : ℕ} (r : Fin c → A)
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
          (ModuleCat.of A (ULift.{u} (A ⧸
            Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj
          (ModuleCat.of A A)) :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := A ⧸ I
    let B' := ModuleCat.of A (ULift.{u} B)
    let A' := ModuleCat.of A A
    let F := tilde.functor (CommRingCat.of A)
    letI : F.Additive := ⟨fun {X Y} f g => tilde.map_add f g⟩
    letI : Limits.PreservesFiniteLimits F := preservesFiniteLimits_tildeFunctor
    letI : F.IsLeftAdjoint := (tilde.adjunction (R := CommRingCat.of A)).isLeftAdjoint
    letI : Limits.PreservesFiniteColimits F := inferInstance
    isSchemeAffineKoszulModelMap A r σ = (F.mapDerivedCategorySingleFunctor (-1)).inv.app B' ≫
      F.mapDerivedCategory.map σ ≫ (F.mapDerivedCategorySingleFunctor (-1 - c)).hom.app A' := by
  intros
  rfl

end HodgeAtoms
