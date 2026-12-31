module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.koszulEndomorphism
import StacksFrontier.AlgebraicGeometry.Perfect.PerfectApproximation.KoszulLiftSheaf

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The signed top evaluation still detects endomorphisms after derived sheafification. -/
theorem IsKoszulTopEvaluation.model_endomorphism_eq_id
    {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := ModuleCat.of A (ULift.{u} (A ⧸ I))
    let X := Spec (CommRingCat.of A)
    let F := tilde.functor (CommRingCat.of A)
    ∀ (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj B ⟶
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj (ModuleCat.of A A)),
      IsKoszulTopEvaluation A r (ModuleCat.of A A) ((-1 : A) ^ (c * (c - 1) / 2)) σ →
      ∀ (f : B ⟶ B),
        (DerivedCategory.singleFunctor X.Modules (-1)).map (F.map f) ≫
          isSchemeAffineKoszulModelMap A r σ = isSchemeAffineKoszulModelMap A r σ →
        f = 𝟙 B := by
  intro I B X F σ hσ f hf
  have : F.Additive := ⟨fun {X Y} f g => tilde.map_add f g⟩
  have : Limits.PreservesFiniteLimits F := TauCeti.AlgebraicGeometry.preservesFiniteLimits_tildeFunctor
  have : F.IsLeftAdjoint := (tilde.adjunction (R := CommRingCat.of A)).isLeftAdjoint
  have : Limits.PreservesFiniteColimits F := inferInstance
  let e := F.mapDerivedCategorySingleFunctor (-1)
  let d := F.mapDerivedCategorySingleFunctor (-1 - c)
  let G := F.mapDerivedCategory
  let J := DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)
  let H := DerivedCategory.singleFunctor X.Modules (-1)
  have hn : H.map (F.map f) ≫ e.inv.app B = e.inv.app B ≫ G.map (J.map f) :=
    e.inv.naturality f
  let v := d.hom.app (ModuleCat.of A A)
  change H.map (F.map f) ≫ e.inv.app B ≫ G.map σ ≫ v = e.inv.app B ≫ G.map σ ≫ v at hf
  rw [← Category.assoc, hn, Category.assoc, cancel_epi, ← Category.assoc,
    cancel_mono, ← G.map_comp] at hf
  exact IsKoszulTopEvaluation.endomorphism_eq_id r σ hσ f
    ((Stacks.AffineTilde.mapDerivedCategoryTildeFullyFaithful (CommRingCat.of A)).map_injective hf)

end HodgeAtoms
