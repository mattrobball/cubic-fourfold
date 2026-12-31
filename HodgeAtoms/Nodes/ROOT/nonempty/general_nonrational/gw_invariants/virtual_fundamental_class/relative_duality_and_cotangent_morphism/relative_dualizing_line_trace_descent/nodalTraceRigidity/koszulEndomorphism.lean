module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceKoszulRigidity

public section

open CategoryTheory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- An endomorphism of the quotient preserving the signed Koszul trace fixes the generator. -/
theorem IsKoszulTopEvaluation.endomorphism_eq_id
    {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := ModuleCat.of A (ULift.{u} (A ⧸ I))
    ∀ (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj B ⟶
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj (ModuleCat.of A A)),
      IsKoszulTopEvaluation A r (ModuleCat.of A A) ((-1 : A) ^ (c * (c - 1) / 2)) σ →
      ∀ (f : B ⟶ B),
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).map f ≫ σ = σ → f = 𝟙 B := by
  intro I B σ hσ f hf
  let z : ULift.{u} (A ⧸ I) := ULift.up (Ideal.Quotient.mk I 1)
  have hz (x : A) : x • z = ULift.up (Ideal.Quotient.mk I x) := by
    change ULift.up (Ideal.Quotient.mk I (x * 1)) = _
    rw [mul_one]
  have ext (g : B ⟶ B) (h : f.hom z = g.hom z) : f = g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := I) y.down
    have hy : a • z = y := (hz a).trans (congrArg ULift.up ha)
    rw [← hy, map_smul, map_smul, h]
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (I := I) (f.hom z).down
  have hxz : x • z = f.hom z := (hz x).trans (congrArg ULift.up hx)
  have hfx : f = ModuleCat.ofHom (x • (LinearMap.id :
      ULift.{u} (A ⧸ I) →ₗ[A] ULift.{u} (A ⧸ I))) := ext _ hxz.symm
  rw [hfx] at hf
  have hx1 : Ideal.Quotient.mk I x = Ideal.Quotient.mk I 1 :=
    Ideal.Quotient.eq.mpr (koszulTopEvaluation_rigidity r x σ hσ hf)
  exact ext _ (hxz.symm.trans ((hz x).trans (congrArg ULift.up hx1)))

end HodgeAtoms
