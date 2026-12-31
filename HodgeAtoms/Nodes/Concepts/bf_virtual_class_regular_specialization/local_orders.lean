module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.orders_back
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.principal_coefficients
import HodgeAtoms.Nodes.«def».chow.stack_function_field.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order Opposite

namespace HodgeAtoms.Stack

/-- A Chow comparison gives compatible local functions on the reduced
tests and a coefficient formula on any chosen family of étale lifts. -/
theorem regularSpecialization_localOrders {K : Type} [Field K]
    {C N : StackOver (Spec (CommRingCat.of K))}
    (hC : IsSeparatedDMFiniteType C) (hN : IsSeparatedDMFiniteType N)
    (e : StackOver.Hom C N) (he : IsProperMorphismDMStacks hC hN e)
    (A₀ : ClosedSubstack C.X) (B₀ : ClosedSubstack N.X) (d : ℤ) (hd : 0 ≤ d)
    (h : chowProperPushforward K d hC hN e he (closedSubstackFundamentalChowClass C hC A₀ d) =
      closedSubstackFundamentalChowClass N hN B₀ d)
    (lift : ∀ η : StackPoints N.X, (∃ m : ℕ,
      @height _ (specializationPreorder (StackPoints N.X)) η = m ∧ (m : ℤ) = d) →
      ∃ (T : Scheme.{0}) (_ : IsLocallyNoetherian T)
        (u : StackInGroupoids.Hom (schemeStack T) N.X) (x : T),
        IsRepresentableWith (HoldsViaSome @Etale) u ∧ StackPoints.ofScheme u x = η) :
    let z := cyclePushforward hC hN e he d
        (closedSubstackFundamentalCycle_existsUnique C hC A₀ d).exists.choose -
      (closedSubstackFundamentalCycle_existsUnique N hN B₀ d).exists.choose
    ∃ (n : ℕ) (w : Fin n → ℚ) (ξ : Fin n → StackPoints N.X),
      (∀ l, ∃ m : ℕ, @height _ (specializationPreorder (StackPoints N.X)) (ξ l) = m ∧
        (m : ℤ) = d + 1) ∧
      let A := fun l => {a : (T : Scheme.{0}) × N.X.toSchPseudofunctor.obj (.mk (op T)) //
        IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ l}
      ∃ (U : ∀ l, A l → Scheme.{0}) (p : ∀ l (a : A l), U l a ⟶ a.1.1)
        (v : ∀ l (a : A l), Γ(U l a, ⊤)ˣ),
        (∀ l a, Etale (p l a)) ∧ (∀ l a, Surjective (p l a)) ∧
        (∀ l (a b : A l) (g : b.1.1 ⟶ a.1.1),
          Nonempty (b.1.2 ≅ (N.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj a.1.2) →
          ∀ (Z : Scheme.{0}) (i : Z ⟶ U l b) (j : Z ⟶ U l a),
          i ≫ p l b ≫ g = j ≫ p l a →
          Units.map i.appTop.hom.toMonoidHom (v l b) =
            Units.map j.appTop.hom.toMonoidHom (v l a)) ∧
        ∀ f : ∀ l, (functionField N.X (ξ l))ˣ,
          (∀ l (a : A l), (p l a).appTop ((f l).val.1 a) = (v l a).val) →
          ∀ η : StackPoints N.X, (∃ m : ℕ,
            @height _ (specializationPreorder (StackPoints N.X)) η = m ∧ (m : ℤ) = d) →
          ∃ (T : Scheme.{0}) (hT : IsLocallyNoetherian T),
            letI := hT
            ∃ (u : StackInGroupoids.Hom (schemeStack T) N.X) (x : T),
              IsRepresentableWith (HoldsViaSome @Etale) u ∧ StackPoints.ofScheme u x = η ∧
              rationalCyclePointCoefficient η
                ((rationalCycleBasisComparison N hN d).choose z) =
                ∑ l, w l * (ordAtlas u x (f l).val : ℚ) := by
  classical
  intro z
  obtain ⟨n, w, W, hw, ν, f, hf⟩ :=
    regularSpecialization_principalCoefficients hC hN e he A₀ B₀ d h
  obtain ⟨ξ, g, hξ, hg⟩ := regularSpecialization_ordersOfCoefficients N hN d hd z
    n w W hw ν f (by intro Z; exact hf Z)
  refine ⟨n, w, ξ, hξ, ?_⟩
  intro A
  let v (l : Fin n) (a : A l) : Γ(a.1.1, ⊤)ˣ :=
    ⟨(g l).val.1 a, ((g l)⁻¹).val.1 a,
      congrArg (fun r : functionField N.X (ξ l) => r.1 a) (g l).mul_inv,
      congrArg (fun r : functionField N.X (ξ l) => r.1 a) (g l).inv_mul⟩
  refine ⟨fun _ a => a.1.1, fun _ a => 𝟙 a.1.1, v, fun _ _ => inferInstance,
    fun _ _ => inferInstance, ?_, ?_⟩
  · intro l a b r hr Z i j hij
    rw [Category.id_comp, Category.comp_id] at hij
    apply Units.ext
    change i.appTop ((g l).val.1 b) = j.appTop ((g l).val.1 a)
    rw [(mem_functionField_iff _ _ _).mp (g l).val.2 a b r hr, ← hij,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  · intro f hf η hη
    have hfg : f = g := by
      funext l
      apply Units.ext
      apply Subtype.ext
      funext a
      simpa only [Scheme.Hom.id_appTop, CommRingCat.id_apply] using hf l a
    obtain ⟨T, hT, u, x, hu, rfl⟩ := lift η hη
    let _ := hT
    subst f
    exact ⟨T, hT, u, x, hu, rfl, hg T u hu x hη⟩

end HodgeAtoms.Stack
