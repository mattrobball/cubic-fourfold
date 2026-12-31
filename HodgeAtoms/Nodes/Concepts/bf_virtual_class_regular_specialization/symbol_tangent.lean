module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_tangent
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.test_arrow
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tangent_factor
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_equation
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_symbolTangent {X : StackInGroupoids.{0}}
    {L₀ L : StackFiniteLocallyFreeModule X} (δ : L₀.carrier ⟶ L.carrier)
    {w z : X.toSchPseudofunctor.CoGrothendieck}
    (t : w ⟶ z) [IsAffine w.base] [IsAffine z.base]
    {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    [Module Γ(z.base, ⊤) A] [Module Γ(z.base, ⊤) B] [Module Γ(z.base, ⊤) D]
    [Module.Finite Γ(z.base, ⊤) A] [Module.Projective Γ(z.base, ⊤) A]
    [Module.Finite Γ(z.base, ⊤) B] [Module.Projective Γ(z.base, ⊤) B]
    (e : L.carrier.val.obj (op z) ≃ₗ[Γ(z.base, ⊤)] Module.Dual Γ(z.base, ⊤) A)
    (f : L₀.carrier.val.obj (op z) ≃ₗ[Γ(z.base, ⊤)] Module.Dual Γ(z.base, ⊤) B)
    {n : ℕ} (s : Fin n → L.carrier.val.obj (op z)) (x : Fin n → A)
    (hx : ∀ a, ∑ i, e (s i) a • x i = a)
    {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] (k : R ≃+* Γ(z.base, ⊤)) :
    letI := Module.compHom A k.toRingHom
    letI := Module.compHom B k.toRingHom
    letI := Module.compHom D k.toRingHom
    letI := (t.base.appTop.hom.comp k.toRingHom).toAlgebra
    ∀ (d : A →ₗ[R] B) (u : A →ₗ[R] N) (σ : D →ₗ[R] B × N) (g : B × N →ₗ[R] D),
      Function.Surjective ((d.prod u).coprod σ) →
      (∀ b a, e (δ.val.app (op z) b) a = f b (d a)) →
      (∀ a, g (d a, u a) = 0) → g.comp σ = LinearMap.id →
      ∀ {C : Type} [AddCommGroup C] [Module Γ(z.base, ⊤) C]
        (j : N ≃+ C) (hj : ∀ (r : R) (y : N), j (r • y) = k r • j y)
        (d₁ : C →ₗ[Γ(z.base, ⊤)] D) (hg : ∀ y, g (0,y) = -d₁ (j y))
        (m : L.carrier.val.obj (op w)) (β : N →ₗ[R] Γ(w.base, ⊤)),
        (∃ b, δ.val.app (op w) b = -(∑ i, β (u (x i)) •
          (show L.carrier.val.obj (op w) from L.carrier.val.map t.op (s i))) - m) →
        ∀ c : C →ₛₗ[t.base.appTop.hom] Γ(w.base, ⊤),
          (∃ b, δ.val.app (op w) b = -(∑ i, c (j (u (x i))) •
            (show L.carrier.val.obj (op w) from L.carrier.val.map t.op (s i))) - m) →
          ∃ τ : D →ₛₗ[t.base.appTop.hom] Γ(w.base, ⊤), ∀ y, τ (d₁ (j y)) = β y - c (j y) := by
  let := Module.compHom A k.toRingHom
  let := Module.compHom B k.toRingHom
  let := Module.compHom D k.toRingHom
  let := (t.base.appTop.hom.comp k.toRingHom).toAlgebra
  rintro d u σ g sur hd hz hs C _ _ j hj d₁ hg m β ⟨b,hb⟩ c ⟨a,ha⟩
  let γ : N →ₗ[R] Γ(w.base, ⊤) :=
    { toFun := fun y => c (j y)
      map_add' := by intros; simp
      map_smul' := fun r y => by
        rw [hj,map_smulₛₗ]
        rfl }
  obtain ⟨τ,hτ⟩ := regularSpecialization_frameTangent δ t e f s x hx k d u σ g sur hd hz hs (β - γ)
    ⟨a-b,by
      rw [map_sub,ha,hb]
      simp only [LinearMap.sub_apply,γ,LinearMap.coe_mk,AddHom.coe_mk,sub_smul,Finset.sum_sub_distrib]
      abel⟩
  refine ⟨τ,fun y => ?_⟩
  have h := hτ y
  rw [hg,neg_neg] at h
  exact h
end HodgeAtoms.Stack
