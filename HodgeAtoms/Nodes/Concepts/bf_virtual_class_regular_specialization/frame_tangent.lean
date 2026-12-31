module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.test_arrow
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tangent_factor
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_equation
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_frameTangent {X : StackInGroupoids.{0}}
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
      ∀ β : N →ₗ[R] Γ(w.base, ⊤),
        (∃ b, δ.val.app (op w) b = ∑ i, β (u (x i)) •
          (show L.carrier.val.obj (op w) from L.carrier.val.map t.op (s i))) →
        ∃ τ : D →ₛₗ[t.base.appTop.hom] Γ(w.base, ⊤), ∀ y, τ (-g (0,y)) = β y := by
  let := Module.compHom A k.toRingHom
  let := Module.compHom B k.toRingHom
  let := Module.compHom D k.toRingHom
  let := (t.base.appTop.hom.comp k.toRingHom).toAlgebra
  rintro d u σ g hsurj hd hz hs β ⟨b,hb⟩
  obtain ⟨E,F,hE,ev⟩ := regularSpecialization_testArrow δ t e f d hd k
  let π := fun i a => k.symm (e (s i) a)
  let v := fun i (r : Γ(w.base, ⊤)) => r •
    (show L.carrier.val.obj (op w) from L.carrier.val.map t.op (s i))
  have eq : E (δ.val.app (op w) b) = β.comp u := by
    rw [hb]
    refine regularSpecialization_frameSum x π ?_ v E.toAddMonoidHom ?_ (β.comp u)
    · intro y
      change ∑ i, k (k.symm (e (s i) y)) • x i = y
      simp only [RingEquiv.apply_symm_apply,hx]
    · intro i r y
      refine (ev (s i) r y).trans ?_
      change _ = r * t.base.appTop (k (k.symm (e (s i) y)))
      rw [RingEquiv.apply_symm_apply]
  obtain ⟨τ,hτ,_⟩ := regularSpecialization_tangentFactor d u σ g hsurj hz hs (-(F b)) β
    (fun a => by rw [LinearMap.neg_apply, ← hE,eq,LinearMap.comp_apply,neg_add_cancel])
  refine ⟨{ τ.toAddMonoidHom with map_smul' := ?_ },hτ⟩
  intro a y
  obtain ⟨r,rfl⟩ := k.surjective a
  exact τ.map_smul r y
end HodgeAtoms.Stack
