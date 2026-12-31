module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.test_arrow
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tangent_factor
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_equation
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_frameResidue {X : StackInGroupoids.{0}}
    {L₀ L : StackFiniteLocallyFreeModule X} (δ : L₀.carrier ⟶ L.carrier)
    {w z : X.toSchPseudofunctor.CoGrothendieck}
    (t : w ⟶ z) [IsAffine w.base] [IsAffine z.base]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module Γ(z.base, ⊤) A] [Module Γ(z.base, ⊤) B]
    [Module.Finite Γ(z.base, ⊤) A] [Module.Projective Γ(z.base, ⊤) A]
    [Module.Finite Γ(z.base, ⊤) B] [Module.Projective Γ(z.base, ⊤) B]
    (e : L.carrier.val.obj (op z) ≃ₗ[Γ(z.base, ⊤)] Module.Dual Γ(z.base, ⊤) A)
    (f : L₀.carrier.val.obj (op z) ≃ₗ[Γ(z.base, ⊤)] Module.Dual Γ(z.base, ⊤) B)
    {n : ℕ} (s : Fin n → L.carrier.val.obj (op z)) (x : Fin n → A)
    (hx : ∀ a, ∑ i, e (s i) a • x i = a)
    {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] (k : R ≃+* Γ(z.base, ⊤)) :
    letI := Module.compHom A k.toRingHom
    letI := Module.compHom B k.toRingHom
    letI := (t.base.appTop.hom.comp k.toRingHom).toAlgebra
    ∀ (d : A →ₗ[R] B) (u : A →ₗ[R] N),
      (∀ b a, e (δ.val.app (op z) b) a = f b (d a)) →
      ∀ (α : B →ₗ[R] Γ(w.base, ⊤)) (β : N →ₗ[R] Γ(w.base, ⊤)) (m : L.carrier.val.obj (op w)),
        (∀ E : L.carrier.val.obj (op w) ≃+ (A →ₗ[R] Γ(w.base, ⊤)),
          (∀ (m : L.carrier.val.obj (op z)) (r : Γ(w.base, ⊤)) (a : A),
            E (r • (show L.carrier.val.obj (op w) from L.carrier.val.map t.op m)) a =
              r * t.base.appTop (e m a)) →
          ∀ a, -(E m a) = α (d a) + β (u a)) →
        ∃ b, δ.val.app (op w) b = -(∑ i, β (u (x i)) •
          (show L.carrier.val.obj (op w) from L.carrier.val.map t.op (s i))) - m := by
  let := Module.compHom A k.toRingHom
  let := Module.compHom B k.toRingHom
  let := (t.base.appTop.hom.comp k.toRingHom).toAlgebra
  intro d u hd α β m he
  obtain ⟨E,F,hE,ev⟩ := regularSpecialization_testArrow δ t e f d hd k
  let π := fun i a => k.symm (e (s i) a)
  let v := fun i (r : Γ(w.base, ⊤)) => r •
    (show L.carrier.val.obj (op w) from L.carrier.val.map t.op (s i))
  have eq : E (∑ i, v i (β (u (x i)))) = β.comp u := by
    refine regularSpecialization_frameSum x π ?_ v E.toAddMonoidHom ?_ (β.comp u)
    · intro y
      change ∑ i, k (k.symm (e (s i) y)) • x i = y
      simp only [RingEquiv.apply_symm_apply,hx]
    · intro i r y
      refine (ev (s i) r y).trans ?_
      change _ = r * t.base.appTop (k (k.symm (e (s i) y)))
      rw [RingEquiv.apply_symm_apply]

  obtain ⟨b,rfl⟩ := F.surjective α
  refine ⟨b,E.injective ?_⟩
  rw [map_sub,map_neg,eq]
  apply LinearMap.ext
  intro a
  rw [hE,LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.comp_apply,sub_eq_add_neg,he E ev]
  abel
end HodgeAtoms.Stack
