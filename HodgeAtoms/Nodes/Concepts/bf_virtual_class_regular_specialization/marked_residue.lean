module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_residue
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_factor_eval
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.test_arrow
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tangent_factor
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_equation
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_markedResidue {X : StackInGroupoids.{0}}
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
    {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {D : Type} [AddCommGroup D] [Module R D]
    (k : R ≃+* Γ(z.base, ⊤)) :
    letI := Module.compHom A k.toRingHom
    letI := Module.compHom B k.toRingHom
    let Y := (MorphismProperty.Over.forget _ _ z.base).obj
      ((totalSpaceScheme z.base).obj (L.pullback z))
    letI := (Y.hom.appTop.hom.comp k.toRingHom).toAlgebra
    ∀ (d : A →ₗ[R] B) (u : A →ₗ[R] N),
      (∀ b a, e (δ.val.app (op z) b) a = f b (d a)) →
      ∀ (eqv : SymmetricAlgebra R A ≃ₐ[R] Γ(Y.left, ⊤))
        (φ : Over.mk t.base ⟶ Y) (m : L.carrier.val.obj (op w))
        (ψ : SymmetricAlgebra R (A × D) →+* Γ(w.base, ⊤)),
      let g := (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R (A × D)).comp
        (LinearMap.inl R A D))).comp eqv.symm.toAlgHom
      (∀ a, φ.left.appTop a = ψ (g a)) →
      letI := (t.base.appTop.hom.comp k.toRingHom).toAlgebra
      (∀ E : L.carrier.val.obj (op w) ≃+ (A →ₗ[R] Γ(w.base, ⊤)),
        (∀ (m : L.carrier.val.obj (op z)) (r : Γ(w.base, ⊤)) (a : A),
          E (r • (show L.carrier.val.obj (op w) from L.carrier.val.map t.op m)) a =
            r * t.base.appTop (e m a)) →
        ∀ a, -(E m a) = φ.left.appTop (eqv (SymmetricAlgebra.ι R A a))) →
      ψ.comp (algebraMap R _) = t.base.appTop.hom.comp k.toRingHom ∧
      ∀ (α : B →ₗ[R] Γ(w.base, ⊤)) (β : N →ₗ[R] Γ(w.base, ⊤)),
        (∀ a, ψ (SymmetricAlgebra.ι R (A × D) (a,0)) = α (d a) + β (u a)) →
        ∃ b, δ.val.app (op w) b = -(∑ i, β (u (x i)) •
          (show L.carrier.val.obj (op w) from L.carrier.val.map t.op (s i))) - m := by
  let := Module.compHom A k.toRingHom
  let := Module.compHom B k.toRingHom
  intro Y
  let := (Y.hom.appTop.hom.comp k.toRingHom).toAlgebra
  intro d u hd eqv φ m ψ g hφ
  let := (t.base.appTop.hom.comp k.toRingHom).toAlgebra
  intro he
  constructor
  · ext r
    have h := hφ (algebraMap R Γ(Y.left, ⊤) r)
    rw [g.commutes] at h
    refine h.symm.trans ?_
    change φ.left.appTop (Y.hom.appTop (k r)) = t.base.appTop (k r)
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Over.w]
    rfl
  intro α β hab
  refine regularSpecialization_frameResidue δ t e f s x hx k d u hd α β m ?_
  intro E hE a
  rw [he E hE, hφ, ← hab]
  simp [g]
end HodgeAtoms.Stack
