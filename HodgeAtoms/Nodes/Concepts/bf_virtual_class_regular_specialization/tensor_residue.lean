module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_residue
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_chart_eval
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_residue
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_factor_eval
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.test_arrow
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tangent_factor
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_equation
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped TensorProduct
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_tensorResidue {X : StackInGroupoids.{0}}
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
    {P : Type} [CommRing P] (I : Ideal P)
    {D : Type} [AddCommGroup D] [Module (P ⧸ I) D]
    (k : (P ⧸ I) ≃+* Γ(z.base, ⊤)) :
    let R := P ⧸ I
    letI := Module.compHom A k.toRingHom
    letI := Module.compHom B k.toRingHom
    let Y := (MorphismProperty.Over.forget _ _ z.base).obj
      ((totalSpaceScheme z.base).obj (L.pullback z))
    letI := (Y.hom.appTop.hom.comp k.toRingHom).toAlgebra
    ∀ (d : A →ₗ[R] B) (u : A →ₗ[R] I.Cotangent),
      (∀ b a, e (δ.val.app (op z) b) a = f b (d a)) →
      ∀ (eqv : SymmetricAlgebra R A ≃ₐ[R] Γ(Y.left, ⊤))
        (φ : Over.mk t.base ⟶ Y) (m : L.carrier.val.obj (op w))
        (F : SymmetricAlgebra R (A × D) →ₐ[R] (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded))
        (ρ : (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded) →+* Γ(w.base, ⊤)),
      (∀ a, F (SymmetricAlgebra.ι R (A × D) (a,0)) =
        SymmetricAlgebra.ι R B (d a) ⊗ₜ[R] (1 : I.AssociatedGraded) +
        (1 : SymmetricAlgebra R B) ⊗ₜ[R] Ideal.AssociatedGraded.ofCotangent I (u a)) →
      let ψ := ρ.comp F.toRingHom
      let g := (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R (A × D)).comp
        (LinearMap.inl R A D))).comp eqv.symm.toAlgHom
      (∀ a, φ.left.appTop a = ψ (g a)) →
      letI := (t.base.appTop.hom.comp k.toRingHom).toAlgebra
      (∀ E : L.carrier.val.obj (op w) ≃+ (A →ₗ[R] Γ(w.base, ⊤)),
        (∀ (m : L.carrier.val.obj (op z)) (r : Γ(w.base, ⊤)) (a : A),
          E (r • (show L.carrier.val.obj (op w) from L.carrier.val.map t.op m)) a =
            r * t.base.appTop (e m a)) →
        ∀ a, -(E m a) = φ.left.appTop (eqv (SymmetricAlgebra.ι R A a))) →
      ρ.comp (algebraMap R _) = t.base.appTop.hom.comp k.toRingHom ∧
      ∃ β : I.Cotangent →ₗ[R] Γ(w.base, ⊤),
        (∀ y, β y = ρ ((1 : SymmetricAlgebra R B) ⊗ₜ[R] Ideal.AssociatedGraded.ofCotangent I y)) ∧
        ∃ b, δ.val.app (op w) b = -(∑ i, β (u (x i)) •
          (show L.carrier.val.obj (op w) from L.carrier.val.map t.op (s i))) - m := by
  intro R
  let := Module.compHom A k.toRingHom
  let := Module.compHom B k.toRingHom
  intro Y
  let := (Y.hom.appTop.hom.comp k.toRingHom).toAlgebra
  intro d u hd eqv φ m F ρ hF ψ g hφ
  let := (t.base.appTop.hom.comp k.toRingHom).toAlgebra
  intro he
  obtain ⟨ha,hb⟩ := regularSpecialization_markedResidue δ t e f s x hx k d u hd eqv φ m ψ hφ he
  have hρ : ρ.comp (algebraMap R _) = t.base.appTop.hom.comp k.toRingHom := by
    rw [← ha]
    exact RingHom.ext fun a => congrArg ρ (F.commutes a).symm
  let l : (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded) →ₐ[R] Γ(w.base, ⊤) :=
    { ρ with commutes' := DFunLike.congr_fun hρ }
  let α := (l.comp Algebra.TensorProduct.includeLeft).toLinearMap.comp (SymmetricAlgebra.ι R B)
  let β := (l.comp Algebra.TensorProduct.includeRight).toLinearMap.comp
    (Ideal.AssociatedGraded.ofCotangent I)
  refine ⟨hρ,β,fun _ => rfl,hb α β ?_⟩
  intro a
  change ρ (F _) = _
  rw [hF,map_add]
  rfl
end HodgeAtoms.Stack
