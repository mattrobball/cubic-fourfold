module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tensor_values
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped TensorProduct
namespace HodgeAtoms.Stack
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A stabilized tensor point gives a conormal representative of the marked residue.
Every other representative differs by the chart differential of a tangent functional. -/
theorem regularSpecialization_stabilizedValues {X : StackInGroupoids.{0}}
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
    {P : Scheme.{0}} [IsAffine P] (i : z.base ⟶ P) [AlgebraicGeometry.IsClosedImmersion i] :
    let I := i.ker.ideal ⟨⊤,isAffineOpen_top P⟩
    let R := Γ(P, ⊤) ⧸ I
    ∀ (k : R ≃+* Γ(z.base, ⊤)) (j : I.Cotangent ≃+ Γ(i.conormal.obj, ⊤)),
      (∀ a, k (Ideal.Quotient.mk I a) = i.appTop a) →
      (∀ y : I, j (I.toCotangent y) =
          Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
            (i.pullbackSections i.ker.sheaf ⊤ (i.ker.sectionMk y
              ((Scheme.IdealSheafData.sections_eq_ideal i.ker ⟨⊤,isAffineOpen_top P⟩).ge y.property)))) →
      letI := Module.compHom A k.toRingHom
      letI := Module.compHom B k.toRingHom
      letI := Module.compHom D k.toRingHom
      letI := (t.base.appTop.hom.comp k.toRingHom).toAlgebra
      ∀ (d : A →ₗ[R] B) (u : A →ₗ[R] I.Cotangent) (σ : D →ₗ[R] B × I.Cotangent)
        (g : B × I.Cotangent →ₗ[R] D),
        Function.Surjective ((d.prod u).coprod σ) →
        (∀ b a, e (δ.val.app (op z) b) a = f b (d a)) →
        (∀ a, g (d a, u a) = 0) → g.comp σ = LinearMap.id →
        ∀ (d₁ : Γ(i.conormal.obj, ⊤) →ₗ[Γ(z.base, ⊤)] D) (v : Fin n → Γ(i.conormal.obj, ⊤)),
          (∀ y, g (0,y) = -d₁ (j y)) → (∀ a, v a = j (u (x a))) →
          ∀ (m : L.carrier.val.obj (op w)),
    let Y := (MorphismProperty.Over.forget _ _ z.base).obj
      ((totalSpaceScheme z.base).obj (L.pullback z))
    letI := (Y.hom.appTop.hom.comp k.toRingHom).toAlgebra
      ∀ (eqv : SymmetricAlgebra R A ≃ₐ[R] Γ(Y.left, ⊤))
        (φ : Over.mk t.base ⟶ Y)
        (F : SymmetricAlgebra R (A × D) →ₐ[R] (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded))
        (q : ℕ),
      let S := Γ(P, ⊤)
      let T := SymmetricAlgebra R B ⊗[R] I.AssociatedGraded
      let A₀ := MvPolynomial (Fin q) S
      let _ : Algebra S T :=
        ((algebraMap R T).comp (Ideal.Quotient.mk I)).toAlgebra' (fun a x => Algebra.commutes (Ideal.Quotient.mk I a) x)
      ∀ (A' G : Ideal A₀) (h : I ≤ G.comap MvPolynomial.C),
      let aG : Algebra S G.AssociatedGraded :=
        ((algebraMap A₀ G.AssociatedGraded).comp MvPolynomial.C).toAlgebra' (fun _ x => mul_comm _ x)
      let _ : SMul S G.AssociatedGraded := aG.toSMul
      ∀ (E : T ≃ₐ[S] G.AssociatedGraded)
        (_ : ∀ z, E ((1 : SymmetricAlgebra R B) ⊗ₜ[R] z) =
          Ideal.AssociatedGraded.map MvPolynomial.C h z)
        (y₂ : (A'.AssociatedGraded ⊗[A₀] G.AssociatedGraded) →+* Γ(w.base, ⊤)),
      let ρ := y₂.comp ((Algebra.TensorProduct.includeRight (R := A₀)
        (A := A'.AssociatedGraded) (B := G.AssociatedGraded)).toRingHom.comp E.toRingEquiv.toRingHom)
      (∀ a, F (SymmetricAlgebra.ι R (A × D) (a,0)) =
        SymmetricAlgebra.ι R B (d a) ⊗ₜ[R] (1 : I.AssociatedGraded) +
        (1 : SymmetricAlgebra R B) ⊗ₜ[R] Ideal.AssociatedGraded.ofCotangent I (u a)) →
      let ψ := ρ.comp F.toRingHom
      let incl := (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R (A × D)).comp
        (LinearMap.inl R A D))).comp eqv.symm.toAlgHom
      (∀ a, φ.left.appTop a = ψ (incl a)) →
      (∀ E : L.carrier.val.obj (op w) ≃+ (A →ₗ[R] Γ(w.base, ⊤)),
        (∀ (m : L.carrier.val.obj (op z)) (r : Γ(w.base, ⊤)) (a : A),
          E (r • (show L.carrier.val.obj (op w) from L.carrier.val.map t.op m)) a =
            r * t.base.appTop (e m a)) →
        ∀ a, -(E m a) = φ.left.appTop (eqv (SymmetricAlgebra.ι R A a))) →
      (∀ a : S, y₂ (algebraMap A₀ A'.AssociatedGraded (MvPolynomial.C a) ⊗ₜ[A₀]
        (1 : G.AssociatedGraded)) = (t.base ≫ i).appTop a) ∧
          let rep := fun c : Γ(i.conormal.obj, ⊤) →ₛₗ[t.base.appTop.hom] Γ(w.base, ⊤) =>
            ∃ b, δ.val.app (op w) b = -(∑ a, c (v a) •
              (show L.carrier.val.obj (op w) from L.carrier.val.map t.op (s a))) - m
          let cl := fun r : Γ(i.ker.sheaf, ⊤) =>
            Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
              (i.pullbackSections i.ker.sheaf ⊤ r)
          ∃ c, rep c ∧
            (∀ r, ∃ hr : MvPolynomial.C (show S from i.ker.sheafι.app ⊤ r) ∈ G ^ 1,
              c (cl r) = y₂ ((1 : A'.AssociatedGraded) ⊗ₜ[A₀]
                Ideal.AssociatedGraded.mk G 1 ⟨_,hr⟩)) ∧
            ∀ c', rep c' → ∃ τ : D →ₛₗ[t.base.appTop.hom] Γ(w.base, ⊤),
              ∀ r, τ (d₁ (cl r)) = c (cl r) - c' (cl r) := by
  intro I R k j hk hj
  let := Module.compHom A k.toRingHom
  let := Module.compHom B k.toRingHom
  let := Module.compHom D k.toRingHom
  let := (t.base.appTop.hom.comp k.toRingHom).toAlgebra
  intro d u σ g sur hd hz hs d₁ v hg hv m Y
  let := (Y.hom.appTop.hom.comp k.toRingHom).toAlgebra
  intro eqv φ F q S T A₀ aT A' G h aG sm E ez y₂ ρ hF ψ incl hφ he
  have main := regularSpecialization_tensorValues δ t e f s x hx i k j hk hj
    d u σ g sur hd hz hs d₁ v hg hv m eqv φ F ρ hF hφ he
  refine ⟨?_,?_⟩
  · intro a
    have hh := DFunLike.congr_fun main.1 (Ideal.Quotient.mk I a)
    change y₂ ((1 : A'.AssociatedGraded) ⊗ₜ[A₀] E (algebraMap S T a)) =
      t.base.appTop (k (Ideal.Quotient.mk I a)) at hh
    rw [E.commutes, hk] at hh
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.algebraMap_apply']
    exact hh
  · refine main.2.elim fun c hrep => ⟨c,hrep.1,?_,hrep.2.2⟩
    intro r
    obtain ⟨hr, er⟩ := hrep.2.1 r
    let b : S := i.ker.sheafι.app ⊤ r
    have hb : b ∈ I ^ 1 := by rw [pow_one]; exact hr
    refine ⟨by rw [pow_one]; exact h hr, er.trans ?_⟩
    have sym := ez (Ideal.AssociatedGraded.mk I 1 ⟨b,hb⟩)
    rw [Ideal.AssociatedGraded.map_mk] at sym
    exact congrArg (fun l : G.AssociatedGraded => y₂ ((1 : A'.AssociatedGraded) ⊗ₜ[A₀] l)) sym

end HodgeAtoms.Stack
