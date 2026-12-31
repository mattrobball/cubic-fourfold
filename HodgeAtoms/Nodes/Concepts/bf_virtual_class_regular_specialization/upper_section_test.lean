module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_stability
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_base

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_coordinates
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_graded
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_lift_test
public section
open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
open scoped TensorProduct AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- After closed base change the original stabilized surjection followed
by the quotient on graded rings detects the new conormal equation. -/
theorem regularSpecialization_upperSectionTest
    {X S S' : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) [AlgebraicGeometry.IsClosedImmersion c.i] [IsAffine c.U] [IsAffine c.P]
    (M : c.U.Modules) [M.IsQuasicoherent] (d : c.i.conormal.obj ⟶ M)
    (hd : IsChartCotangentDifferential hS a c M d)
    (j : StackInGroupoids.Hom S' S) (hj : IsClosedImmersion j)
    {P' : Scheme.{0}} [IsAffine P'] (p' : StackInGroupoids.Hom (schemeStack P') S')
    (k : P' ⟶ c.P) [AlgebraicGeometry.IsClosedImmersion k]
    (sq : IsTwoCartesian p' (schemeStackMap k) j c.toTarget)
    {Z : Scheme.{0}} {i : Z ⟶ P'} [AlgebraicGeometry.IsClosedImmersion i]
    {q : Z ⟶ c.U} (h : IsPullback i q k c.i) :
    let P := Γ(c.P, ⊤)
    let I := c.i.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩
    let R := P ⧸ I
    let J := i.ker.ideal ⟨⊤, isAffineOpen_top P'⟩
    let D := Γ(M, ⊤)
    ∀ (κ : R ≃+* Γ(c.U, ⊤)) (_ : ∀ r, κ (Ideal.Quotient.mk I r) = c.i.appTop r),
    letI := Module.compHom D κ.toRingHom
    ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
      (δ : A →ₗ[R] B) (u : A →ₗ[R] I.Cotangent) (e : I.Cotangent ≃+ Γ(c.i.conormal.obj, ⊤))
      (σ : D →ₗ[R] B × I.Cotangent)
      (F : SymmetricAlgebra R (A × D) →ₐ[R] (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded))
      (_ : Function.Surjective F)
      (_ : ∀ x, F (SymmetricAlgebra.ι R (A × D) x) =
        SymmetricAlgebra.ι R B ((δ.prod u).coprod σ x).1 ⊗ₜ[R] (1 : I.AssociatedGraded) +
        (1 : SymmetricAlgebra R B) ⊗ₜ[R] Ideal.AssociatedGraded.ofCotangent I
          ((δ.prod u).coprod σ x).2)
      (_ : ∀ x : I, e (I.toCotangent x) =
        Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.inv ⊤
          (c.i.pullbackSections c.i.ker.sheaf ⊤ (c.i.ker.sectionMk x.val
            ((Scheme.IdealSheafData.sections_eq_ideal c.i.ker ⟨⊤, isAffineOpen_top c.P⟩).ge x.property))))
      (_ : Function.Surjective ((δ.prod u).coprod σ))
      (g : B × I.Cotangent →ₗ[R] D) (_ : ∀ x, g (δ x, u x) = 0)
      (_ : g.comp σ = LinearMap.id) (_ : ∀ y, g (0, y) = -Scheme.Modules.Hom.app d ⊤ (e y)),
    ∃ hk : I ≤ J.comap k.appTop.hom,
      let ρ := Ideal.AssociatedGraded.map k.appTop.hom hk
      letI := @RingHom.toAlgebra R J.AssociatedGraded _ _ (ρ.comp (algebraMap R I.AssociatedGraded))
      ∃ r : I.AssociatedGraded →ₐ[R] J.AssociatedGraded, r.toRingHom = ρ ∧ Function.Surjective r ∧
      let G := (Algebra.TensorProduct.map (AlgHom.id R (SymmetricAlgebra R B)) r).comp F
      Function.Surjective G ∧
      ∀ (T : Over Z) [Algebra R Γ(T.left, ⊤)]
        (_ : ∀ b : P, algebraMap R Γ(T.left, ⊤) (Ideal.Quotient.mk I b) = (T.hom ≫ q ≫ c.i).appTop b),
        (∀ {n : ℕ} (x : Fin n → A) (m : Fin n → Γ(T.left, ⊤)),
          (∃ z : T ⟶ Over.mk i.normalConeToBase, ∀ j, normalConeSectionValue i T z
            ((conormalCartesianMap h).app ⊤ (q.pullbackSections c.i.conormal.obj ⊤ (e (u (x j))))) = m j) ↔
          ∃ ν : J.AssociatedGraded →ₐ[R] Γ(T.left, ⊤), ∀ j,
            ν (r (Ideal.AssociatedGraded.ofCotangent I (u (x j)))) = m j) ∧
        ∀ (m : A →ₗ[R] Γ(T.left, ⊤)) (w : D →ₗ[R] Γ(T.left, ⊤)),
          (∃ (ν : J.AssociatedGraded →ₐ[R] Γ(T.left, ⊤)) (b : B →ₗ[R] Γ(T.left, ⊤)),
            ∀ x, b (δ x) + ν (r (Ideal.AssociatedGraded.ofCotangent I (u x))) = m x) ↔
          ∃ z : (SymmetricAlgebra R B ⊗[R] J.AssociatedGraded) →ₐ[R] Γ(T.left, ⊤),
            z.comp G = SymmetricAlgebra.lift (m.coprod w) := by
  intro P I R J D κ hκ A B _ _ _ _ δ u e σ F hF hι he hep g hz hs hg
  let md := Module.compHom D κ.toRingHom
  obtain ⟨hk, r, hr, surj, points⟩ := regularSpecialization_upperGraded h
  let ρ := Ideal.AssociatedGraded.map k.appTop.hom hk
  let := @RingHom.toAlgebra R J.AssociatedGraded _ _ (ρ.comp (algebraMap R I.AssociatedGraded))
  obtain ⟨hG, test⟩ := regularSpecialization_upperLiftTest (R := R) (A := A) (B := B)
    (D := D) (N := I.Cotangent) (H := I.AssociatedGraded) (L := J.AssociatedGraded) (Ideal.AssociatedGraded.ofCotangent I)
    (δ.prod u) g σ hz hs hep F hF hι r surj
  refine ⟨hk, r, hr, surj, hG, ?_⟩
  intro T alg ht
  refine ⟨fun {n} x m => points T ht e he (fun j => u (x j)) m, test ?_⟩
  intro ν t
  let d' := g.comp (LinearMap.inr R B I.Cotangent)
  have hd' : ∀ x : I, d' (I.toCotangent x) = (-(AddMonoidHom.id D))
      (Scheme.Modules.Hom.app d ⊤ (Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.inv ⊤
        (c.i.pullbackSections c.i.ker.sheaf ⊤ (c.i.ker.sectionMk x.val
          ((Scheme.IdealSheafData.sections_eq_ideal c.i.ker ⟨⊤, isAffineOpen_top c.P⟩).ge x.property))))) := by
    intro x
    exact (hg _).trans (congrArg (fun y => -Scheme.Modules.Hom.app d ⊤ y) (he x))
  refine regularSpecialization_upperCoordinates hS a c M d hd j hj p' k sq
    (T.hom ≫ q) (T.hom ≫ i) (by rw [Category.assoc, Category.assoc, h.w]) J
    hk r hr surj (fun b => by rw [Category.assoc]; exact ht b) (-(AddMonoidHom.id D)) ?_ d' hd' ν t
  intro b x
  change -((c.i.appTop b : Γ(c.U, ⊤)) • x) = κ (Ideal.Quotient.mk I b) • -x
  rw [hκ, smul_neg]

end HodgeAtoms.Stack
