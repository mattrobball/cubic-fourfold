module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_embedding
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_scalars
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.quotient_comparison

public section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A comparison on global sections suffices to cut out the stabilized cone
and to test its points directly against the original conormal sections. -/
theorem regularSpecialization_sectionEmbedding
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) [IsClosedImmersion c.i] [IsAffine c.U] [IsAffine c.P]
    (hI : (c.i.conormal.obj).IsQuasicoherent) (V : QuasicoherentSheaf c.U)
    (diff : c.i.conormal.obj ⟶ V.obj) (hd : IsChartCotangentDifferential hS a c V.obj diff)
    {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module Γ(c.U, ⊤) A] [Module Γ(c.U, ⊤) B]
    (δ : A →ₗ[Γ(c.U, ⊤)] B) (u : A →ₗ[Γ(c.U, ⊤)] Γ(c.i.conormal.obj, ⊤))
    (v : B →ₗ[Γ(c.U, ⊤)] Γ(V.obj, ⊤)) :
    let d : Γ(c.i.conormal.obj, ⊤) →ₗ[Γ(c.U, ⊤)] Γ(V.obj, ⊤) := (diff.val.app (op ⊤)).hom
    (∀ x, v (δ x) = d (u x)) →
    (∀ y, d y = 0 → ∃ x, δ x = 0 ∧ u x = y) →
    (∀ b, v b ∈ LinearMap.range d → b ∈ LinearMap.range δ) →
    (∀ y, ∃ b, v b - y ∈ LinearMap.range d) →
    let P := Γ(c.P, ⊤)
    let I := c.i.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩
    let R := P ⧸ I
    let D := Γ(V.obj, ⊤)
    ∃ k : R ≃+* Γ(c.U, ⊤), (∀ r, k (Ideal.Quotient.mk I r) = c.i.appTop r) ∧
      letI := Module.compHom A k.toRingHom
      letI := Module.compHom B k.toRingHom
      letI := Module.compHom D k.toRingHom
      ∃ (δ' : A →ₗ[R] B) (u' : A →ₗ[R] I.Cotangent) (e : I.Cotangent ≃+ Γ(c.i.conormal.obj, ⊤)),
        (∀ x, δ' x = δ x) ∧ (∀ x, e (u' x) = u x) ∧
        ∃ (σ : D →ₗ[R] B × I.Cotangent)
          (F : SymmetricAlgebra R (A × D) →ₐ[R] (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded)),
          Function.Surjective F ∧
          (∀ x, F (SymmetricAlgebra.ι R (A × D) x) =
            SymmetricAlgebra.ι R B ((δ'.prod u').coprod σ x).1 ⊗ₜ[R] (1 : I.AssociatedGraded) +
            (1 : SymmetricAlgebra R B) ⊗ₜ[R] Ideal.AssociatedGraded.ofCotangent I
              ((δ'.prod u').coprod σ x).2) ∧
          (∀ x : I, e (I.toCotangent x) =
            Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.inv ⊤
              (c.i.pullbackSections c.i.ker.sheaf ⊤ (c.i.ker.sectionMk x.val
                ((Scheme.IdealSheafData.sections_eq_ideal c.i.ker ⟨⊤, isAffineOpen_top c.P⟩).ge x.property)))) ∧
          Function.Surjective ((δ'.prod u').coprod σ) ∧
          (∃ g : B × I.Cotangent →ₗ[R] D,
            (∀ x, g (δ' x, u' x) = 0) ∧ g.comp σ = LinearMap.id ∧
            ∀ y, g (0, y) = -d (e y)) ∧
          ∀ T : Over c.U,
            letI := (T.hom.appTop.hom.comp k.toRingHom).toAlgebra
            (∀ z : T ⟶ Over.mk c.i.normalConeToBase,
              ∃ ν : I.AssociatedGraded →ₐ[R] Γ(T.left, ⊤), ∀ y,
                ν (Ideal.AssociatedGraded.ofCotangent I y) = normalConeSectionValue c.i T z (e y)) ∧
            ∀ (m : A →ₗ[R] Γ(T.left, ⊤)) (q : D →ₗ[R] Γ(T.left, ⊤)),
              (∃ (z : T ⟶ Over.mk c.i.normalConeToBase) (b : B →ₗ[R] Γ(T.left, ⊤)),
                ∀ x, b (δ' x) + normalConeSectionValue c.i T z (e (u' x)) = m x) ↔
              ∃ h : (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded) →ₐ[R] Γ(T.left, ⊤),
                h.comp F = SymmetricAlgebra.lift (m.coprod q) := by
  intro d comm ker inj surj P I R D
  obtain ⟨k, hk, ht⟩ := regularSpecialization_chartScalars c.i
  obtain ⟨e, hs, he, H⟩ := regularSpecialization_chartEmbedding hS a c hI V diff hd
  obtain ⟨δ', d', u', v', hδ, hd', hu, -, hc, hker, hinj, hsurj⟩ :=
    regularSpecialization_quotientComparison I k e (fun r x => by rw [hk]; exact hs r x)
      δ d u v comm ker inj surj
  let ma := Module.compHom A k.toRingHom
  let mb := Module.compHom B k.toRingHom
  let md := Module.compHom D k.toRingHom
  have hp : Module.Projective R D :=
    regularSpecialization_coordinateProjective hS a c V.obj diff hd k
  have hl : ∀ (r : P) (x : D), let s : Γ(c.U, ⊤) := c.i.appTop r
      (AddMonoidHom.id D) (s • x) = Ideal.Quotient.mk I r • (AddMonoidHom.id D) x := by
    intro r x
    change (c.i.appTop r : Γ(c.U, ⊤)) • x = k (Ideal.Quotient.mk I r) • x
    rw [hk]
  obtain ⟨σ, F, hσ, hep, hF, eq, test⟩ := H (AddMonoidHom.id D) hl δ' d' u' v'
    hd' hc hker hinj hsurj
  refine ⟨k, hk, δ', u', e, hδ, hu, σ, F, hF, eq, he, hep, ?_, fun T => ?_⟩
  · refine ⟨v'.coprod (-d'), ?_, hσ, ?_⟩
    · intro x
      change v' (δ' x) + -d' (u' x) = 0
      rw [hc, add_neg_cancel]
    · intro y
      change v' 0 + -d' y = -d (e y)
      rw [map_zero, zero_add, hd']
  let alg := (T.hom.appTop.hom.comp k.toRingHom).toAlgebra
  refine ⟨fun z => ?_, test T (ht T)⟩
  exact (regularSpecialization_gradedCotangent c.i T e he (ht T)
    (fun y => normalConeSectionValue c.i T z (e y))).mp ⟨z, fun _ => rfl⟩

end HodgeAtoms.Stack
