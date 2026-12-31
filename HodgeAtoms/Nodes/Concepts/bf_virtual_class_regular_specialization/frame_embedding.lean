module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.section_embedding
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_equation
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.test_arrow

public section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The signed equation of a frame is the test for factoring through the
stabilized cone embedding on every affine test over the chart. -/
theorem regularSpecialization_frameEmbedding
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) [IsClosedImmersion c.i] [IsAffine c.U] [IsAffine c.P]
    (hI : (c.i.conormal.obj).IsQuasicoherent) (V : QuasicoherentSheaf c.U)
    (diff : c.i.conormal.obj ⟶ V.obj) (hd : IsChartCotangentDifferential hS a c V.obj diff)
    {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module Γ(c.U, ⊤) A] [Module Γ(c.U, ⊤) B]
    [Module.Finite Γ(c.U, ⊤) A] [Module.Projective Γ(c.U, ⊤) A]
    [Module.Finite Γ(c.U, ⊤) B] [Module.Projective Γ(c.U, ⊤) B]
    {N₀ N : StackFiniteLocallyFreeModule X} (g : N₀.carrier ⟶ N.carrier)
    (l : N.carrier.val.obj (op c.point) ≃ₗ[Γ(c.U, ⊤)] Module.Dual Γ(c.U, ⊤) A)
    (j : N₀.carrier.val.obj (op c.point) ≃ₗ[Γ(c.U, ⊤)] Module.Dual Γ(c.U, ⊤) B)
    (δ : A →ₗ[Γ(c.U, ⊤)] B) (u : A →ₗ[Γ(c.U, ⊤)] Γ(c.i.conormal.obj, ⊤))
    (v : B →ₗ[Γ(c.U, ⊤)] Γ(V.obj, ⊤))
    (hg : ∀ b x, l (g.val.app (op c.point) b) x = j b (δ x))
    {n : ℕ} (s : Fin n → N.carrier.val.obj (op c.point))
    (w : Fin n → Γ(c.i.conormal.obj, ⊤)) (a₀ : Fin n → A)
    (ha : ∀ x, ∑ i, l (s i) x • a₀ i = x) (hw : ∀ i, w i = u (a₀ i)) :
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
          (∃ (j₀ : N₀.carrier.val.obj (op c.point) ≃ₗ[Γ(c.U, ⊤)] Module.Dual Γ(c.U, ⊤) B)
            (a₁ : SmoothAtlas S.toSchPseudofunctor) (d₁ : c.i.conormal.obj ⟶ V.obj)
            (g₁ : B × I.Cotangent →ₗ[R] D),
            IsChartCotangentDifferential hS a₁ c V.obj d₁ ∧
            (∀ x : I, e (I.toCotangent x) =
              Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.inv ⊤
                (c.i.pullbackSections c.i.ker.sheaf ⊤ (c.i.ker.sectionMk x.val
                  ((Scheme.IdealSheafData.sections_eq_ideal c.i.ker ⟨⊤, isAffineOpen_top c.P⟩).ge x.property)))) ∧
            Function.Surjective ((δ'.prod u').coprod σ) ∧
            (∀ t x, l (g.val.app (op c.point) t) x = j₀ t (δ' x)) ∧
            (∀ x, g₁ (δ' x, u' x) = 0) ∧ g₁.comp σ = LinearMap.id ∧
            ∀ y, g₁ (0, y) = -Scheme.Modules.Hom.app d₁ ⊤ (e y)) ∧
          ∀ {x : X.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ c.point) [IsAffine x.base],
            letI := (φ.base.appTop.hom.comp k.toRingHom).toAlgebra
            ∃ E : N.carrier.val.obj (op x) ≃+ (A →ₗ[R] Γ(x.base, ⊤)),
              (∀ (m : N.carrier.val.obj (op c.point)) (r : Γ(x.base, ⊤)) y,
                E (r • (show N.carrier.val.obj (op x) from N.carrier.val.map φ.op m)) y =
                  r * φ.base.appTop (l m y)) ∧
              ∀ (m : N.carrier.val.obj (op x)) (q : D →ₗ[R] Γ(x.base, ⊤)),
                ConePointEquationAt c w g s φ m ↔
                ∃ h : (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded) →ₐ[R] Γ(x.base, ⊤),
                  h.comp F = SymmetricAlgebra.lift ((-E m).coprod q) := by
  intro d comm ker inj surj P I R D
  obtain ⟨k, hk, δ', u', e, hδ, hu, σ, F, hF, eq, he, hep, ⟨g₁, hz, hs, hv⟩, test⟩ :=
    regularSpecialization_sectionEmbedding hS a c hI V diff hd δ u v comm ker inj surj
  let ma := Module.compHom A k.toRingHom
  let mb := Module.compHom B k.toRingHom
  let md := Module.compHom D k.toRingHom
  refine ⟨k, hk, δ', u', e, hδ, hu, σ, F, hF, eq,
    ⟨j, a, diff, g₁, hd, he, hep, ?_, hz, hs, hv⟩, ?_⟩
  · intro t x
    rw [hδ]
    exact hg t x
  intro x φ hx
  let alg := (φ.base.appTop.hom.comp k.toRingHom).toAlgebra
  obtain ⟨E, J, hE, hm⟩ := regularSpecialization_testArrow g φ l j δ hg k
  refine ⟨E, hm, ?_⟩
  intro m q
  obtain ⟨hz, ht⟩ := test (Over.mk φ.base)
  refine Iff.trans ?_ (ht (-E m) q)
  let π : Fin n → A → R := fun i y => k.symm (l (s i) y)
  let algTest : Algebra (Γ(c.P, ⊤) ⧸ I) Γ((Over.mk (c.pointBase φ)).left, ⊤) := alg
  refine regularSpecialization_frameEquation c w g s φ m I e hz u' δ' a₀ π ?_ ?_ E J ?_ ?_
  · intro y
    change ∑ i, k (k.symm (l (s i) y)) • a₀ i = y
    simp only [RingEquiv.apply_symm_apply, ha]
  · intro i
    exact (hw i).trans (hu _).symm
  · intro b y
    rw [hδ]
    exact hE b y
  · intro i r y
    refine (hm (s i) r y).trans ?_
    change _ = (show Γ(x.base, ⊤) from r) * φ.base.appTop (k (k.symm (l (s i) y)))
    rw [RingEquiv.apply_symm_apply]

end HodgeAtoms.Stack
