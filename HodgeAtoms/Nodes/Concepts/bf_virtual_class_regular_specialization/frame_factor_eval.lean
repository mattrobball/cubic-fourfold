module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.bundle_atlas
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.bundle_test
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.factor_chart

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate an affine frame criterion at the universal section, obtaining
the defining scheme factorization on the stabilized bundle chart. -/
theorem regularSpecialization_frameFactorEval {X : StackInGroupoids.{0}} {hX : IsDeligneMumford X}
    {d : ℕ} {L : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d L)
    (z : X.toSchPseudofunctor.CoGrothendieck) [IsAffine z.base]
    {A R D B : Type} [AddCommGroup A] [Module Γ(z.base, ⊤) A]
    [Module.Finite Γ(z.base, ⊤) A] [Module.Projective Γ(z.base, ⊤) A]
    [CommRing R] [AddCommGroup D] [Module R D] [CommRing B] [Algebra R B]
    (k : R ≃+* Γ(z.base, ⊤))
    (l : L.carrier.val.obj (op z) ≃ₗ[Γ(z.base, ⊤)] Module.Dual Γ(z.base, ⊤) A)
    (P : ∀ _ : V.total.toSchPseudofunctor.CoGrothendieck, Prop) :
    let Y := (MorphismProperty.Over.forget _ _ z.base).obj
      ((totalSpaceScheme z.base).obj (L.pullback z))
    letI := Module.compHom A k.toRingHom
    letI := (Y.hom.appTop.hom.comp k.toRingHom).toAlgebra
    letI : IsAffineHom Y.hom := ((totalSpaceScheme z.base).obj (L.pullback z)).prop
    letI := isAffine_of_isAffineHom Y.hom
    ∀ (F : SymmetricAlgebra R (A × D) →ₐ[R] B)
      (v : StackInGroupoids.Hom (schemeStack Y.left) V.total),
      (∀ (S : Scheme.{0}) (w : S ⟶ Y.left),
        let y : V.total.toSchPseudofunctor.CoGrothendieck :=
          ⟨S, (v.app ⟨op S⟩).toFunctor.obj ⟨⟨w⟩⟩⟩
        ∃ (a : (map V.proj).obj y ⟶ z) (φ : Over.mk a.base ⟶ Y),
          φ.left = w ∧ V.universal.1 (op y) = bundleChartSection L a φ) →
      (∀ (y : V.total.toSchPseudofunctor.CoGrothendieck)
        (a : (map V.proj).obj y ⟶ z) [IsAffine y.base],
        let x := (map V.proj).obj y
        letI := (a.base.appTop.hom.comp k.toRingHom).toAlgebra
        ∃ E : L.carrier.val.obj (op x) ≃+ (A →ₗ[R] Γ(x.base, ⊤)),
          (∀ (m : L.carrier.val.obj (op z)) (r : Γ(x.base, ⊤)) b,
            E (r • (show L.carrier.val.obj (op x) from L.carrier.val.map a.op m)) b =
              r * a.base.appTop (l m b)) ∧
          ∀ q : D →ₗ[R] Γ(x.base, ⊤), P y ↔
            ∃ h : B →ₐ[R] Γ(x.base, ⊤),
              h.comp F = SymmetricAlgebra.lift ((-E (V.universal.1 (op y))).coprod q)) →
      ∃ e : SymmetricAlgebra R A ≃ₐ[R] Γ(Y.left, ⊤),
        (∀ {x : X.toSchPseudofunctor.CoGrothendieck} (a : x ⟶ z)
        (φ : Over.mk a.base ⟶ Y),
        letI := (a.base.appTop.hom.comp k.toRingHom).toAlgebra
        ∀ E : L.carrier.val.obj (op x) ≃+ (A →ₗ[R] Γ(x.base, ⊤)),
          (∀ (m : L.carrier.val.obj (op z)) (r : Γ(x.base, ⊤)) b,
            E (r • (show L.carrier.val.obj (op x) from L.carrier.val.map a.op m)) b =
              r * a.base.appTop (l m b)) →
          ∀ b, -(E (bundleChartSection L a φ) b) = φ.left.appTop (e (SymmetricAlgebra.ι R A b))) ∧
        let g := (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R (A × D)).comp
          (LinearMap.inl R A D))).comp e.symm.toAlgHom
        let r := Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Y.left.isoSpec.inv
        ∀ (S : Scheme.{0}) [IsAffine S] (s : S ⟶ Spec (.of (SymmetricAlgebra R (A × D)))),
          P ⟨S, (v.app ⟨op S⟩).toFunctor.obj ⟨⟨s ≫ r⟩⟩⟩ ↔
            ∃ w : S ⟶ Spec (.of B), w ≫ Spec.map (CommRingCat.ofHom F.toRingHom) = s := by
  intro Y
  let := Module.compHom A k.toRingHom
  let := (Y.hom.appTop.hom.comp k.toRingHom).toAlgebra
  let : IsAffineHom Y.hom := ((totalSpaceScheme z.base).obj (L.pullback z)).prop
  let := isAffine_of_isAffineHom Y.hom
  intro F v ev test
  obtain ⟨e, he⟩ := regularSpecialization_bundleTest L z k l
  refine ⟨e, he, ?_⟩
  intro g r S hS s
  let y : V.total.toSchPseudofunctor.CoGrothendieck :=
    ⟨S, (v.app ⟨op S⟩).toFunctor.obj ⟨⟨s ≫ r⟩⟩⟩
  obtain ⟨a, φ, hw, hv⟩ := ev S (s ≫ r)
  let : Algebra R Γ(S, ⊤) := (a.base.appTop.hom.comp k.toRingHom).toAlgebra
  obtain ⟨E, hE, h⟩ := test y a
  refine regularSpecialization_factorChart e F s (E (V.universal.1 (op y))) (P y) ?_ ?_ h
  · intro b
    have ha : (s ≫ r) ≫ Y.hom = a.base := (congrArg (fun f => f ≫ Y.hom) hw.symm).trans (Over.w φ)
    have hh := congrArg (fun f => Scheme.Hom.appTop f) ha
    rw [Scheme.Hom.comp_appTop] at hh
    exact ConcreteCategory.congr_hom hh (k b)
  · intro b
    have hh := he a φ E hE b
    rw [hw, ← hv] at hh
    exact hh

end HodgeAtoms.Stack
