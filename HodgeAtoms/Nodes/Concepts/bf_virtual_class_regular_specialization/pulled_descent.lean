module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_lift

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.equation_descent
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve

public section

open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HomologicalComplex

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

open scoped AlgebraicGeometry TensorProduct

set_option backward.isDefEq.respectTransparency false in
/-- The affine test on the upper chart detects covering of the cone sieve,
using the lower chart for the coordinates and their restriction. -/
theorem regularSpecialization_pulledDescent
    {X X' B' : StackInGroupoids.{0}} (p' : StackInGroupoids.Hom X' B')
    (g : StackInGroupoids.Hom X' X)
    (M₁ M₀ : StackFiniteLocallyFreeModule X) (δ : M₀.carrier ⟶ M₁.carrier)
    (Good : ∀ (c : RelativeConeEmbeddingChart p') (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → (stackFiniteLocallyFree_pullback g M₁).carrier.val.obj (op c.point)), Prop)
    (W : RelativeConeEmbeddingChart p') (n : ℕ)
    (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
    (s : Fin n → (stackFiniteLocallyFree_pullback g M₁).carrier.val.obj (op W.point)) (hw : Good W n w s)

    (lift : ∀ (x : X'.toSchPseudofunctor.CoGrothendieck) (m : (stackFiniteLocallyFree_pullback g M₁).carrier.val.obj (op x))
    (φ : x ⟶ W.point) (_hm : conePointSieve (stackFiniteLocallyFree_pullbackMap g δ) Good x m ∈ Scheme.fppfTopology x.base),
    ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
      ConePointEquationAt W w (stackFiniteLocallyFree_pullbackMap g δ) s (restrictPointMap x f ≫ φ)
        ((stackFiniteLocallyFree_pullback g M₁).carrier.val.map (restrictPointMap x f).op m))
    {z : X.toSchPseudofunctor.CoGrothendieck} [IsAffine z.base]
    (α : (Pseudofunctor.CoGrothendieck.map g).obj W.point ⟶ z)
    {V R D Z : Type} [AddCommGroup V] [Module Γ(z.base, ⊤) V]
    [Module.Finite Γ(z.base, ⊤) V] [Module.Projective Γ(z.base, ⊤) V]
    [CommRing R] [Module R V] [AddCommGroup D] [Module R D] [CommRing Z] [Algebra R Z]
    (l : M₁.carrier.val.obj (op z) ≃ₗ[Γ(z.base, ⊤)] Module.Dual Γ(z.base, ⊤) V)
    (k : R ≃+* Γ(z.base, ⊤)) (F : SymmetricAlgebra R (V × D) →ₐ[R] Z)
    (hF : Function.Surjective F)
    (test : ∀ {x : X'.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ W.point) [IsAffine x.base],
      let y := (Pseudofunctor.CoGrothendieck.map g).obj x
      let ψ := (Pseudofunctor.CoGrothendieck.map g).map φ ≫ α
      letI := (ψ.base.appTop.hom.comp k.toRingHom).toAlgebra
      ∃ L : M₁.carrier.val.obj (op y) ≃+ (V →ₗ[R] Γ(y.base, ⊤)),
        (∀ (m : M₁.carrier.val.obj (op z)) (r : Γ(y.base, ⊤)) a,
          L (r • (show M₁.carrier.val.obj (op y) from M₁.carrier.val.map ψ.op m)) a =
            r * ψ.base.appTop (l m a)) ∧
        ∀ (m : M₁.carrier.val.obj (op y)) (q : D →ₗ[R] Γ(y.base, ⊤)),
          ConePointEquationAt W w (stackFiniteLocallyFree_pullbackMap g δ) s φ m ↔
          ∃ h : Z →ₐ[R] Γ(y.base, ⊤), h.comp F = SymmetricAlgebra.lift ((-L m).coprod q)) :
    ∀ {x : X'.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ W.point) [IsAffine x.base],
      let y := (Pseudofunctor.CoGrothendieck.map g).obj x
      let ψ := (Pseudofunctor.CoGrothendieck.map g).map φ ≫ α
      letI := (ψ.base.appTop.hom.comp k.toRingHom).toAlgebra
      ∃ L : M₁.carrier.val.obj (op y) ≃+ (V →ₗ[R] Γ(y.base, ⊤)),
        (∀ (m : M₁.carrier.val.obj (op z)) (r : Γ(y.base, ⊤)) a,
          L (r • (show M₁.carrier.val.obj (op y) from M₁.carrier.val.map ψ.op m)) a =
            r * ψ.base.appTop (l m a)) ∧
        ∀ (m : M₁.carrier.val.obj (op y)) (q : D →ₗ[R] Γ(y.base, ⊤)),
          conePointSieve (stackFiniteLocallyFree_pullbackMap g δ) Good x m ∈ Scheme.fppfTopology x.base ↔
          ∃ h : Z →ₐ[R] Γ(y.base, ⊤), h.comp F = SymmetricAlgebra.lift ((-L m).coprod q)
    := by
  intro x φ hx
  let H := Pseudofunctor.CoGrothendieck.map g
  let ψ := H.map φ ≫ α
  let ax : IsAffine (H.obj x).base := hx
  let axR : Algebra R Γ(x.base, ⊤) := (ψ.base.appTop.hom.comp k.toRingHom).toAlgebra
  let ayR : Algebra R Γ((H.obj x).base, ⊤) := axR
  obtain ⟨L, hL, he⟩ := test φ
  refine ⟨L, hL, fun m q => Iff.trans ?_ (he m q)⟩
  constructor
  · intro hm
    obtain ⟨S, hS, hl⟩ := lift x m φ hm
    apply (he m 0).mpr
    refine regularSpecialization_affineFactor F hF _ S hS ?_
    intro T f hf hT
    let r := restrictPointMap x f
    let atR : Algebra R Γ(T, ⊤) := ((H.map (r ≫ φ) ≫ α).base.appTop.hom.comp k.toRingHom).toAlgebra
    let arR : Algebra R Γ((H.obj (restrictPoint x f)).base, ⊤) := atR
    obtain ⟨L', hL', he'⟩ := test (r ≫ φ)
    obtain ⟨v, hv⟩ := (he' (M₁.carrier.val.map (H.map r).op m) 0).mp (hl f hf)
    let vT : Z →ₐ[R] Γ(T, ⊤) := v
    let m' : V →ₗ[R] Γ(T, ⊤) := L' (M₁.carrier.val.map (H.map r).op m)
    have hT' : vT.comp F = SymmetricAlgebra.lift ((-m').coprod (0 : D →ₗ[R] Γ(T, ⊤))) := hv
    refine ⟨vT.toRingHom, fun a => (DFunLike.congr_fun hT' a).trans ?_⟩
    refine regularSpecialization_symmetricRestriction f.appTop.hom ?_ _ _
      (@regularSpecialization_chartNaturality X M₁ z (H.obj x) (H.obj (restrictPoint x f)) ψ (H.map r) _ ax V R _ _ _ _ _ _ ayR arR l L L' hL ?_ m) a
    · intro b
      change f.appTop (ψ.base.appTop (k b)) = (f ≫ ψ.base).appTop (k b)
      rw [Scheme.Hom.comp_appTop]
      rfl
    · unfold ψ
      rw [← Category.assoc, ← H.map_comp]
      exact hL'
  · intro hm
    refine Scheme.fppfTopology.superset_covering ?_ (Scheme.fppfTopology.top_mem x.base)
    intro T f _
    exact (conePointSieve_apply f).mpr
      ⟨W, n, w, s, hw, restrictPointMap x f ≫ φ, hm.restrict _⟩

end HodgeAtoms.Stack
