module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_closure
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.fixed_lift
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_dm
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

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The actual cone sieve on a split affine frame is detected by factorization
through the stabilized symmetric algebra presentation. -/
theorem regularSpecialization_frameCriterion
    {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hr : E.HasRanks r₁ r₀)
    (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution))
    (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₀) ≅ P.zero.dual)
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₁) ≅ P.neg.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ b₁.hom =
        b₀.hom ≫ (MonoidalClosed.pre P.differential).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.X.toSchPseudofunctor))))
    (rank : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M₁.pullback x).rank t = r₁)
    (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (_ : Fin n → M₁.carrier.val.obj (op c.point)), Prop)
    (frame : ∀ c n w s, Good c n w s → IsConormalFrame hX.1 hB.1 E.presentation P.differential
      (P.iso.hom ≫ E.morphism) M₁ b₁ c w s)
    (hGood : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
      ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point)) 
    (W : RelativeConeEmbeddingChart p.left) (n : ℕ)
    (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
    (s : Fin n → M₁.carrier.val.obj (op W.point)) (hw : Good W n w s)
    [AlgebraicGeometry.IsClosedImmersion W.i] [IsAffine W.U] [IsAffine W.P] :
      let split := fun (X : StackInGroupoids.{0}) (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (Y : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) =>
        let R := structureSheafCommRing X.toSchPseudofunctor
        ∃ (k : ℕ)
          (ι : Fin k → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ Y.over Z))
          (π : Fin k → (Y.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z))),
          ∑ i, π i ≫ ι i = 𝟙 _
    split X.X (normalSheafChartEtaleObject W).object P.zero →
    ∃ Ω : QuasicoherentSheaf W.U, Scheme.Modules.isFiniteLocallyFree W.U Ω.obj ∧
    ∃ (A₁ B₁ : W.U.Modules),
      Module.Finite Γ(W.U, ⊤) Γ(A₁, ⊤) ∧ Module.Projective Γ(W.U, ⊤) Γ(A₁, ⊤) ∧
      Module.Finite Γ(W.U, ⊤) Γ(B₁, ⊤) ∧ Module.Projective Γ(W.U, ⊤) Γ(B₁, ⊤) ∧
    let A := Γ(A₁, ⊤)
    let baseStack := B.X
    let B := Γ(B₁, ⊤)
    ∃ (l : M₁.carrier.val.obj (op W.point) ≃ₗ[Γ(W.U, ⊤)] Module.Dual Γ(W.U, ⊤) A)
      (d : A →ₗ[Γ(W.U, ⊤)] B) (u : A →ₗ[Γ(W.U, ⊤)] Γ(W.i.conormal.obj, ⊤))
      (x₀ : Fin n → A),
      (∀ x, ∑ i, l (s i) x • x₀ i = x) ∧ (∀ i, w i = u (x₀ i)) ∧
    let P := Γ(W.P, ⊤)
    let I := W.i.ker.ideal ⟨⊤, isAffineOpen_top W.P⟩
    let R := P ⧸ I
    let D := Γ(Ω.obj, ⊤)
    ∃ k : R ≃+* Γ(W.U, ⊤), (∀ r, k (Ideal.Quotient.mk I r) = W.i.appTop r) ∧
      letI := Module.compHom A k.toRingHom
      letI := Module.compHom B k.toRingHom
      letI := Module.compHom D k.toRingHom
      ∃ (δ' : A →ₗ[R] B) (u' : A →ₗ[R] I.Cotangent) (e : I.Cotangent ≃+ Γ(W.i.conormal.obj, ⊤)),
        (∀ x, δ' x = d x) ∧ (∀ x, e (u' x) = u x) ∧
        ∃ (σ : D →ₗ[R] B × I.Cotangent)
          (F : SymmetricAlgebra R (A × D) →ₐ[R] (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded)),
          Function.Surjective F ∧
          (∀ x, F (SymmetricAlgebra.ι R (A × D) x) =
            SymmetricAlgebra.ι R B ((δ'.prod u').coprod σ x).1 ⊗ₜ[R] (1 : I.AssociatedGraded) +
            (1 : SymmetricAlgebra R B) ⊗ₜ[R] Ideal.AssociatedGraded.ofCotangent I
              ((δ'.prod u').coprod σ x).2) ∧
          (∃ (j₀ : M₀.carrier.val.obj (op W.point) ≃ₗ[Γ(W.U, ⊤)] Module.Dual Γ(W.U, ⊤) B)
            (a₁ : SmoothAtlas baseStack.toSchPseudofunctor) (d₁ : W.i.conormal.obj ⟶ Ω.obj)
            (g₁ : B × I.Cotangent →ₗ[R] D),
            IsChartCotangentDifferential hB.1 a₁ W Ω.obj d₁ ∧
            (∀ x : I, e (I.toCotangent x) =
              Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.inv ⊤
                (W.i.pullbackSections W.i.ker.sheaf ⊤ (W.i.ker.sectionMk x.val
                  ((Scheme.IdealSheafData.sections_eq_ideal W.i.ker ⟨⊤, isAffineOpen_top W.P⟩).ge x.property)))) ∧
            Function.Surjective ((δ'.prod u').coprod σ) ∧
            (∀ t x, l (δ.val.app (op W.point) t) x = j₀ t (δ' x)) ∧
            (∀ x, g₁ (δ' x, u' x) = 0) ∧ g₁.comp σ = LinearMap.id ∧
            ∀ y, g₁ (0, y) = -Scheme.Modules.Hom.app d₁ ⊤ (e y)) ∧
          ∀ {x : X.X.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ W.point) [IsAffine x.base],
            letI := (φ.base.appTop.hom.comp k.toRingHom).toAlgebra
            ∃ E : M₁.carrier.val.obj (op x) ≃+ (A →ₗ[R] Γ(x.base, ⊤)),
              (∀ (m : M₁.carrier.val.obj (op W.point)) (r : Γ(x.base, ⊤)) y,
                E (r • (show M₁.carrier.val.obj (op x) from M₁.carrier.val.map φ.op m)) y =
                  r * φ.base.appTop (l m y)) ∧
              ∀ (m : M₁.carrier.val.obj (op x)) (q : D →ₗ[R] Γ(x.base, ⊤)),
                conePointSieve δ Good x m ∈ Scheme.fppfTopology x.base ↔
                ∃ h : (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded) →ₐ[R] Γ(x.base, ⊤),
                  h.comp F = SymmetricAlgebra.lift ((-E m).coprod q) := by
  intro split hs
  obtain ⟨Ω, hΩ, A, B₁, hA, hpA, hB₁, hpB, l, d, u, x₀, hx, hu, k, hk,
    d', u', e, hd, heu, σ, F, hF, hι, joint, test⟩ :=
    regularSpecialization_chartClosure hX.1 hB.1 E M₁ M₀ δ P b₀ b₁ hb W w s
      (frame W n w s hw) hs
  let := Module.compHom Γ(A, ⊤) k.toRingHom
  let := Module.compHom Γ(B₁, ⊤) k.toRingHom
  let := Module.compHom Γ(Ω.obj, ⊤) k.toRingHom
  refine ⟨Ω, hΩ, A, B₁, hA, hpA, hB₁, hpB, l, d, u, x₀, hx, hu, k, hk,
    d', u', e, hd, heu, σ, F, hF, hι, joint, ?_⟩
  intro x φ ha
  obtain ⟨L, hL, heq⟩ := test φ
  refine ⟨L, hL, fun m q => Iff.trans ?_ (heq m q)⟩
  constructor
  · intro hm
    have hY := regularSpecialization_chartDM hX W.toSource W.etale
    obtain ⟨R, hR, hl⟩ := regularSpecialization_fixedLift hX hB p E hr M₁ M₀ δ P b₀ b₁ hb
      rank Good frame hGood W n w s hw hY x m φ hm
    let I := W.i.ker.ideal ⟨⊤, isAffineOpen_top W.P⟩
    let C := Γ(W.P, ⊤) ⧸ I
    let cr : CommRing (SymmetricAlgebra C Γ(B₁, ⊤) ⊗[C] I.AssociatedGraded) :=
      Algebra.TensorProduct.instCommRing (R := C) (A := SymmetricAlgebra C Γ(B₁, ⊤))
        (B := I.AssociatedGraded)
    refine regularSpecialization_equationDescent (X := X.X) (B := B.X) (p := p.left)
      (N₀ := M₀) (N := M₁) δ W w s
      (A := Γ(A, ⊤)) (R := C) (D := Γ(Ω.obj, ⊤))
      (Z := SymmetricAlgebra C Γ(B₁, ⊤) ⊗[C] I.AssociatedGraded) l k F hF (@test) φ m R hR hl
  · intro hm
    refine Scheme.fppfTopology.superset_covering ?_ (Scheme.fppfTopology.top_mem x.base)
    intro T f _
    exact (conePointSieve_apply f).mpr
      ⟨W, n, w, s, hw, restrictPointMap x f ≫ φ, hm.restrict _⟩

end HodgeAtoms.Stack
