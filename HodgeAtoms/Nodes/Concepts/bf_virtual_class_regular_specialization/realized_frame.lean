module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_embedding
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_duality

public section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans TensorProduct
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- On an affine embedding chart with compatible dual realizations, an
ordinary comparison realizing the marked sections supplies a surjective
presentation testing the cone equation after stabilization. -/
theorem regularSpecialization_realizedFrame
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (atlas : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) [IsClosedImmersion c.i] [IsAffine c.U] [IsAffine c.P]
    (hI : (c.i.conormal.obj).IsQuasicoherent) (Ω : QuasicoherentSheaf c.U)
    (diff : c.i.conormal.obj ⟶ Ω.obj) (hd : IsChartCotangentDifferential hS atlas c Ω.obj diff)
    {N₀ N : StackFiniteLocallyFreeModule X} (g : N₀.carrier ⟶ N.carrier) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject c).object
    let V := op (Over.mk (𝟙 Z))
    let D := SheafOfModules.restrictScalars (structureSheafComparison X).hom
    let L := fun M => D.obj (stackFiniteLocallyFree_toEtale M)
    let j := Functor.elementsMk Z.V.obj (op c.U) (𝟙 c.U)
    ∀ (k : R.obj.obj (op Z) ≃+* Γ(c.U, ⊤))
      (_ : ∀ M : StackFiniteLocallyFreeModule X,
        ∃ e : (L M).val.obj (op Z) ≃+ M.carrier.val.obj (op c.point),
          (∀ (r : R.obj.obj (op Z)) x, e (r • x) = k r • e x) ∧
          ∀ t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier Z),
            e (stackFiniteLocallyFree_toEtaleSection M (op Z) t) = t.1 j)
      {Y Y₀ : SheafOfModules.{1} (ringCatSheaf R)} (d : Y ⟶ Y₀)
      (b : L N ≅ Y.dual) (b₀ : L N₀ ≅ Y₀.dual)
      (_ : D.map (stackFiniteLocallyFree_toEtaleMap g) ≫ b.hom =
        b₀.hom ≫ (MonoidalClosed.pre d).app (SheafOfModules.unit (ringCatSheaf R)))
      {n m : ℕ}
      (ι : Fin n → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ Y.over Z))
      (π : Fin n → (Y.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z)))
      (_ : ∑ i, π i ≫ ι i = 𝟙 _)
      (ι₀ : Fin m → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ Y₀.over Z))
      (π₀ : Fin m → (Y₀.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z)))
      (_ : ∑ i, π₀ i ≫ ι₀ i = 𝟙 _)
      (t : Fin n → Y.val.obj (op Z))
      (t₀ : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier Z))
      (s : Fin n → N.carrier.val.obj (op c.point))
      (_ : ∀ i, (ι i).val.app V (1 : R.obj.obj (op Z)) = t i)
      (_ : ∀ i h, evaluateSheafDualSection R Y Z (t h)
          (b.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection N (op Z) (t₀ i))) =
        (π i).val.app V ((ι h).val.app V (1 : R.obj.obj (op Z))))
      (_ : ∀ i, (t₀ i).1 j = s i)
      (w : Fin n → Γ(c.i.conormal.obj, ⊤)),
    let d' := (diff.val.app (op ⊤)).hom
    (∃ (A₁ B₁ : c.U.Modules),
      Module.Finite Γ(c.U, ⊤) Γ(A₁, ⊤) ∧ Module.Projective Γ(c.U, ⊤) Γ(A₁, ⊤) ∧
      Module.Finite Γ(c.U, ⊤) Γ(B₁, ⊤) ∧ Module.Projective Γ(c.U, ⊤) Γ(B₁, ⊤) ∧
    ∃ (l : Y.val.obj (op Z) ≃+ Γ(A₁, ⊤)) (j : Y₀.val.obj (op Z) ≃+ Γ(B₁, ⊤)),
      (∀ (r : R.obj.obj (op Z)) x, l (r • x) = k r • l x) ∧
      (∀ (r : R.obj.obj (op Z)) x, j (r • x) = k r • j x) ∧
    ∃ (δ' : Γ(A₁, ⊤) →ₗ[Γ(c.U, ⊤)] Γ(B₁, ⊤))
      (u' : Γ(A₁, ⊤) →ₗ[Γ(c.U, ⊤)] Γ(c.i.conormal.obj, ⊤)) (v' : Γ(B₁, ⊤) →ₗ[Γ(c.U, ⊤)] Γ(Ω.obj, ⊤)),
      (∀ x, δ' (l x) = j (d.val.app (op Z) x)) ∧
      (∀ i, w i = u' (l (t i))) ∧
      (∀ x, v' (δ' x) = d' (u' x)) ∧
      (∀ y, d' y = 0 → ∃ x, δ' x = 0 ∧ u' x = y) ∧
      (∀ z, v' z ∈ LinearMap.range d' → z ∈ LinearMap.range δ') ∧
      (∀ y, ∃ z, v' z - y ∈ LinearMap.range d')) →
    ∃ (A₁ B₁ : c.U.Modules),
      Module.Finite Γ(c.U, ⊤) Γ(A₁, ⊤) ∧ Module.Projective Γ(c.U, ⊤) Γ(A₁, ⊤) ∧
      Module.Finite Γ(c.U, ⊤) Γ(B₁, ⊤) ∧ Module.Projective Γ(c.U, ⊤) Γ(B₁, ⊤) ∧
    let A := Γ(A₁, ⊤)
    let B := Γ(B₁, ⊤)
    ∃ (l : N.carrier.val.obj (op c.point) ≃ₗ[Γ(c.U, ⊤)] Module.Dual Γ(c.U, ⊤) A)
      (δ : A →ₗ[Γ(c.U, ⊤)] B) (u : A →ₗ[Γ(c.U, ⊤)] Γ(c.i.conormal.obj, ⊤))
      (x₀ : Fin n → A),
      (∀ x, ∑ i, l (s i) x • x₀ i = x) ∧ (∀ i, w i = u (x₀ i)) ∧
    let P := Γ(c.P, ⊤)
    let I := c.i.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩
    let R := P ⧸ I
    let D := Γ(Ω.obj, ⊤)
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
            (a₁ : SmoothAtlas S.toSchPseudofunctor) (d₁ : c.i.conormal.obj ⟶ Ω.obj)
            (g₁ : B × I.Cotangent →ₗ[R] D),
            IsChartCotangentDifferential hS a₁ c Ω.obj d₁ ∧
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
  intro R Z V D L j k hk Y Y₀ d b b₀ hg n m ι π h ι₀ π₀ h₀ t t₀ s ht hu hs w d' square
  obtain ⟨A₁, B₁, fa, pa, fb, pb, a, a₀, ha, ha₀, δ, u, v, hδ, hw, hc, he, hi, hs'⟩ := square
  obtain ⟨l, l₀, hl, hb⟩ := regularSpecialization_frameDuality c g k hk d b b₀ hg
    ι π h ι₀ π₀ h₀ t t₀ s ht hu hs a a₀ ha ha₀ δ hδ
  refine ⟨A₁, B₁, fa, pa, fb, pb, l, δ, u, fun i => a (t i), hb, hw, ?_⟩
  exact regularSpecialization_frameEmbedding hS atlas c hI Ω diff hd g l l₀ δ u v hl s w
    (fun i => a (t i)) hb hw hc he hi hs'

end HodgeAtoms.Stack
