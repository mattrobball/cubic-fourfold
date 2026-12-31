module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_chart_point
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_descent
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.factor_chart

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- On the stabilized chart modulo the centre, membership in the upper cone
is exactly factorization through the upper graded algebra. -/
theorem regularSpecialization_upperAffineTest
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
    {A R D Z : Type} [AddCommGroup A] [Module Γ(z.base, ⊤) A]
    [Module.Finite Γ(z.base, ⊤) A] [Module.Projective Γ(z.base, ⊤) A]
    [CommRing R] [Module R A] [AddCommGroup D] [Module R D] [CommRing Z] [Algebra R Z]
    (l : M₁.carrier.val.obj (op z) ≃ₗ[Γ(z.base, ⊤)] Module.Dual Γ(z.base, ⊤) A)
    (k : R ≃+* Γ(z.base, ⊤))
    {P : StackInGroupoids.{0}} {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'} {d : ℕ}
    (hg : IsClosedImmersion g)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d M₁)
    (U : AlgebraicVectorBundleTotalSpaceZeroSection X' hX' d (stackFiniteLocallyFree_pullback g M₁))
    (t : StackInGroupoids.Hom U.total V.total) (f : StackInGroupoids.Hom U.total P)
    (π : StackInGroupoids.Hom P V.total) (Z₀ : ClosedSubstack P)
    (ht : t.vcomp V.proj = U.proj.vcomp g)
    (hs : ∀ y : U.total.toSchPseudofunctor.CoGrothendieck,
      HEq (V.universal.1 (op ((map t).obj y))) (U.universal.1 (op y)))
    (hf : f.IsFiberwiseEquiv)
    (ei : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (f.vcomp π) t))
    (hz : ∀ y : U.total.toSchPseudofunctor.CoGrothendieck,
      (Z₀.inverseImage f).objects.prop ⟨op y.base⟩ y.fiber ↔
        conePointSieve (stackFiniteLocallyFree_pullbackMap g δ) Good ((map U.proj).obj y)
          (U.universal.1 (op y)) ∈ Scheme.fppfTopology y.base)
    (F : SymmetricAlgebra R (A × D) →ₐ[R] Z)
    (hF : Function.Surjective F)
    (test : ∀ {x : X'.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ W.point) [IsAffine x.base],
      let y := (Pseudofunctor.CoGrothendieck.map g).obj x
      let ψ := (Pseudofunctor.CoGrothendieck.map g).map φ ≫ α
      letI := (ψ.base.appTop.hom.comp k.toRingHom).toAlgebra
      ∃ L : M₁.carrier.val.obj (op y) ≃+ (A →ₗ[R] Γ(y.base, ⊤)),
        (∀ (m : M₁.carrier.val.obj (op z)) (r : Γ(y.base, ⊤)) a,
          L (r • (show M₁.carrier.val.obj (op y) from M₁.carrier.val.map ψ.op m)) a =
            r * ψ.base.appTop (l m a)) ∧
        ∀ (m : M₁.carrier.val.obj (op y)) (q : D →ₗ[R] Γ(y.base, ⊤)),
          ConePointEquationAt W w (stackFiniteLocallyFree_pullbackMap g δ) s φ m ↔
          ∃ h : Z →ₐ[R] Γ(y.base, ⊤), h.comp F = SymmetricAlgebra.lift ((-L m).coprod q)) :
    let Y := (MorphismProperty.Over.forget _ _ z.base).obj
      ((totalSpaceScheme z.base).obj (M₁.pullback z))
    letI := (Y.hom.appTop.hom.comp k.toRingHom).toAlgebra
    letI : IsAffineHom Y.hom := ((totalSpaceScheme z.base).obj (M₁.pullback z)).prop
    letI := isAffine_of_isAffineHom Y.hom
    ∀ (v : StackInGroupoids.Hom (schemeStack Y.left) V.total)
      (e : SymmetricAlgebra R A ≃ₐ[R] Γ(Y.left, ⊤)),
      (∀ (S : Scheme.{0}) (w : S ⟶ Y.left),
        let y : V.total.toSchPseudofunctor.CoGrothendieck :=
          ⟨S, (v.app ⟨op S⟩).toFunctor.obj ⟨⟨w⟩⟩⟩
        ∃ (a : (map V.proj).obj y ⟶ z) (φ : Over.mk a.base ⟶ Y),
          φ.left = w ∧ V.universal.1 (op y) = bundleChartSection M₁ a φ) →
        (∀ {x : X.toSchPseudofunctor.CoGrothendieck} (a : x ⟶ z)
        (φ : Over.mk a.base ⟶ Y),
        letI := (a.base.appTop.hom.comp k.toRingHom).toAlgebra
        ∀ E : M₁.carrier.val.obj (op x) ≃+ (A →ₗ[R] Γ(x.base, ⊤)),
          (∀ (m : M₁.carrier.val.obj (op z)) (r : Γ(x.base, ⊤)) b,
            E (r • (show M₁.carrier.val.obj (op x) from M₁.carrier.val.map a.op m)) b =
              r * a.base.appTop (l m b)) →
          ∀ b, -(E (bundleChartSection M₁ a φ) b) = φ.left.appTop (e (SymmetricAlgebra.ι R A b))) →
        let g₀ := (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R (A × D)).comp
          (LinearMap.inl R A D))).comp e.symm.toAlgHom
        let r := Spec.map (CommRingCat.ofHom g₀.toRingHom) ≫ Y.left.isoSpec.inv
        ∀ {S' : Type} [CommRing S'] (σ : SymmetricAlgebra R (A × D) →+* S')
          (_ : Function.Surjective σ) (b : S' →+* Z) (_ : b.comp σ = F.toRingHom)
          (p : StackInGroupoids.Hom (schemeStack (Spec (.of S'))) P),
          Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (p.vcomp π)
            ((schemeStackMap (Spec.map (CommRingCat.ofHom σ) ≫ r)).vcomp v)) →
          (∀ (S : Scheme.{0}) [IsAffine S] (y : S ⟶ Spec (.of S')),
            ∃ u : S ⟶ W.U, u ≫ α.base = ((y ≫ Spec.map (CommRingCat.ofHom σ)) ≫ r) ≫ Y.hom) →
          ∀ (S : Scheme.{0}) [IsAffine S] (y : S ⟶ Spec (.of S')),
            Z₀.objects.prop ⟨op S⟩ ((p.app ⟨op S⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
              ∃ q : S ⟶ Spec (.of Z), q ≫ Spec.map (CommRingCat.ofHom b) = y := by
  intro Y
  let := (Y.hom.appTop.hom.comp k.toRingHom).toAlgebra
  let : IsAffineHom Y.hom := ((totalSpaceScheme z.base).obj (M₁.pullback z)).prop
  let := isAffine_of_isAffineHom Y.hom
  intro v e ev he g₀ r S' _ σ hσ b hb p hp hu S hS y
  let j := Spec.map (CommRingCat.ofHom σ)
  let y₀ := (p.app ⟨op S⟩).toFunctor.obj ⟨⟨y⟩⟩
  obtain ⟨a, φ, hφ, ha⟩ := ev S ((y ≫ j) ≫ r)
  obtain ⟨u, h⟩ := hu S y
  have hu' : u ≫ α.base = a.base :=
    h.trans ((congrArg (fun q => q ≫ Y.hom) hφ.symm).trans (Over.w φ))
  obtain ⟨hp⟩ := hp
  have hmap : (π.app ⟨op S⟩).toFunctor.obj y₀ ⟶
      (v.app ⟨op S⟩).toFunctor.obj ⟨⟨(y ≫ j) ≫ r⟩⟩ := by
    rw [Category.assoc]
    exact (hp.hom.as.app ⟨op S⟩).toNatTrans.app ⟨⟨y⟩⟩
  obtain ⟨w₀, β, ψ, hψ, hm, hZ⟩ :=
    regularSpecialization_upperChartPoint g hg V U t f π Z₀ ht hs hf ei α y₀ _ hmap a φ ha u hu'
  let x := (map U.proj).obj ⟨S, w₀⟩
  let : IsAffine x.base := hS
  let a' := (map g).map β ≫ α
  let : Algebra R Γ(S, ⊤) := (a'.base.appTop.hom.comp k.toRingHom).toAlgebra
  obtain ⟨E, hE, htest⟩ := regularSpecialization_pulledDescent p' g M₁ M₀ δ Good W n w s hw lift
    α l k F hF test β
  have hw' := hψ.trans hφ
  have hσ' := AlgebraicGeometry.IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom σ) hσ
  have hcomp : Spec.map (CommRingCat.ofHom F.toRingHom) = Spec.map (CommRingCat.ofHom b) ≫ j := by
    rw [← hb]
    exact Spec.map_comp (CommRingCat.ofHom σ) (CommRingCat.ofHom b)
  refine (hZ.trans (hz ⟨S, w₀⟩)).trans (Iff.trans (b := ∃ q : S ⟶ Spec (.of Z), q ≫ Spec.map (CommRingCat.ofHom F.toRingHom) = y ≫ j) ?_ ?_)
  · exact regularSpecialization_factorChart e F (y ≫ j) (E (U.universal.1 (op ⟨S, w₀⟩))) _
      (by
        intro b₀
        have hbase : ((y ≫ j) ≫ r) ≫ Y.hom = a'.base :=
          (congrArg (fun q => q ≫ Y.hom) hw'.symm).trans (Over.w ψ)
        have hh := congrArg (fun q => Scheme.Hom.appTop q) hbase
        rw [Scheme.Hom.comp_appTop] at hh
        exact ConcreteCategory.congr_hom hh (k b₀))
      (by
        intro b₀
        have hh := he a' ψ E hE b₀
        rw [hw', ← hm] at hh
        exact hh)
      (htest (U.universal.1 (op ⟨S, w₀⟩)))
  · exact exists_congr fun q => by rw [hcomp, ← Category.assoc, cancel_mono]
end HodgeAtoms.Stack
