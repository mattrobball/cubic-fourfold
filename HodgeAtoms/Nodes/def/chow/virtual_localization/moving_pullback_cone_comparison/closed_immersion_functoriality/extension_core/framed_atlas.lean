module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.finite_atlas
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.polynomial_overlap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.subbundle
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open scoped Classical AlgebraicGeometry
open Ideal.extendedReesAlgebra HodgeAtoms.extendedReesAlgebra _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
/-- A choice of compatible affine frames at every point of the sum bundle,
with the two marked deformation charts, gives a finite nested atlas. -/
theorem coneSpecialization_framedAtlas {k : Type} [Field k] {F₀ : StackOver (Spec (.of k))} {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} (hX : IsDeligneMumford X) (hF : IsDeligneMumford F₀.X)
    (hS : IsAlgebraicStack S) (A : RelativeDmCotangentPresentation p)
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (m : K ⟶ A.cotangentObject hX hS)
    (f : StackInGroupoids.Hom F₀.X X) (B : StackFiniteLocallyFreeModule X)
    (dual : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale B) ≅ P.neg.dual)
    (N : StackFiniteLocallyFreeModule F₀.X) (ν : StackConormalSurjection f N)
    {r : ℕ} (Y : AlgebraicVectorBundleTotalSpaceZeroSection F₀.X hF r
      (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback f B)
        (stackFiniteLocallyFree_pullback (𝟙 F₀.X.toSchPseudofunctor) N)))
    (hf : IsClosedImmersion f)
    (π : S.toSchPseudofunctor ⟶ (schemeStack (Spec (.of k))).toSchPseudofunctor) (d : ℤ)
    {W₁ W₂ V₁ V₂ : StackOver (Spec (.of k))}
    {w₁ : StackOver.Hom W₁ V₁} {w₂ : StackOver.Hom W₂ V₂}
    (D₁ : StackDeformationSpace w₁) (D₂ : StackDeformationSpace w₂)
    (CE : ClosedSubstack V₁.X) (CE' : ClosedSubstack V₂.X)
    (embed : StackInGroupoids.Hom D₁.zero.toStack Y.total)
    (z : StackInGroupoids.Hom D₂.zero.toStack Y.total)
    (hN : IsSeparatedDMFiniteType (bundleTotalSpace (W := F₀) hF Y))
    (pt : ∀ η : StackPoints Y.total,
      ∃ (W : RelativeConeEmbeddingChart p) (_ : IsAffine W.P)
        (_ : IsDomain Γ(W.P, ⊤)) (_ : Algebra k Γ(W.P, ⊤))
        (_ : Algebra.FiniteType k Γ(W.P, ⊤)) (_ : Algebra.Smooth k Γ(W.P, ⊤))
        (q : W.P ⟶ Spec (.of k)) (_ : W.toTarget.vcomp π = schemeStackMap q)
        (_ : SmoothOfRelativeDimension d.toNat q)
        (_ : ∀ x, algebraMap k Γ(W.P, ⊤) x = q.appTop ((Scheme.ΓSpecIso (.of k)).inv x))
        (_ : SmoothOfRelativeDimension d.toNat (Spec.map (CommRingCat.ofHom (algebraMap k Γ(W.P, ⊤)))))
        (_ : TauCeti.IsPureDimensional d.toNat (PrimeSpectrum Γ(W.P, ⊤)))
        (I J : Ideal Γ(W.P, ⊤)) (_ : I ≤ J) (n l : ℕ)
        (α : Fin n → Γ(W.P, ⊤)) (β : Fin l → Γ(W.P, ⊤))
        (_ : I = Ideal.span (Set.range α)) (_ : J = I ⊔ Ideal.span (Set.range β))
        (τ : StackInGroupoids.Hom (schemeStack (Spec (.of (MvPolynomial (Fin n ⊕ Fin l)
          (Γ(W.P, ⊤) ⧸ J))))) Y.total),
        IsRepresentableWith (HoldsViaSome @Etale) τ ∧
        (∃ x, StackPoints.ofScheme τ x = η) ∧
        coneSpecialization_overlapData (k := k) hX hF hS A P m f B dual N ν Y W I J α β τ ∧
        let b := τ
        let R := Γ(W.P, ⊤)
        let σ := Fin n
        let δ := Fin l
        let G := CommRingCat.of I.AssociatedGraded
        let G' := CommRingCat.of J.AssociatedGraded
        let π := (toAssociatedGraded I).toRingHom
        let π' := (toAssociatedGraded J).toRingHom
        let P := MvPolynomial σ (R ⧸ I)
        let Q := MvPolynomial (σ ⊕ δ) (R ⧸ J)
        let c₀ := (MvPolynomial.C (σ := σ)).comp (Ideal.Quotient.mk I)
        let c₁ := (MvPolynomial.C (σ := σ ⊕ δ)).comp (Ideal.Quotient.mk J)
        let K : Ideal P := J.map c₀ ⊔ Ideal.span (Set.range MvPolynomial.X)
        let K' : Ideal Q := Ideal.span (Set.range (fun i : σ => MvPolynomial.X (.inl i)))
        let chart := fun {W V : StackOver (Spec (.of k))} {w : StackOver.Hom W V}
          (D : StackDeformationSpace w) (CE : ClosedSubstack V.X)
          {A : Type} [CommRing A] (R : Type) [CommRing R] (J : Ideal R) (f : R →+* A) {Q : Type} [CommRing Q]
          (a : StackInGroupoids.Hom D.zero.toStack Y.total)
          (b : StackInGroupoids.Hom (schemeStack (Spec (.of Q))) Y.total)
          (coord : (Q →+* J.AssociatedGraded) → Prop) =>
        let H := extendedReesAlgebra J
        let t := param J
        let π := Spec.map (CommRingCat.ofHom (algebraMap R H))
        let σ : Spec (.of J.AssociatedGraded) ⟶ Spec (.of H) := Spec.map (CommRingCat.ofHom (symbol J).toRingHom)
        ∃ (u : StackInGroupoids.Hom (schemeStack (Spec (.of H))) D.total.X)
          (_ : IsRepresentableWith (HoldsViaSome @Smooth) u)
          (r : StackInGroupoids.Hom (schemeStack (Spec (.of R))) V.X)
          (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp D.projection.left) ((schemeStackMap π).vcomp r)))
          (p : Spec (.of H) ⟶ 𝔸(PUnit.{1}; (Spec (.of k))))
          (_ : u.vcomp D.parameter = schemeStackMap p)
          (_ : p.appTop (AffineSpace.coord (Spec (.of k)) PUnit.unit) = (Scheme.ΓSpecIso (.of H)).inv t)
          (_ : ∀ (T : Scheme.{0}) (v : T ⟶ Spec (.of R)),
            CE.objects.prop ⟨op T⟩ ((r.app ⟨op T⟩).toFunctor.obj ⟨⟨v⟩⟩) ↔
              ∃ b : T ⟶ Spec (.of A), b ≫ Spec.map (CommRingCat.ofHom f) = v),
          ∃ (c : Q →+* J.AssociatedGraded)
            (g : StackInGroupoids.Hom (schemeStack (Spec (.of J.AssociatedGraded))) D.zero.toStack)
            (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
              (g.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap σ).vcomp u)))
            (_ : IsTwoCartesian g (schemeStackMap (Spec.map (CommRingCat.ofHom c))) a b),
              coord c
        (∀ f : P →+* G, (∀ a, f (c₀ a) = π (algebraMap R _ a)) →
          (∀ i z, tInv I * z = algebraMap R _ (α i) → f (MvPolynomial.X i) = π z) →
          chart D₁ CE (A := G) P K f embed b (fun c =>
            (∀ a, c (c₁ a) = algebraMap P K.AssociatedGraded (c₀ a)) ∧
            (∀ i : σ, ∃ h, c (MvPolynomial.X (.inl i)) =
              Ideal.AssociatedGraded.mk K 1 ⟨MvPolynomial.X i, h⟩) ∧
            (∀ j : δ, ∃ h, c (MvPolynomial.X (.inr j)) =
              Ideal.AssociatedGraded.mk K 1 ⟨c₀ (β j), h⟩))) ∧
        (∀ g : Q →+* G', (∀ a, g (c₁ a) = π' (algebraMap R _ a)) →
          (∀ i z, tInv J * z = algebraMap R _ (Sum.elim α β i) → g (MvPolynomial.X i) = π' z) →
          chart D₂ CE' (A := G') Q K' g z b (fun c =>
            (∀ a, c (c₁ a) = algebraMap Q K'.AssociatedGraded (c₁ a)) ∧
            (∀ i : σ, ∃ h, c (MvPolynomial.X (.inl i)) =
              Ideal.AssociatedGraded.mk K' 1 ⟨MvPolynomial.X (.inl i), h⟩) ∧
            (∀ j : δ, c (MvPolynomial.X (.inr j)) =
              algebraMap Q K'.AssociatedGraded (MvPolynomial.X (.inr j))))))  :
      ∃ (M : Type) (_ : Fintype M) (U : M → Scheme.{0}) (_ : ∀ m, IsNoetherian (U m))
      (τ : ∀ m, StackInGroupoids.Hom (schemeStack (U m)) Y.total)
      (_ : ∀ m, IsRepresentableWith (HoldsViaSome @Etale) (τ m))
      (_ : ∀ η : StackPoints Y.total, ∃ (m : M) (x : U m), StackPoints.ofScheme (τ m) x = η)
      (R : M → CommRingCat.{0}) (_ : ∀ m, IsDomain (R m))
      (_ : ∀ m, Algebra k (R m)) (_ : ∀ m, Algebra.FiniteType k (R m))
      (I J : ∀ m, Ideal (R m)) (_ : ∀ m, I m ≤ J m)
      (σ δ : M → Type) (_ : ∀ m, Fintype (σ m)) (_ : ∀ m, Fintype (δ m))
      (α : ∀ m, σ m → R m) (β : ∀ m, δ m → R m)
      (_ : ∀ m, I m = Ideal.span (Set.range (α m)))
      (_ : ∀ m, J m = I m ⊔ Ideal.span (Set.range (β m)))
      (G G' : M → CommRingCat.{0})
      (π : ∀ m, (I m).extendedReesAlgebra →+* G m)
      (π' : ∀ m, (J m).extendedReesAlgebra →+* G' m)
      (_ : ∀ m, Function.Surjective (π m)) (_ : ∀ m, Function.Surjective (π' m))
      (_ : ∀ m, RingHom.ker (π m) = Ideal.span {tInv (I m)})
      (_ : ∀ m, RingHom.ker (π' m) = Ideal.span {tInv (J m)}),
      let Q := fun m => MvPolynomial (σ m ⊕ δ m) (R m ⧸ J m)
      let V := fun m => Spec (.of (Q m))
      ∃ (q : ∀ m, V m ⟶ U m) (_ : ∀ m, IsLocallyNoetherian (V m))
        (_ : ∀ m, Smooth (q m)) (_ : ∀ m, GeometricallyIntegral (q m))
      (_ : ∀ m, (U m).Over (Spec (.of k))) (_ : ∀ m, (V m).Over (Spec (.of k)))
      (_ : ∀ m, LocallyOfFiniteType (U m ↘ Spec (.of k)))
      (_ : ∀ m, LocallyOfFiniteType (V m ↘ Spec (.of k)))
      (_ : ∀ m, (q m).IsOver (Spec (.of k)))
      (r : M → ℕ) (_ : ∀ m, PureRelativeDimension (r m) (q m))
        (_ : ∀ m, TauCeti.IsPureDimensional (d.toNat + r m) (PrimeSpectrum (R m))),
      (∀ m,
        let b := (schemeStackMap (q m)).vcomp (τ m)
        let R := R m
        let I := I m
        let J := J m
        let α := α m
        let β := β m
        let σ := σ m
        let δ := δ m
        let G := G m
        let G' := G' m
        let π := π m
        let π' := π' m
        let P := MvPolynomial σ (R ⧸ I)
        let Q := MvPolynomial (σ ⊕ δ) (R ⧸ J)
        let c₀ := (MvPolynomial.C (σ := σ)).comp (Ideal.Quotient.mk I)
        let c₁ := (MvPolynomial.C (σ := σ ⊕ δ)).comp (Ideal.Quotient.mk J)
        let K : Ideal P := J.map c₀ ⊔ Ideal.span (Set.range MvPolynomial.X)
        let K' : Ideal Q := Ideal.span (Set.range (fun i : σ => MvPolynomial.X (.inl i)))
        let chart := fun {W V : StackOver (Spec (.of k))} {w : StackOver.Hom W V}
          (D : StackDeformationSpace w) (CE : ClosedSubstack V.X)
          {A : Type} [CommRing A] (R : Type) [CommRing R] (J : Ideal R) (f : R →+* A) {Q : Type} [CommRing Q]
          (a : StackInGroupoids.Hom D.zero.toStack Y.total)
          (b : StackInGroupoids.Hom (schemeStack (Spec (.of Q))) Y.total)
          (coord : (Q →+* J.AssociatedGraded) → Prop) =>
        let H := extendedReesAlgebra J
        let t := param J
        let π := Spec.map (CommRingCat.ofHom (algebraMap R H))
        let σ : Spec (.of J.AssociatedGraded) ⟶ Spec (.of H) := Spec.map (CommRingCat.ofHom (symbol J).toRingHom)
        ∃ (u : StackInGroupoids.Hom (schemeStack (Spec (.of H))) D.total.X)
          (_ : IsRepresentableWith (HoldsViaSome @Smooth) u)
          (r : StackInGroupoids.Hom (schemeStack (Spec (.of R))) V.X)
          (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp D.projection.left) ((schemeStackMap π).vcomp r)))
          (p : Spec (.of H) ⟶ 𝔸(PUnit.{1}; (Spec (.of k))))
          (_ : u.vcomp D.parameter = schemeStackMap p)
          (_ : p.appTop (AffineSpace.coord (Spec (.of k)) PUnit.unit) = (Scheme.ΓSpecIso (.of H)).inv t)
          (_ : ∀ (T : Scheme.{0}) (v : T ⟶ Spec (.of R)),
            CE.objects.prop ⟨op T⟩ ((r.app ⟨op T⟩).toFunctor.obj ⟨⟨v⟩⟩) ↔
              ∃ b : T ⟶ Spec (.of A), b ≫ Spec.map (CommRingCat.ofHom f) = v),
          ∃ (c : Q →+* J.AssociatedGraded)
            (g : StackInGroupoids.Hom (schemeStack (Spec (.of J.AssociatedGraded))) D.zero.toStack)
            (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
              (g.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap σ).vcomp u)))
            (_ : IsTwoCartesian g (schemeStackMap (Spec.map (CommRingCat.ofHom c))) a b),
              coord c
        (∀ f : P →+* G, (∀ a, f (c₀ a) = π (algebraMap R _ a)) →
          (∀ i z, tInv I * z = algebraMap R _ (α i) → f (MvPolynomial.X i) = π z) →
          chart D₁ CE (A := G) P K f embed b (fun c =>
            (∀ a, c (c₁ a) = algebraMap P K.AssociatedGraded (c₀ a)) ∧
            (∀ i : σ, ∃ h, c (MvPolynomial.X (.inl i)) =
              Ideal.AssociatedGraded.mk K 1 ⟨MvPolynomial.X i, h⟩) ∧
            (∀ j : δ, ∃ h, c (MvPolynomial.X (.inr j)) =
              Ideal.AssociatedGraded.mk K 1 ⟨c₀ (β j), h⟩))) ∧
        (∀ g : Q →+* G', (∀ a, g (c₁ a) = π' (algebraMap R _ a)) →
          (∀ i z, tInv J * z = algebraMap R _ (Sum.elim α β i) → g (MvPolynomial.X i) = π' z) →
          chart D₂ CE' (A := G') Q K' g z b (fun c =>
            (∀ a, c (c₁ a) = algebraMap Q K'.AssociatedGraded (c₁ a)) ∧
            (∀ i : σ, ∃ h, c (MvPolynomial.X (.inl i)) =
              Ideal.AssociatedGraded.mk K' 1 ⟨MvPolynomial.X (.inl i), h⟩) ∧
            (∀ j : δ, c (MvPolynomial.X (.inr j)) =
              algebraMap Q K'.AssociatedGraded (MvPolynomial.X (.inr j)))))) ∧
      let obj := fun m {S : Scheme.{0}} (a : S ⟶ U m) =>
        ((τ m).app (.mk (op S))).toFunctor.obj (show ULift.{1} (Discrete (S ⟶ U m)) from ⟨⟨a⟩⟩)
      (∀ (L : Type) [Field L] (m n : M) (a : Spec (.of L) ⟶ V m) (b : Spec (.of L) ⟶ V n),
        Nonempty (obj m (a ≫ q m) ≅ obj n (b ≫ q n)) →
        ∃ (S : CommRingCat.{0}) (_ : IsDomain S) (I' J' : Ideal S)
          (f : R m ⟶ S) (g : R n ⟶ S),
          Smooth (Spec.map f) ∧ Smooth (Spec.map g) ∧
          (I m).map f.hom = I' ∧ (J m).map f.hom = J' ∧
          (I n).map g.hom = I' ∧ (J n).map g.hom = J' ∧
          ∃ (L' : Type) (_ : Field L') (r : Spec (.of L') ⟶ Spec (.of L)) (y : S →+* L'),
            let A := (Spec.preimage (r ≫ a)).hom
            let B := (Spec.preimage (r ≫ b)).hom
            (∀ z : R m, A (MvPolynomial.C (Ideal.Quotient.mk (J m) z)) = y (f z)) ∧
            (∀ z : R n, B (MvPolynomial.C (Ideal.Quotient.mk (J n) z)) = y (g z)) ∧
            (∀ j : σ n, ∃ h : σ m → S,
              g (α n j) - ∑ i, h i * f (α m i) ∈ J' * I' ∧
              B (MvPolynomial.X (.inl j)) = ∑ i, y (h i) * A (MvPolynomial.X (.inl i))) ∧
            (∀ j : δ n, ∃ h : δ m → S,
              g (β n j) - ∑ i, h i * f (β m i) ∈ I' ⊔ J' ^ 2 ∧
              B (MvPolynomial.X (.inr j)) = ∑ i, y (h i) * A (MvPolynomial.X (.inr i)))) := by
  classical
  choose W aff dom alg ft sm q hq sq compat sq' dim I J le n l α β ha hb τ het cov data diag using pt
  let R := fun η => Γ((W η).P, ⊤)
  let σ := fun η => Fin (n η)
  let δ := fun η => Fin (l η)
  refine coneSpecialization_finiteAtlas D₁ D₂ CE CE' embed z hN d R I J le σ δ α β ha hb dim τ het
    (fun η => ⟨η,cov η⟩) ?_ ?_
  · intro η
    have e : (show (schemeStack _).toSchPseudofunctor ⟶ Y.total.toSchPseudofunctor from τ η) ≅
        (schemeStackMap (𝟙 _)).vcomp (τ η) := by
      rw [schemeStackMap_id_eq]
      exact (λ_ _).symm
    constructor
    · intro g gc gx
      obtain ⟨u,hu,r,hr,p',hp,ht,cut,c,y,hy,cart,coord⟩ := (diag η).1 g gc gx
      exact ⟨u,hu,r,hr,p',hp,ht,cut,c,y,hy,isTwoCartesian_of_iso_bottom e cart,coord⟩
    · intro g gc gx
      obtain ⟨u,hu,r,hr,p',hp,ht,cut,c,y,hy,cart,coord⟩ := (diag η).2 g gc gx
      exact ⟨u,hu,r,hr,p',hp,ht,cut,c,y,hy,isTwoCartesian_of_iso_bottom e cart,coord⟩
  · intro obj L field i j a b h
    exact coneSpecialization_polynomialOverlap hX hF hS A P m f B dual N ν Y hf π d.toNat
      (W i) (I i) (J i) (α i) (β i) (τ i) (data i) (ha i) (q i) (hq i)
      (W j) (I j) (J j) (α j) (β j) (τ j) (data j) (ha j) (q j) (hq j) (compat j) L a b h

end HodgeAtoms.Stack
