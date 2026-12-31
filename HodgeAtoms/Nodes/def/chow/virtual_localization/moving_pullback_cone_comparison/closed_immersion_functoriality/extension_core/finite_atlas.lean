module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.polynomial_space
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.finite_charts
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_nested_charts
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Classical AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open Ideal.extendedReesAlgebra HodgeAtoms.extendedReesAlgebra _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
/-- A covering family of calibrated polynomial charts of the expected dimension,
with the two graded equations and smooth overlap relations, supplies the finite
deformation atlas using identity auxiliary projections. -/
theorem coneSpecialization_finiteAtlas {k : Type} [Field k]
    {W₁ W₂ V₁ V₂ N : StackOver (Spec (.of k))}
    {w₁ : StackOver.Hom W₁ V₁} {w₂ : StackOver.Hom W₂ V₂}
    (D₁ : StackDeformationSpace w₁) (D₂ : StackDeformationSpace w₂)
    (CE : ClosedSubstack V₁.X) (CE' : ClosedSubstack V₂.X)
    (embed : StackInGroupoids.Hom D₁.zero.toStack N.X)
    (z : StackInGroupoids.Hom D₂.zero.toStack N.X)
    (hN : IsSeparatedDMFiniteType N) (d : ℤ)
    {M : Type*} (R : M → CommRingCat.{0}) [∀ m, IsDomain (R m)]
    [∀ m, Algebra k (R m)] [∀ m, Algebra.FiniteType k (R m)]
    (I J : ∀ m, Ideal (R m)) (le : ∀ m, I m ≤ J m)
    (σ δ : M → Type) [∀ m, Fintype (σ m)] [∀ m, Fintype (δ m)]
    (α : ∀ m, σ m → R m) (β : ∀ m, δ m → R m)
    (ha : ∀ m, I m = Ideal.span (Set.range (α m)))
    (hb : ∀ m, J m = I m ⊔ Ideal.span (Set.range (β m)))
    (dim : ∀ m, TauCeti.IsPureDimensional d.toNat (PrimeSpectrum (R m))) :
    let G := fun m => CommRingCat.of (I m).AssociatedGraded
    let G' := fun m => CommRingCat.of (J m).AssociatedGraded
    let π := fun m => (toAssociatedGraded (I m)).toRingHom
    let π' := fun m => (toAssociatedGraded (J m)).toRingHom
    let V := fun m => Spec (.of (MvPolynomial (σ m ⊕ δ m) (R m ⧸ J m)))
    ∀ (τ : ∀ m, StackInGroupoids.Hom (schemeStack (V m)) N.X)
      (_ : ∀ m, IsRepresentableWith (HoldsViaSome @Etale) (τ m))
      (_ : ∀ η : StackPoints N.X, ∃ m x, StackPoints.ofScheme (τ m) x = η),
      (∀ m,
        let b := (schemeStackMap (𝟙 (V m))).vcomp (τ m)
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
          (a : StackInGroupoids.Hom D.zero.toStack N.X)
          (b : StackInGroupoids.Hom (schemeStack (Spec (.of Q))) N.X)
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
              algebraMap Q K'.AssociatedGraded (MvPolynomial.X (.inr j)))))) →
      (
        let obj := fun m {S : Scheme.{0}} (a : S ⟶ V m) =>
          ((τ m).app (.mk (op S))).toFunctor.obj (show ULift.{1} (Discrete (S ⟶ V m)) from ⟨⟨a⟩⟩)
        (∀ (L : Type) [Field L] (m n : M) (a : Spec (.of L) ⟶ V m) (b : Spec (.of L) ⟶ V n),
          Nonempty (obj m (a) ≅ obj n (b)) →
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
                B (MvPolynomial.X (.inr j)) = ∑ i, y (h i) * A (MvPolynomial.X (.inr i))))) →
      ∃ (M : Type) (_ : Fintype M) (U : M → Scheme.{0}) (_ : ∀ m, IsNoetherian (U m))
      (τ : ∀ m, StackInGroupoids.Hom (schemeStack (U m)) N.X)
      (_ : ∀ m, IsRepresentableWith (HoldsViaSome @Etale) (τ m))
      (_ : ∀ η : StackPoints N.X, ∃ (m : M) (x : U m), StackPoints.ofScheme (τ m) x = η)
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
          (a : StackInGroupoids.Hom D.zero.toStack N.X)
          (b : StackInGroupoids.Hom (schemeStack (Spec (.of Q))) N.X)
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
  intro G G' π π' V τ het cov diag ov
  obtain ⟨n, j, cover⟩ := coneSpecialization_finiteCharts hN.2.2 V τ het cov
  have space := fun i : Fin n => coneSpecialization_polynomialSpace k (J (j i)) (σ (j i) ⊕ δ (j i))
  let inst := fun i => (space i).choose
  have noeth : ∀ i, IsNoetherian (V (j i)) := fun i => (space i).choose_spec.2.1
  refine ⟨Fin n, inferInstance, fun i => V (j i), noeth, fun i => τ (j i),
    fun i => het (j i), cover, fun i => R (j i), fun _ => inferInstance,
    fun _ => inferInstance, fun _ => inferInstance, fun i => I (j i), fun i => J (j i),
    fun i => le (j i), fun i => σ (j i), fun i => δ (j i), fun _ => inferInstance,
    fun _ => inferInstance, fun i => α (j i), fun i => β (j i), fun i => ha (j i),
    fun i => hb (j i), fun i => G (j i), fun i => G' (j i), fun i => π (j i),
    fun i => π' (j i), fun i => toAssociatedGraded_surjective (I (j i)),
    fun i => toAssociatedGraded_surjective (J (j i)), fun i => ker_toAssociatedGraded (I (j i)),
    fun i => ker_toAssociatedGraded (J (j i)), fun i => 𝟙 (V (j i)), fun i => ?_,
    fun i => (space i).choose_spec.2.2.1, fun i => (space i).choose_spec.2.2.2.1,
    inst, inst, fun i => (space i).choose_spec.1, fun i => (space i).choose_spec.1,
    fun i => ?_, fun _ => 0, fun i => (space i).choose_spec.2.2.2.2,
    fun i => dim (j i), fun i => diag (j i), ?_⟩
  · exact (noeth i).toIsLocallyNoetherian
  · let _ := inst i
    infer_instance
  · intro obj L field m n a b h
    rw [Category.comp_id, Category.comp_id] at h
    exact ov L (j m) (j n) a b h

end HodgeAtoms.Stack
