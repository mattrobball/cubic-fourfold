module

public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_chart
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import Mathlib.Algebra.MvPolynomial.CommRing
public import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading.extended_rees_finite_type
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.left_coordinates
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.right_coordinates
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.rees_constant
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coordinate_family

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Classical AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open Ideal.extendedReesAlgebra HodgeAtoms.extendedReesAlgebra _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
/-- Assemble local nested charts from the affine conormal coordinates and
the changes of generators over smooth ambient refinements. -/
theorem coneSpecialization_localFamily {K₀ : Type} [Field K₀]
    {W₁ W₂ V₁ V₂ : StackOver (Spec (.of K₀))}
    {w₁ : StackOver.Hom W₁ V₁} {w₂ : StackOver.Hom W₂ V₂}
    (D₁ : StackDeformationSpace w₁) (D₂ : StackDeformationSpace w₂)
    (CE : ClosedSubstack V₁.X) (CE' : ClosedSubstack V₂.X)
    {N : StackInGroupoids.{0}} (embed : StackInGroupoids.Hom D₁.zero.toStack N)
    (z : StackInGroupoids.Hom D₂.zero.toStack N)
    {M : Type} (U : M → Scheme.{0})
    (τ : ∀ m, StackInGroupoids.Hom (schemeStack (U m)) N)
    (R : M → CommRingCat.{0}) [∀ m, IsDomain (R m)]
    [∀ m, Algebra K₀ (R m)] [∀ m, Algebra.FiniteType K₀ (R m)]
    (I J : ∀ m, Ideal (R m)) (le : ∀ m, I m ≤ J m)
    (σ δ : M → Type) [∀ m, Fintype (σ m)] [∀ m, Fintype (δ m)]
    (α : ∀ m, σ m → R m) (β : ∀ m, δ m → R m)
    (ha : ∀ m, I m = Ideal.span (Set.range (α m)))
    (hb : ∀ m, J m = I m ⊔ Ideal.span (Set.range (β m)))
    (G G' : M → CommRingCat.{0})
    (π : ∀ m, (I m).extendedReesAlgebra →+* G m)
    (π' : ∀ m, (J m).extendedReesAlgebra →+* G' m)
    (sur : ∀ m, Function.Surjective (π m)) (sur' : ∀ m, Function.Surjective (π' m))
    (ker : ∀ m, RingHom.ker (π m) = Ideal.span {tInv (I m)})
    (ker' : ∀ m, RingHom.ker (π' m) = Ideal.span {tInv (J m)}) :
    let Q := fun m => MvPolynomial (σ m ⊕ δ m) (R m ⧸ J m)
    let V := fun m => Spec (.of (Q m))
    ∀ q : ∀ m, V m ⟶ U m,
    let A : ∀ m, Ideal (G m) := fun m => (nestedIdeal (I m) (J m)).map (π m)
    let A' : ∀ m, Ideal (G' m) := fun m => (initialIdeal (I m) (J m)).map (π' m)
    let ambient := fun {W V : StackOver (Spec (.of K₀))} {w : StackOver.Hom W V}
      (D : StackDeformationSpace w) (CE : ClosedSubstack V.X)
      {A : Type} [CommRing A] (K : Ideal A) {Q : Type} [CommRing Q]
      (a : StackInGroupoids.Hom D.zero.toStack N)
      (b : StackInGroupoids.Hom (schemeStack (Spec (.of Q))) N)
      (coord : ∀ (P : CommRingCat.{0}) (J : Ideal P), (P →+* A) → (Q →+* J.AssociatedGraded) → Prop) =>
      ∃ (R : CommRingCat.{0}) (J : Ideal R) (f : R →+* A)
        (_ : Function.Surjective f) (_ : J.map f = K) (_h : J ≤ K.comap f),
    let H := extendedReesAlgebra J
    let t := param J
    let π := Spec.map (CommRingCat.ofHom (algebraMap R H))
    let σ : Spec (.of J.AssociatedGraded) ⟶ Spec (.of H) := Spec.map (CommRingCat.ofHom (symbol J).toRingHom)
    ∃ (u : StackInGroupoids.Hom (schemeStack (Spec (.of H))) D.total.X)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) u)
      (r : StackInGroupoids.Hom (schemeStack (Spec (.of R))) V.X)
      (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp D.projection.left) ((schemeStackMap π).vcomp r)))
      (p : Spec (.of H) ⟶ 𝔸(PUnit.{1}; (Spec (.of K₀))))
      (_ : u.vcomp D.parameter = schemeStackMap p)
      (_ : p.appTop (AffineSpace.coord (Spec (.of K₀)) PUnit.unit) = (Scheme.ΓSpecIso (.of H)).inv t)
      (_ : ∀ (T : Scheme.{0}) (v : T ⟶ Spec (.of R)),
        CE.objects.prop ⟨op T⟩ ((r.app ⟨op T⟩).toFunctor.obj ⟨⟨v⟩⟩) ↔
          ∃ b : T ⟶ Spec (.of A), b ≫ Spec.map (CommRingCat.ofHom f) = v),
      ∃ (c : Q →+* J.AssociatedGraded)
        (g : StackInGroupoids.Hom (schemeStack (Spec (.of J.AssociatedGraded))) D.zero.toStack)
        (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (g.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap σ).vcomp u)))
        (_ : IsTwoCartesian g (schemeStackMap (Spec.map (CommRingCat.ofHom c))) a b),
          coord R J f c
    (∀ m, ambient D₁ CE (A m) embed ((schemeStackMap (q m)).vcomp (τ m)) (fun P K f c =>
      (∀ r, ∃ b : P, f b = π m (algebraMap (R m) (I m).extendedReesAlgebra r) ∧
        c (MvPolynomial.C (Ideal.Quotient.mk (J m) r)) = algebraMap P K.AssociatedGraded b) ∧
      (∀ i, ∃ (b : P) (_hb : b ∈ K), (∀ z, tInv (I m) * z =
        algebraMap (R m) (I m).extendedReesAlgebra (α m i) → f b = π m z) ∧
        c (MvPolynomial.X (.inl i)) = Ideal.AssociatedGraded.mk K 1 ⟨b, by simpa using _hb⟩) ∧
      (∀ j, ∃ (b : P) (_hb : b ∈ K), f b = π m (algebraMap (R m) (I m).extendedReesAlgebra (β m j)) ∧
        c (MvPolynomial.X (.inr j)) = Ideal.AssociatedGraded.mk K 1 ⟨b, by simpa using _hb⟩))) →
    (∀ m, ambient D₂ CE' (A' m) z ((schemeStackMap (q m)).vcomp (τ m)) (fun P K f c =>
      (∀ r, ∃ b : P, f b = π' m (algebraMap (R m) (J m).extendedReesAlgebra r) ∧
        c (MvPolynomial.C (Ideal.Quotient.mk (J m) r)) = algebraMap P K.AssociatedGraded b) ∧
      (∀ i, ∃ (b : P) (_hb : b ∈ K), (∀ z, tInv (J m) * z =
        algebraMap (R m) (J m).extendedReesAlgebra (α m i) → f b = π' m z) ∧
        c (MvPolynomial.X (.inl i)) = Ideal.AssociatedGraded.mk K 1 ⟨b, by simpa using _hb⟩) ∧
      (∀ j, ∃ b : P, (∀ z, tInv (J m) * z =
        algebraMap (R m) (J m).extendedReesAlgebra (β m j) → f b = π' m z) ∧
        c (MvPolynomial.X (.inr j)) = algebraMap P K.AssociatedGraded b))) →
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
            B (MvPolynomial.X (.inr j)) = ∑ i, y (h i) * A (MvPolynomial.X (.inr i)))) →
    let B : M → CommRingCat.{0} := fun m => CommRingCat.of (nestedIdeal (I m) (J m)).extendedReesAlgebra
    let u : ∀ m, B m := fun m => tInv (nestedIdeal (I m) (J m))
    let v : ∀ m, B m := fun m => algebraMap (I m).extendedReesAlgebra (B m) (tInv (I m))
    let L : ∀ m, Ideal (B m) := fun m => (Ideal.span {u m, v m} : Ideal (B m))
    let T : M → Scheme.{0} := fun m => Spec (.of (B m ⧸ L m))
    let l : ∀ m, T m ⟶ Spec (B m) := fun m => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (L m)))
    let leftMap := fun m => exists_reesQuotient (π m) (sur m) (tInv (I m)) (ker m)
      (nestedIdeal (I m) (J m))
    let rightMap := fun m => exists_reesQuotient (π' m) (sur' m) (tInv (J m)) (ker' m)
      (initialIdeal (I m) (J m))
    let sw := fun m => exists_nestedSwap (I m) (J m) (le m)
    let φ : ∀ m, B m ⟶ CommRingCat.of (A m).extendedReesAlgebra :=
      fun m => CommRingCat.ofHom (leftMap m).choose
    let ψ : ∀ m, B m ⟶ CommRingCat.of (A' m).extendedReesAlgebra :=
      fun m => CommRingCat.ofHom ((rightMap m).choose.comp (sw m).choose.toRingHom)
    let diagram := fun {W V : StackOver (Spec (.of K₀))} {w : StackOver.Hom W V}
      (D : StackDeformationSpace w) (CE : ClosedSubstack V.X)
      {A : Type} [CommRing A] (K : Ideal A) {U : Scheme.{0}}
      (a : StackInGroupoids.Hom D.zero.toStack N)
      (b : StackInGroupoids.Hom (schemeStack U) N)
      (i : Spec (.of K.AssociatedGraded) ⟶ U) =>
      ∃ (R : CommRingCat.{0}) (J : Ideal R) (f : R →+* A)
        (_ : Function.Surjective f) (_ : J.map f = K) (h : J ≤ K.comap f),
    let H := extendedReesAlgebra J
    let t := param J
    let π := Spec.map (CommRingCat.ofHom (algebraMap R H))
    let σ : Spec (.of J.AssociatedGraded) ⟶ Spec (.of H) := Spec.map (CommRingCat.ofHom (symbol J).toRingHom)
    let ι : Spec (.of K.AssociatedGraded) ⟶ Spec (.of J.AssociatedGraded) :=
      Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map f h))
    ∃ (u : StackInGroupoids.Hom (schemeStack (Spec (.of H))) D.total.X)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) u)
      (r : StackInGroupoids.Hom (schemeStack (Spec (.of R))) V.X)
      (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp D.projection.left) ((schemeStackMap π).vcomp r)))
      (p : Spec (.of H) ⟶ 𝔸(PUnit.{1}; (Spec (.of K₀))))
      (_ : u.vcomp D.parameter = schemeStackMap p)
      (_ : p.appTop (AffineSpace.coord (Spec (.of K₀)) PUnit.unit) = (Scheme.ΓSpecIso (.of H)).inv t)
      (_ : ∀ (T : Scheme.{0}) (v : T ⟶ Spec (.of R)),
        CE.objects.prop ⟨op T⟩ ((r.app ⟨op T⟩).toFunctor.obj ⟨⟨v⟩⟩) ↔
          ∃ b : T ⟶ Spec (.of A), b ≫ Spec.map (CommRingCat.ofHom f) = v),
      ∃ (c : Spec (.of J.AssociatedGraded) ⟶ U)
        (g : StackInGroupoids.Hom (schemeStack (Spec (.of J.AssociatedGraded))) D.zero.toStack)
        (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (g.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap σ).vcomp u)))
        (_ : IsTwoCartesian g (schemeStackMap c) a b),
          ι ≫ c = i
    ∃ (k : ∀ m, Spec (B m) ⟶ Spec (.of K₀)) (_ : ∀ m, LocallyOfFiniteType (k m))
      (t : ∀ m, T m ⟶ V m) (_ : ∀ m, AlgebraicGeometry.IsClosedImmersion (t m))
      (Z : StackPoints N → Prop)
      (_ : ∀ m (x : V m), x ∈ Set.range (t m) ↔ Z (StackPoints.ofScheme (τ m) (q m x)))
      (_ : ∀ m (i : Spec (.of (A m).AssociatedGraded) ⟶ T m),
        i ≫ l m = Spec.map (CommRingCat.ofHom (toAssociatedGraded (A m)).toRingHom) ≫ Spec.map (φ m) →
        diagram D₁ CE (A m) embed ((schemeStackMap (q m)).vcomp (τ m)) (i ≫ t m))
      (_ : ∀ m (j : Spec (.of (A' m).AssociatedGraded) ⟶ T m),
        j ≫ l m = Spec.map (CommRingCat.ofHom (toAssociatedGraded (A' m)).toRingHom) ≫ Spec.map (ψ m) →
        diagram D₂ CE' (A' m) z ((schemeStackMap (q m)).vcomp (τ m)) (j ≫ t m)),
    (∀ (L : Type) [Field L] (m n : M) (a : Spec (.of L) ⟶ T m) (b : Spec (.of L) ⟶ T n),
      Nonempty (obj m (a ≫ t m ≫ q m) ≅ obj n (b ≫ t n ≫ q n)) →
      ∃ (S : CommRingCat.{0}) (_ : IsDomain S) (I' J' : Ideal S)
        (f : R m ⟶ S) (g : R n ⟶ S),
        Smooth (Spec.map f) ∧ Smooth (Spec.map g) ∧
        (I m).map f.hom = I' ∧ (J m).map f.hom = J' ∧
        (I n).map g.hom = I' ∧ (J n).map g.hom = J' ∧
        let P := CommRingCat.of (nestedIdeal I' J').extendedReesAlgebra
        let lifts := fun m (f : R m ⟶ S) (F : B m ⟶ P) =>
          F (u m) = tInv (nestedIdeal I' J') ∧
          F (v m) = algebraMap I'.extendedReesAlgebra P (tInv I') ∧
          ∀ x : R m, F (algebraMap (I m).extendedReesAlgebra (B m)
            (algebraMap (R m) (I m).extendedReesAlgebra x)) =
            algebraMap I'.extendedReesAlgebra P (algebraMap S I'.extendedReesAlgebra (f x))
        ∀ (F : B m ⟶ P) (G : B n ⟶ P), lifts m f F → lifts n g G →
        ∃ (L' : Type) (_ : Field L') (r : Spec (.of L') ⟶ Spec (.of L)) (c : Spec (.of L') ⟶ Spec P),
          c ≫ Spec.map F = r ≫ a ≫ l m ∧ c ≫ Spec.map G = r ≫ b ≫ l n) := by
  intro Q V q A A' ambient left right obj changeBase B u v L T l leftMap rightMap sw φ ψ diagram
  obtain ⟨x, y, t, hx, hy, tc, tx, ty, ct, ⟨Z, sat⟩, overlap⟩ :=
    coneSpecialization_coordinateFamily U τ R I J le σ δ α β ha hb q changeBase
  let k : ∀ m, Spec (B m) ⟶ Spec (.of K₀) := fun m =>
    Spec.map (CommRingCat.ofHom ((algebraMap (I m).extendedReesAlgebra (B m)).comp
      ((algebraMap (R m) (I m).extendedReesAlgebra).comp (algebraMap K₀ (R m)))))
  have ft : ∀ m, LocallyOfFiniteType (k m) := by
    intro m
    have : IsNoetherianRing (R m) := Algebra.FiniteType.isNoetherianRing K₀ (R m)
    have aux {D : Type} [CommRing D] [IsNoetherianRing D] (H : Ideal D) :
        Algebra.FiniteType D H.extendedReesAlgebra :=
      (extendedReesAlgebra.finiteType H (IsNoetherian.noetherian H)).equiv
        (extendedReesAlgebra.invertEquiv H)
    have hft := aux (I m)
    have : IsNoetherianRing (I m).extendedReesAlgebra :=
      Algebra.FiniteType.isNoetherianRing (R m) (I m).extendedReesAlgebra
    apply (LocallyOfFiniteType.SpecMap_iff _).mpr
    exact (RingHom.finiteType_algebraMap.mpr (aux (nestedIdeal (I m) (J m)))).comp
      ((RingHom.finiteType_algebraMap.mpr hft).comp
        (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType K₀ (R m))))
  refine ⟨k, ft, _, ct, Z, sat, ?_, ?_, overlap⟩
  · intro m i hi
    obtain ⟨P, K, f, hf, ef, h, w, hw, r, iso, p, hp, ht, cut, c, g, he, sq, cc, cx, cy⟩ := left m
    refine ⟨P, K, f, hf, ef, h, w, hw, r, iso, p, hp, ht, cut,
      Spec.map (CommRingCat.ofHom c), g, he, sq, ?_⟩
    have hd : ∀ z, (Spec.preimage i).hom (Ideal.Quotient.mk (L m) z) =
        toAssociatedGraded (A m) ((leftMap m).choose z) := by
      apply_fun Spec.preimage at hi
      unfold l at hi
      simp only [Spec.preimage_comp, Spec.preimage_map] at hi
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hi)
    have ai (j : σ m) : α m j ∈ I m := by
      rw [ha]; exact Ideal.subset_span (Set.mem_range_self j)
    have eq := coneSpecialization_leftCoordinates (I m) (J m) (α m) (β m) ai
      (x m) (y m) (t m) (hx m) (hy m) (tc m) (tx m) (ty m)
      (π m) (A m) (leftMap m).choose
      (coneSpecialization_reesConstant _ _ _ _ (leftMap m).choose_spec.1)
      (leftMap m).choose_spec.2.2.2.1 (Spec.preimage i).hom hd K f h c cc cx cy
    apply Spec.preimage_injective
    simp only [Spec.preimage_comp, Spec.preimage_map]
    exact CommRingCat.hom_ext eq
  · intro m j hj
    obtain ⟨P, K, f, hf, ef, h, w, hw, r, iso, p, hp, ht, cut, c, g, he, sq, cc, cx, cy⟩ := right m
    refine ⟨P, K, f, hf, ef, h, w, hw, r, iso, p, hp, ht, cut,
      Spec.map (CommRingCat.ofHom c), g, he, sq, ?_⟩
    have hd : ∀ z, (Spec.preimage j).hom (Ideal.Quotient.mk (L m) z) =
        toAssociatedGraded (A' m) ((rightMap m).choose ((sw m).choose z)) := by
      apply_fun Spec.preimage at hj
      unfold l at hj
      simp only [Spec.preimage_comp, Spec.preimage_map] at hj
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hj)
    have ai (i : σ m) : α m i ∈ J m := by
      apply le m; rw [ha]; exact Ideal.subset_span (Set.mem_range_self i)
    have bj (i : δ m) : β m i ∈ J m := by
      rw [hb]
      exact (show Ideal.span (Set.range (β m)) ≤ I m ⊔ Ideal.span (Set.range (β m)) from
        le_sup_right) (Ideal.subset_span (Set.mem_range_self i))
    have eq := coneSpecialization_rightCoordinates (I m) (J m) (α m) (β m) ai
      (x m) (y m) (t m) (hx m) (hy m) (tc m) (tx m) (ty m)
      (sw m).choose (sw m).choose_spec.1 (sw m).choose_spec.2.1 (sw m).choose_spec.2.2
      (π' m) (A' m) (rightMap m).choose
      (coneSpecialization_reesConstant _ _ _ _ (rightMap m).choose_spec.1)
      (rightMap m).choose_spec.2.2.2.1 (Spec.preimage j).hom hd K f h c cc cx bj cy
    apply Spec.preimage_injective
    simp only [Spec.preimage_comp, Spec.preimage_map]
    exact CommRingCat.hom_ext eq

end HodgeAtoms.Stack
