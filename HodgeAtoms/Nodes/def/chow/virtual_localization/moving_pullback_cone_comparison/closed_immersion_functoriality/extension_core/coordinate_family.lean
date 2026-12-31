module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.poly_overlap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.point_saturation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.central_coordinates
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_smooth

public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import Mathlib.Algebra.MvPolynomial.CommRing
public section
open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Classical Pseudofunctor.StrongTrans
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra LaurentPolynomial
namespace HodgeAtoms.Stack

/-- Compatible conormal coordinate transitions over smooth ambient changes give closed central charts, saturation on stack points and common smooth marked refinements. -/
theorem coneSpecialization_coordinateFamily 
    {N : StackInGroupoids.{0}} {M : Type} (U : M → Scheme.{0})
    (τ : ∀ m, StackInGroupoids.Hom (schemeStack (U m)) N)
    (R : M → CommRingCat.{0}) [∀ m, IsDomain (R m)]
    (I J : ∀ m, Ideal (R m)) (le : ∀ m, I m ≤ J m)
    (σ δ : M → Type) [∀ m, Fintype (σ m)] [∀ m, Fintype (δ m)]
    (α : ∀ m, σ m → R m) (β : ∀ m, δ m → R m)
    (ha : ∀ m, I m = Ideal.span (Set.range (α m)))
    (hb : ∀ m, J m = I m ⊔ Ideal.span (Set.range (β m))) :
    let Q := fun m => MvPolynomial (σ m ⊕ δ m) (R m ⧸ J m)
    let V := fun m => Spec (.of (Q m))
    ∀ q : ∀ m, V m ⟶ U m,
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
    let ι := fun m => (algebraMap (I m).extendedReesAlgebra (B m)).comp
      (algebraMap (R m) (I m).extendedReesAlgebra)
    ∃ (x : ∀ m, σ m → B m) (y : ∀ m, δ m → B m)
      (t₀ : ∀ m, Q m →+* (B m ⧸ L m)),
      (∀ m i, v m * (u m * x m i) = ι m (α m i)) ∧
      (∀ m j, u m * y m j = ι m (β m j)) ∧
      (∀ m z, t₀ m (MvPolynomial.C (Ideal.Quotient.mk (J m) z)) =
        Ideal.Quotient.mk (L m) (ι m z)) ∧
      (∀ m i, t₀ m (MvPolynomial.X (.inl i)) = Ideal.Quotient.mk (L m) (x m i)) ∧
      (∀ m j, t₀ m (MvPolynomial.X (.inr j)) = Ideal.Quotient.mk (L m) (y m j)) ∧
      let t := fun m => Spec.map (CommRingCat.ofHom (t₀ m))
      (∀ m, AlgebraicGeometry.IsClosedImmersion (t m)) ∧
      (∃ Z : StackPoints N → Prop, ∀ m (x : V m), x ∈ Set.range (t m) ↔
        Z (StackPoints.ofScheme (τ m) (q m x))) ∧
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
  intro Q V q obj changeBase B u v L T l ι
  choose x y t₀ hx hy sur tc tx ty using fun m =>
    coneSpecialization_centralCoordinates (I m) (J m) (α m) (β m) (ha m) (hb m)
  let t : ∀ m, T m ⟶ V m := fun m => Spec.map (CommRingCat.ofHom (t₀ m))
  have ct : ∀ m, AlgebraicGeometry.IsClosedImmersion (t m) := fun m =>
    AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _ (sur m)
  refine ⟨x, y, t₀, hx, hy, tc, tx, ty, ct, ?_, ?_⟩
  · apply coneSpecialization_chartSaturation τ q t
    intro K _ m n a b iso
    obtain ⟨S, hS, I', J', f, g, hf, hg, fi, fj, gi, gj, D, hD, r, w, ac, bc, bx, by'⟩ :=
      changeBase K m n (a ≫ t m) b (by simpa only [Category.assoc] using iso)
    obtain ⟨F, -, fu, fv, fc⟩ := coneSpecialization_nestedSmooth f hf (I m) (J m) I' J' fi fj
    obtain ⟨G, -, gu, gv, gc⟩ := coneSpecialization_nestedSmooth g hg (I n) (J n) I' J' gi gj
    have hF := And.intro fu (And.intro fv fc)
    have hG := And.intro gu (And.intro gv gc)
    obtain ⟨c, z, ca, cz, zb⟩ := coneSpecialization_polyOverlap R I J le σ δ α β
      x y t₀ hx hy tc tx ty m n D (r ≫ a) (r ≫ b) S I' J' f g hf fi fj w
      (by simpa only [Category.assoc] using ac) bc
      (by simpa only [Category.assoc] using bx) (by simpa only [Category.assoc] using by')
      F G hF hG
    exact ⟨D, hD, r, z, zb⟩
  · intro K _ m n a b iso
    obtain ⟨S, hS, I', J', f, g, hf, hg, fi, fj, gi, gj, D, hD, r, w, ac, bc, bx, by'⟩ :=
      changeBase K m n (a ≫ t m) (b ≫ t n) (by simpa only [Category.assoc] using iso)
    refine ⟨S, hS, I', J', f, g, hf, hg, fi, fj, gi, gj, ?_⟩
    intro P lifts F G hF hG
    obtain ⟨c, z, ca, cz, zb⟩ := coneSpecialization_polyOverlap R I J le σ δ α β
      x y t₀ hx hy tc tx ty m n D (r ≫ a) (r ≫ (b ≫ t n)) S I' J' f g hf fi fj w
      (by simpa only [Category.assoc] using ac) bc
      (by simpa only [Category.assoc] using bx) (by simpa only [Category.assoc] using by')
      F G hF hG
    have eq : z = r ≫ b := (cancel_mono (t n)).mp (zb.trans (Category.assoc _ _ _).symm)
    exact ⟨D, hD, r, c, ca.trans (Category.assoc _ _ _),
      cz.trans ((congrArg (· ≫ l n) eq).trans (Category.assoc _ _ _))⟩

end HodgeAtoms.Stack
