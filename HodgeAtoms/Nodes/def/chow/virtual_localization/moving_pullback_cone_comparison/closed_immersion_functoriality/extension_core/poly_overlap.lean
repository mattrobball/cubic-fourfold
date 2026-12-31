module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.change_numerator
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.residual_division

public import Mathlib.Algebra.MvPolynomial.CommRing
public section
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra LaurentPolynomial
namespace HodgeAtoms.Stack

/-- A point of a central chart lifts to a common smooth refinement and induces the prescribed point in the other bundle chart if the two conormal transition matrices agree on that point. -/
theorem coneSpecialization_polyOverlap {M : Type}
    (R : M → CommRingCat.{0}) [∀ m, IsDomain (R m)]
    (I J : ∀ m, Ideal (R m)) (le : ∀ m, I m ≤ J m)
    (σ δ : M → Type) [∀ m, Fintype (σ m)] [∀ m, Fintype (δ m)]
    (α : ∀ m, σ m → R m) (β : ∀ m, δ m → R m)
    :
    let Q := fun m => MvPolynomial (σ m ⊕ δ m) (R m ⧸ J m)
    let V := fun m => Spec (.of (Q m))
    let B : M → CommRingCat.{0} := fun m => CommRingCat.of (nestedIdeal (I m) (J m)).extendedReesAlgebra
    let u : ∀ m, B m := fun m => tInv (nestedIdeal (I m) (J m))
    let v : ∀ m, B m := fun m => algebraMap (I m).extendedReesAlgebra (B m) (tInv (I m))
    let L : ∀ m, Ideal (B m) := fun m => (Ideal.span {u m, v m} : Ideal (B m))
    let T : M → Scheme.{0} := fun m => Spec (.of (B m ⧸ L m))
    let l : ∀ m, T m ⟶ Spec (B m) := fun m => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (L m)))
    let ι := fun m => (algebraMap (I m).extendedReesAlgebra (B m)).comp
      (algebraMap (R m) (I m).extendedReesAlgebra)
    ∀ (x : ∀ m, σ m → B m) (y : ∀ m, δ m → B m)
      (t₀ : ∀ m, Q m →+* (B m ⧸ L m)),
      (∀ m i, v m * (u m * x m i) = ι m (α m i)) →
      (∀ m j, u m * y m j = ι m (β m j)) →
      (∀ m z, t₀ m (MvPolynomial.C (Ideal.Quotient.mk (J m) z)) =
        Ideal.Quotient.mk (L m) (ι m z)) →
      (∀ m i, t₀ m (MvPolynomial.X (.inl i)) = Ideal.Quotient.mk (L m) (x m i)) →
      (∀ m j, t₀ m (MvPolynomial.X (.inr j)) = Ideal.Quotient.mk (L m) (y m j)) →
      let t := fun m => Spec.map (CommRingCat.ofHom (t₀ m))
      ∀ (m n : M) (D : Type) [Field D]
        (a : Spec (.of D) ⟶ T m) (b : Spec (.of D) ⟶ V n)
        (S : CommRingCat.{0}) [IsDomain S] (I' J' : Ideal S) (f : R m ⟶ S) (g : R n ⟶ S),
        Smooth (Spec.map f) → (I m).map f.hom = I' → (J m).map f.hom = J' →
        ∀ w : S →+* D,
          let a₀ := (Spec.preimage (a ≫ t m)).hom
          let b₀ := (Spec.preimage b).hom
          (∀ z : R m, a₀ (MvPolynomial.C (Ideal.Quotient.mk (J m) z)) = w (f z)) →
          (∀ z : R n, b₀ (MvPolynomial.C (Ideal.Quotient.mk (J n) z)) = w (g z)) →
          (∀ j : σ n, ∃ h : σ m → S,
            g (α n j) - ∑ i, h i * f (α m i) ∈ J' * I' ∧
            b₀ (MvPolynomial.X (.inl j)) = ∑ i, w (h i) * a₀ (MvPolynomial.X (.inl i))) →
          (∀ j : δ n, ∃ h : δ m → S,
            g (β n j) - ∑ i, h i * f (β m i) ∈ I' ⊔ J' ^ 2 ∧
            b₀ (MvPolynomial.X (.inr j)) = ∑ i, w (h i) * a₀ (MvPolynomial.X (.inr i))) →
        let P := CommRingCat.of (nestedIdeal I' J').extendedReesAlgebra
        let lifts := fun m (f : R m ⟶ S) (F : B m ⟶ P) =>
          F (u m) = tInv (nestedIdeal I' J') ∧
          F (v m) = algebraMap I'.extendedReesAlgebra P (tInv I') ∧
          ∀ x : R m, F (algebraMap (I m).extendedReesAlgebra (B m)
            (algebraMap (R m) (I m).extendedReesAlgebra x)) =
            algebraMap I'.extendedReesAlgebra P (algebraMap S I'.extendedReesAlgebra (f x))
        ∀ (F : B m ⟶ P) (G : B n ⟶ P), lifts m f F → lifts n g G →
        ∃ (c : Spec (.of D) ⟶ Spec P) (z : Spec (.of D) ⟶ T n),
          c ≫ Spec.map F = a ≫ l m ∧ c ≫ Spec.map G = z ≫ l n ∧ z ≫ t n = b := by
  intro Q V B u v L T l ι x y t₀ hx hy tc tx ty t m n D inst a b S hS I' J' f g hf fi fj w
    a₀ b₀ ac bc bx by' P lifts F G hF hG
  obtain ⟨fu, fv, fc⟩ := hF
  obtain ⟨gu, gv, gc⟩ := hG
  let U := tInv (nestedIdeal I' J')
  let W := algebraMap I'.extendedReesAlgebra P (tInv I')
  let k := (algebraMap I'.extendedReesAlgebra P).comp (algebraMap S I'.extendedReesAlgebra)
  have hij : I' ≤ J' := fi ▸ fj ▸ Ideal.map_mono (le m)
  have pb := coneSpecialization_nestedPullback f hf (I m) (J m) I' J' hij fi fj F fu fv fc
  let h := Spec.map (CommRingCat.ofHom w)
  have aeval (r : Q m) : a₀ r = Spec.preimage a (t₀ m r) := by
    unfold a₀ t
    rw [Spec.preimage_comp, Spec.preimage_map]
    rfl
  have ay : (a ≫ l m) ≫ Spec.map (CommRingCat.ofHom (ι m)) = h ≫ Spec.map f := by
    apply Spec.preimage_injective
    unfold h l
    simp only [Spec.preimage_comp, Spec.preimage_map]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    have aa := ac r
    rw [aeval, tc] at aa
    exact aa
  let c := pb.lift (a ≫ l m) h ay
  let C := (Spec.preimage c).hom
  have ce (z : B m) : C (F z) = Spec.preimage a (Ideal.Quotient.mk (L m) z) := by
    have eq : c ≫ Spec.map F = a ≫ l m := pb.lift_fst _ _ _
    apply_fun Spec.preimage at eq
    unfold l at eq
    simp only [Spec.preimage_comp, Spec.preimage_map] at eq
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) z
  have cw (z : S) : C (k z) = w z := by
    have eq : c ≫ Spec.map (CommRingCat.ofHom k) = h := pb.lift_snd _ _ _
    apply_fun Spec.preimage at eq
    unfold h at eq
    simp only [Spec.preimage_comp, Spec.preimage_map] at eq
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) z
  have cu : C U = 0 := by
    change F (u m) = U at fu
    rw [← fu, ce, Ideal.Quotient.eq_zero_iff_mem.mpr (show u m ∈ L m from
      Ideal.subset_span (by simp)), map_zero]
  have cv : C W = 0 := by
    change F (v m) = W at fv
    rw [← fv, ce, Ideal.Quotient.eq_zero_iff_mem.mpr (show v m ∈ L m from
      Ideal.subset_span (by simp)), map_zero]
  have hk : L n ≤ RingHom.ker (C.comp G.hom) := by
    unfold L
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    change C (G (u n)) = 0 ∧ C (G (v n)) = 0
    rw [gu, gv]
    exact ⟨cu, cv⟩
  let z := Ideal.Quotient.lift (L n) (C.comp G.hom) hk
  refine ⟨c, Spec.map (CommRingCat.ofHom z), pb.lift_fst _ _ _, ?_, ?_⟩
  · apply Spec.preimage_injective
    unfold l
    simp only [Spec.preimage_comp, Spec.preimage_map]
    rfl
  have ne {A : Type} [CommRing A] [Nontrivial A] (H : Ideal A) : tInv H ≠ 0 := by
    intro e
    have hh := congrArg Subtype.val e
    rw [coe_tInv] at hh
    exact (LaurentPolynomial.isUnit_T (-1 : ℤ)).ne_zero hh
  have nv : W ≠ 0 := by
    obtain ⟨e, -, he, -⟩ := exists_nestedSwap I' J' hij
    exact fun hh => ne _ (he.symm.trans ((congrArg e hh).trans (map_zero _)))
  have nu : U ≠ 0 := ne _
  obtain ⟨ri, rj⟩ := coneSpecialization_residualDivision I' J' C cu cv
  have fx (i : σ m) : (W * U) * F (x m i) = k (f (α m i)) := by
    change F (u m) = U at fu
    change F (v m) = W at fv
    rw [mul_assoc, ← fu, ← fv, ← map_mul, ← map_mul, hx]
    exact fc _
  have gx (i : σ n) : (W * U) * G (x n i) = k (g (α n i)) := by
    change G (u n) = U at gu
    change G (v n) = W at gv
    rw [mul_assoc, ← gu, ← gv, ← map_mul, ← map_mul, hx]
    exact gc _
  have fy (i : δ m) : U * F (y m i) = k (f (β m i)) := by
    change F (u m) = U at fu
    rw [← fu, ← map_mul, hy]
    exact fc _
  have gy (i : δ n) : U * G (y n i) = k (g (β n i)) := by
    change G (u n) = U at gu
    rw [← gu, ← map_mul, hy]
    exact gc _
  apply Spec.preimage_injective
  unfold t
  rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map]
  apply CommRingCat.hom_ext
  change z.comp (t₀ n) = b₀
  apply MvPolynomial.ringHom_ext
  · intro r
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [RingHom.comp_apply, tc, bc]
    change C (G (ι n r)) = w (g r)
    exact (congrArg C (gc r)).trans (cw _)
  rintro (j | j)
  · obtain ⟨d, hd, he⟩ := bx j
    rw [RingHom.comp_apply, tx, he]
    refine (coneSpecialization_changeNumerator k C (W * U) (mul_ne_zero nv nu) _ ri
      (fun i => f (α m i)) _ (fun i => F (x m i)) _ fx (gx j) d hd).trans ?_
    exact Finset.sum_congr rfl fun i _ => by rw [cw, ce, aeval, tx]
  · obtain ⟨d, hd, he⟩ := by' j
    rw [RingHom.comp_apply, ty, he]
    refine (coneSpecialization_changeNumerator k C U nu _ rj
      (fun i => f (β m i)) _ (fun i => F (y m i)) _ fy (gy j) d hd).trans ?_
    exact Finset.sum_congr rfl fun i _ => by rw [cw, ce, aeval, ty]

end HodgeAtoms.Stack
