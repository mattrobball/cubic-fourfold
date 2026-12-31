module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Extension.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.product_center_affine_cotangent
import Mathlib.Algebra.Polynomial.AlgebraMap

public section

open Polynomial

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- B-linear upgrade of `productCenterAffineCotangent`: the cotangents of the extensions
`A[X] → A ⧸ I` (evaluation at `0` then quotient) and `A → A ⧸ I` (quotient) are related by
an `(A ⧸ I)`-linear equivalence of the first cotangent with the second times `A ⧸ I`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.product_center_affine_cotangent_b"]
theorem productCenterAffineCotangentB {A : Type*} [CommRing A] (I : Ideal A) :
    ∃ e : (Algebra.Extension.ofSurjective
          (Polynomial.aeval (0 : A ⧸ I) : A[X] →ₐ[A] A ⧸ I)
          (by
            intro b
            obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective b
            exact ⟨Polynomial.C r, by simp [← hr]⟩)).Cotangent ≃ₗ[A ⧸ I]
        ((Algebra.Extension.ofSurjective
          (Ideal.Quotient.mkₐ A I)
          (by
            intro b
            obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective b
            exact ⟨r, hr⟩)).Cotangent × (A ⧸ I)),
      (∀ (x : (Algebra.Extension.ofSurjective
          (Polynomial.aeval (0 : A ⧸ I) : A[X] →ₐ[A] A ⧸ I)
          (by
            intro b
            obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective b
            exact ⟨Polynomial.C r, by simp [← hr]⟩)).ker)
        (y : (Algebra.Extension.ofSurjective
          (Ideal.Quotient.mkₐ A I)
          (by
            intro b
            obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective b
            exact ⟨r, hr⟩)).ker),
          x.val = Polynomial.C y.val →
        e (Algebra.Extension.Cotangent.mk x) = (Algebra.Extension.Cotangent.mk y, 0)) ∧
      (∀ x : (Algebra.Extension.ofSurjective
          (Polynomial.aeval (0 : A ⧸ I) : A[X] →ₐ[A] A ⧸ I)
          (by
            intro b
            obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective b
            exact ⟨Polynomial.C r, by simp [← hr]⟩)).ker,
          x.val = Polynomial.X →
        e (Algebra.Extension.Cotangent.mk x) = (0, 1)) ∧
      (∀ (a : A)
        (x x' : (Algebra.Extension.ofSurjective
          (Polynomial.aeval (0 : A ⧸ I) : A[X] →ₐ[A] A ⧸ I)
          (by
            intro b
            obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective b
            exact ⟨Polynomial.C r, by simp [← hr]⟩)).ker),
          x'.val = Polynomial.eval₂ (C : A →+* A[X]) (C a * X) x.val →
        e (Algebra.Extension.Cotangent.mk x') =
          ((e (Algebra.Extension.Cotangent.mk x)).1,
            (Ideal.Quotient.mk I a) • (e (Algebra.Extension.Cotangent.mk x)).2)) := by
  obtain ⟨hmemK, -, eA, hform, hscale⟩ := productCenterAffineCotangent I
  let P1 : Algebra.Extension A (A ⧸ I) :=
    Algebra.Extension.ofSurjective (Ideal.Quotient.mkₐ A I) (by
      intro b
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨r, hr⟩)
  let P2 : Algebra.Extension A (A ⧸ I) :=
    Algebra.Extension.ofSurjective (Polynomial.aeval (0 : A ⧸ I) : A[X] →ₐ[A] A ⧸ I) (by
      intro b
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨Polynomial.C r, by simp [← hr]⟩)
  have hker1 : P1.ker = I := by
    ext a
    show algebraMap A (A ⧸ I) a = 0 ↔ a ∈ I
    exact Ideal.Quotient.eq_zero_iff_mem
  have hker2 : P2.ker = Ideal.map (C : A →+* A[X]) I ⊔ Ideal.span {X} := by
    ext p
    refine Iff.trans ?_ (hmemK p).symm
    show algebraMap P2.Ring (A ⧸ I) p = 0 ↔ p.coeff 0 ∈ I
    have hval : algebraMap P2.Ring (A ⧸ I) p = Ideal.Quotient.mk I (p.coeff 0) := by
      show (Polynomial.aeval (0 : A ⧸ I)) p = Ideal.Quotient.mk I (p.coeff 0)
      simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero]
    rw [hval]
    exact Ideal.Quotient.eq_zero_iff_mem
  let e2 : P2.Cotangent ≃ₗ[A] P2.ker.Cotangent :=
    Algebra.Extension.cotangentEquivCotangentKer.restrictScalars A
  let e1 : P1.Cotangent ≃ₗ[A] P1.ker.Cotangent :=
    Algebra.Extension.cotangentEquivCotangentKer.restrictScalars A
  let t2 : P2.ker.Cotangent ≃ₗ[A]
      (Ideal.map (C : A →+* A[X]) I ⊔ Ideal.span {X}).Cotangent :=
    (Ideal.Cotangent.equivOfEq P2.ker _ hker2).restrictScalars A
  let t1 : P1.ker.Cotangent ≃ₗ[A] I.Cotangent :=
    (Ideal.Cotangent.equivOfEq P1.ker I hker1).restrictScalars A
  have ht2 : ∀ x : P2.ker, t2 (Ideal.toCotangent P2.ker x) =
      Ideal.toCotangent _ ⟨x.val, hker2 ▸ x.property⟩ := fun x => rfl
  have ht1 : ∀ y : I, t1.symm (Ideal.toCotangent I y) =
      Ideal.toCotangent P1.ker ⟨y.val, by rw [hker1]; exact y.property⟩ := fun y => rfl
  have he1 : ∀ y : P1.ker, e1.symm (Ideal.toCotangent P1.ker y) =
      Algebra.Extension.Cotangent.mk y := fun y => rfl
  let EA : P2.Cotangent ≃ₗ[A] (P1.Cotangent × (A ⧸ I)) :=
    (e2.trans t2).trans
      ((eA.trans (t1.symm.prodCongr (LinearEquiv.refl A (A ⧸ I)))).trans
        (e1.symm.prodCongr (LinearEquiv.refl A (A ⧸ I))))
  have hEA : ∀ x : P2.ker,
      EA (Algebra.Extension.Cotangent.mk x) =
        (e1.symm (t1.symm (eA (t2 (Ideal.toCotangent P2.ker x))).1),
          (eA (t2 (Ideal.toCotangent P2.ker x))).2) := fun x => rfl
  have hsurj : Function.Surjective (algebraMap A (A ⧸ I)) := by
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a, rfl⟩
  let eB : P2.Cotangent ≃ₗ[A ⧸ I] (P1.Cotangent × (A ⧸ I)) :=
    LinearEquiv.extendScalarsOfSurjective hsurj EA
  have heB : ∀ u, eB u = EA u := fun u => rfl
  have hgen : ∀ (x : P2.ker) (h0 : x.val.coeff 0 ∈ I),
      eB (Algebra.Extension.Cotangent.mk x) =
        (Algebra.Extension.Cotangent.mk ⟨x.val.coeff 0, by rw [hker1]; exact h0⟩,
          Ideal.Quotient.mk I (x.val.coeff 1)) := by
    intro x h0
    have hxK : x.val ∈ Ideal.map (C : A →+* A[X]) I ⊔ Ideal.span {X} :=
      (hmemK x.val).mpr h0
    obtain ⟨h0', hf⟩ := hform x.val hxK
    have step : eA (t2 (Ideal.toCotangent P2.ker x)) =
        (Ideal.toCotangent I ⟨x.val.coeff 0, h0'⟩,
          Ideal.Quotient.mk I (x.val.coeff 1)) := by
      rw [ht2]
      exact hf
    rw [heB, hEA, step, ht1, he1]
  refine ⟨eB, ?_, ?_, ?_⟩
  · intro x y hxy
    have hyI : y.val ∈ I := by
      have h2 : algebraMap A (A ⧸ I) y.val = 0 := y.property
      exact Ideal.Quotient.eq_zero_iff_mem.mp h2
    have hxy' : (x.val : A[X]) = Polynomial.C (y.val : A) := hxy
    have hc0 : x.val.coeff 0 = y.val := by
      rw [hxy']
      show (Polynomial.C (y.val : A) : A[X]).coeff 0 = y.val
      simp
    have hc1 : x.val.coeff 1 = 0 := by
      rw [hxy']
      show (Polynomial.C (y.val : A) : A[X]).coeff 1 = 0
      simp
    have h0 : x.val.coeff 0 ∈ I := by
      rw [hc0]; exact hyI
    rw [hgen x h0]
    refine Prod.ext ?_ ?_
    · have hsub : (⟨x.val.coeff 0, by rw [hker1]; exact h0⟩ : P1.ker) = y := by
        apply Subtype.ext
        show x.val.coeff 0 = y.val
        exact hc0
      rw [hsub]
    · show Ideal.Quotient.mk I (x.val.coeff 1) = 0
      rw [hc1]
      simp
  · intro x hx
    have h0 : x.val.coeff 0 ∈ I := by
      rw [hx]
      simp
    rw [hgen x h0]
    refine Prod.ext ?_ ?_
    · have hsub : (⟨x.val.coeff 0, by rw [hker1]; exact h0⟩ : P1.ker) = 0 := by
        apply Subtype.ext
        show x.val.coeff 0 = 0
        rw [hx]
        simp
      rw [hsub, map_zero]
    · show Ideal.Quotient.mk I (x.val.coeff 1) = 1
      rw [hx]
      simp
  · intro a x x' hx'
    have hxK : x.val ∈ Ideal.map (C : A →+* A[X]) I ⊔ Ideal.span {X} := by
      exact hker2 ▸ x.property
    have hxK' : x'.val ∈ Ideal.map (C : A →+* A[X]) I ⊔ Ideal.span {X} := by
      exact hker2 ▸ x'.property
    have hs := hscale a ⟨x.val, hxK⟩ ⟨x'.val, hxK'⟩ hx'
    have stepx : eA (t2 (Ideal.toCotangent P2.ker x)) =
        eA (Ideal.toCotangent _ ⟨x.val, hxK⟩) := congrArg eA (ht2 x)
    have stepx' : eA (t2 (Ideal.toCotangent P2.ker x')) =
        eA (Ideal.toCotangent _ ⟨x'.val, hxK'⟩) := congrArg eA (ht2 x')
    have hsmul : ∀ s : A ⧸ I, a • s = (Ideal.Quotient.mk I a) • s := by
      intro s
      rw [Algebra.smul_def, smul_eq_mul]
      rfl
    rw [heB, heB, hEA, hEA, stepx, stepx', hs]
    exact Prod.ext rfl (hsmul _)

end HodgeAtoms
