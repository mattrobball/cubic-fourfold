module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.open_of_proper_flat.fiber_smooth_iff.smooth_locus_comparison.stalk_presentation
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.fiber_stalk_quotient
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Fiber

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

universe u

set_option backward.isDefEq.respectTransparency false in
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.open_of_proper_flat.fiber_smooth_iff.smooth_locus_comparison"]
theorem «def.parameter_space_of_cubics.smooth_fiber_locus.open_of_proper_flat.fiber_smooth_iff.smooth_locus_comparison»
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [LocallyOfFinitePresentation f] (y : Y) :
    letI : LocallyOfFinitePresentation (f.fiberToSpecResidueField y) := by
      unfold Scheme.Hom.fiberToSpecResidueField
      infer_instance
    (f.fiberToSpecResidueField y).smoothLocus = (f.fiberι y) ⁻¹ᵁ f.smoothLocus := by
  classical
  have pointwise (x : X) :
      ((f.fiberToSpecResidueField (f x)).stalkMap (f.asFiber x)).hom.FormallySmooth ↔
        (f.stalkMap x).hom.FormallySmooth := by
    let R := Y.presheaf.stalk (f x)
    let S := X.presheaf.stalk x
    let k := IsLocalRing.ResidueField R
    let z := f.asFiber x
    let q := f.fiberToSpecResidueField (f x)
    let C := (f.fiber (f x)).presheaf.stalk z
    let φ : R →+* S := (f.stalkMap x).hom
    let eS := X.presheaf.stalkCongr (.of_eq (f.fiberι_asFiber x))
    let ψ : S →+* C := (eS.inv ≫ (f.fiberι (f x)).stalkMap z).hom
    let δ : (Spec (.of k)).presheaf.stalk (q z) ≅ CommRingCat.of k :=
      (Spec (.of k)).presheaf.stalkCongr
          (.of_eq (f.fiberToSpecResidueField_apply (f x) z)) ≪≫
        stalkClosedPointIso (.of k)
    let ρ : k →+* C := (δ.inv ≫ q.stalkMap z).hom
    let : Algebra R S := φ.toAlgebra
    let : Algebra k C := ρ.toAlgebra
    have square : ρ.comp (IsLocalRing.residue R) = ψ.comp φ := by
      let r := Y.fromSpecResidueField (f x)
      let i := f.fiberι (f x)
      have residue_stalk (p : Spec (.of k)) :
          r.stalkMap p ≫
              ((Spec (.of k)).presheaf.stalkCongr
                (.of_eq (Subsingleton.elim p (IsLocalRing.closedPoint k)))).hom ≫
              (stalkClosedPointIso (.of k)).hom =
            (Y.presheaf.stalkCongr
              (.of_eq (Y.fromSpecResidueField_apply (f x) p))).hom ≫ Y.residue (f x) := by
        obtain rfl : p = IsLocalRing.closedPoint k := Subsingleton.elim _ _
        simp only [TopCat.Presheaf.stalkCongr_hom,
          TopCat.Presheaf.stalkSpecializes_refl]
        change Scheme.stalkClosedPointTo
          (Spec.map (Y.residue (f x)) ≫ Y.fromSpecStalk (f x)) = _
        apply TopCat.Presheaf.stalk_hom_ext
        intro U hU
        simp only [TopCat.Presheaf.germ_stalkSpecializes_assoc]
        have : IsLocalHom (Y.residue (f x)).hom :=
          inferInstanceAs (IsLocalHom (IsLocalRing.residue R))
        exact Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk (Y.residue (f x)) U hU
      have hres : r.stalkMap (q z) ≫ δ.hom =
          (Y.presheaf.stalkCongr
            (.of_eq (Y.fromSpecResidueField_apply (f x) (q z)))).hom ≫
              Y.residue (f x) := by
        exact residue_stalk (q z)
      let α := Y.presheaf.stalkCongr (.of_eq (congrArg f (f.fiberι_asFiber x)))
      let β := Y.presheaf.stalkCongr
        (.of_eq (Y.fromSpecResidueField_apply (f x) (q z)))
      let γ := Y.presheaf.stalkCongr
        (.of_eq (congrArg (fun h : f.fiber (f x) ⟶ Y ↦ h z) (f.fiber_fac (f x))))
      have hpoint : f.stalkMap (i z) ≫ eS.hom = α.hom ≫ f.stalkMap x :=
        f.stalkMap_congr_point (i z) x (f.fiberι_asFiber x)
      have hfac : f.stalkMap (i z) ≫ i.stalkMap z =
          γ.hom ≫ r.stalkMap (q z) ≫ q.stalkMap z := by
        simpa only [Scheme.Hom.stalkMap_comp, Category.assoc] using
          Scheme.Hom.stalkMap_congr_hom (i ≫ f) (q ≫ r) (f.fiber_fac (f x)) z
      have hcoh : α.inv ≫ γ.hom ≫ β.hom = 𝟙 R := by
        simp only [α, γ, β, TopCat.Presheaf.stalkCongr_hom,
          TopCat.Presheaf.stalkCongr_inv, TopCat.Presheaf.stalkSpecializes_comp,
          TopCat.Presheaf.stalkSpecializes_refl]
        rfl
      apply CommRingCat.hom_ext_iff.mp
      change Y.residue (f x) ≫ δ.inv ≫ q.stalkMap z =
        f.stalkMap x ≫ eS.inv ≫ i.stalkMap z
      calc
        Y.residue (f x) ≫ δ.inv ≫ q.stalkMap z =
            α.inv ≫ γ.hom ≫ β.hom ≫ Y.residue (f x) ≫ δ.inv ≫ q.stalkMap z := by
          exact (congrArg (fun a : R ⟶ R ↦ a ≫ Y.residue (f x) ≫ δ.inv ≫ q.stalkMap z)
            hcoh).symm.trans (by simp)
        _ = α.inv ≫ γ.hom ≫ r.stalkMap (q z) ≫ q.stalkMap z := by
          have hr : β.hom ≫ Y.residue (f x) ≫ δ.inv = r.stalkMap (q z) := by
            rw [← Category.assoc, ← hres, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          simpa only [Category.assoc] using
            congrArg (fun a ↦ α.inv ≫ γ.hom ≫ a ≫ q.stalkMap z) hr
        _ = α.inv ≫ f.stalkMap (i z) ≫ i.stalkMap z := by rw [← hfac]
        _ = f.stalkMap x ≫ eS.inv ≫ i.stalkMap z := by
          have hp : α.inv ≫ f.stalkMap (i z) = f.stalkMap x ≫ eS.inv := by
            rw [Iso.inv_comp_eq, ← Category.assoc, ← hpoint, Category.assoc,
              Iso.hom_inv_id, Category.comp_id]
          rw [← Category.assoc, hp, Category.assoc]
    let J := Ideal.map φ (IsLocalRing.maximalIdeal R)
    obtain ⟨_, θ, hθ⟩ := HodgeAtoms.fiber_stalk_quotient f x
    change ∀ b : S, θ (Ideal.Quotient.mk J b) = ψ b at hθ
    let ε₀ : (k ⊗[R] S) ≃+* S ⧸ J :=
      (Algebra.TensorProduct.comm R k S).toRingEquiv.trans
        (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S
          (IsLocalRing.maximalIdeal R)).symm.toRingEquiv
    have hε₀ (r : R) (s : S) :
        ε₀ (IsLocalRing.residue R r ⊗ₜ[R] s) = Ideal.Quotient.mk J (φ r * s) := by
      rfl
    let ε : (k ⊗[R] S) ≃ₐ[k] C :=
      AlgEquiv.ofRingEquiv (e := ε₀.trans θ) (by
          intro a
          obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective (R := R) a
          change θ (ε₀ (IsLocalRing.residue R r ⊗ₜ[R] (1 : S))) =
            ρ (IsLocalRing.residue R r)
          rw [hε₀, mul_one, hθ]
          exact (RingHom.congr_fun square r).symm)
    have hq : (q.stalkMap z).hom.FormallySmooth ↔ Algebra.FormallySmooth k C := by
      exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso δ.inv
        (q.stalkMap z)).symm
    rw [hq]
    have ht : Algebra.FormallySmooth k C ↔ Algebra.FormallySmooth k (k ⊗[R] S) :=
      Algebra.FormallySmooth.iff_of_equiv ε.symm
    rw [ht]
    constructor
    · intro h
      let : Algebra.FormallySmooth k (k ⊗[R] S) := h
      have : Module.Flat R S := Flat.stalkMap f x
      obtain ⟨P, hP, aP, hfp, M, aPS, hcomp, hloc⟩ :=
        «def.parameter_space_of_cubics.smooth_fiber_locus.open_of_proper_flat.fiber_smooth_iff.smooth_locus_comparison.stalk_presentation» f x
      let := hP
      let := aP
      let := aPS
      let : Algebra.FinitePresentation R P := hfp
      have : IsLocalization M S := hloc
      have : IsScalarTower R P S := IsScalarTower.of_algebraMap_eq' hcomp.symm
      have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
      exact Algebra.FormallySmooth.of_formallySmooth_residueField_tensor M
    · intro h
      let : Algebra.FormallySmooth R S := h
      exact inferInstance
  ext z
  change ((f.fiberToSpecResidueField y).stalkMap z).hom.FormallySmooth ↔
    (f.stalkMap (f.fiberι y z)).hom.FormallySmooth
  have hy : f (f.fiberι y z) = y := (f.fiberHomeo y z).property
  generalize hx : f.fiberι y z = x at hy ⊢
  subst y
  have hz : z = f.asFiber x := (f.fiberι (f x)).isEmbedding.injective
    (hx.trans (f.fiberι_asFiber x).symm)
  subst z
  exact pointwise x
