module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.equivariant_projective_completion.projective_closure.diagProjActionMorphism
import Hironaka.Algebra.Proj.BaseChange
import Hironaka.Algebra.Proj.Dehomogenize
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.CoordinateMap
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.Equiv
import TauCeti.RingTheory.TensorProduct.MvPolynomial

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

set_option allowUnsafeReducibility true
attribute [local reducible] standardProjectiveO1 relativeProjOverComplex

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

section FrameActionHelpers

/-- Linear substitution `X j ↦ ∑ i, G (f i) j * X i` as an `R`-algebra map. -/
private noncomputable def linActionAlgHom {R : Type} [CommRing R] {m : ℕ}
    (G : Matrix (Fin m) (Fin m) R) {ι : Type} [Fintype ι] (f : ι ↪ Fin m) :
    MvPolynomial (Fin m) R →ₐ[R] MvPolynomial ι R :=
  MvPolynomial.aeval fun j => ∑ i : ι, MvPolynomial.C (G (f i) j) * MvPolynomial.X i

private lemma linActionAlgHom_isHomogeneous {R : Type} [CommRing R] {m : ℕ}
    (G : Matrix (Fin m) (Fin m) R) {ι : Type} [Fintype ι] (f : ι ↪ Fin m)
    {d : ℕ} {p : MvPolynomial (Fin m) R} (hp : p ∈ homogeneousSubmodule (Fin m) R d) :
    linActionAlgHom G f p ∈ homogeneousSubmodule ι R d := by
  rw [mem_homogeneousSubmodule] at hp ⊢
  rw [linActionAlgHom, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  apply MvPolynomial.IsHomogeneous.sum
  intro s hs
  have hdeg : ∑ j ∈ s.support, s j = d := by
    have h := hp (MvPolynomial.mem_support_iff.mp hs)
    rw [Finsupp.weight_apply, Finsupp.sum] at h
    simpa using h
  rw [← hdeg, ← zero_add (∑ j ∈ s.support, s j)]
  apply MvPolynomial.IsHomogeneous.mul (MvPolynomial.isHomogeneous_C ι _)
  change (∏ j ∈ s.support, (∑ i : ι, MvPolynomial.C (G (f i) j) * MvPolynomial.X i) ^ s j).IsHomogeneous _
  apply MvPolynomial.IsHomogeneous.prod
  intro j _
  have h1 : (∑ i : ι, MvPolynomial.C (G (f i) j) * MvPolynomial.X i).IsHomogeneous 1 := by
    apply MvPolynomial.IsHomogeneous.sum
    intro i _
    simpa using (MvPolynomial.isHomogeneous_C ι (G (f i) j)).mul (MvPolynomial.isHomogeneous_X R i)
  simpa using h1.pow (s j)

/-- Linear substitution as a graded ring homomorphism `R[x_j] →+*ᵍ R[u_i]`. -/
private noncomputable def linActionGradedHom {R : Type} [CommRing R] {m : ℕ}
    (G : Matrix (Fin m) (Fin m) R) {ι : Type} [Fintype ι] (f : ι ↪ Fin m) :
    homogeneousSubmodule (Fin m) R →+*ᵍ homogeneousSubmodule ι R where
  toRingHom := (linActionAlgHom G f).toRingHom
  map_mem hp := linActionAlgHom_isHomogeneous G f hp

private lemma linAction_irrelevant_le {R : Type} [CommRing R] {m : ℕ}
    (G : Matrix (Fin m) (Fin m) R) (hG : IsUnit G.det) {ι : Type} [Fintype ι]
    (f : ι ↪ Fin m) :
    HomogeneousIdeal.irrelevant (homogeneousSubmodule ι R) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin m) R)).map
        (linActionGradedHom G f) := by
  intro p hp
  have hp' : p ∈ Ideal.map (linActionGradedHom G f)
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin m) R)).toIdeal := by
    have hle : (HomogeneousIdeal.irrelevant (homogeneousSubmodule ι R)).toIdeal ≤
        Ideal.map (linActionGradedHom G f)
          (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin m) R)).toIdeal := by
      refine (Proj.irrelevant_le_span_range_X ι R).trans (Ideal.span_le.mpr ?_)
      rintro _ ⟨i₀, rfl⟩
      let H := G⁻¹
      have hGH : G * H = 1 := Matrix.mul_nonsing_inv G hG
      have hsum : (∑ j : Fin m, MvPolynomial.C (H j (f i₀)) *
          linActionGradedHom G f (MvPolynomial.X j)) = MvPolynomial.X i₀ := by
        simp only [linActionGradedHom, linActionAlgHom, GradedRingHom.coe_mk,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hterm : ∀ i : ι, ∑ j : Fin m, MvPolynomial.C (H j (f i₀)) *
            (MvPolynomial.C (G (f i) j) * MvPolynomial.X i) =
            MvPolynomial.C ((G * H) (f i) (f i₀)) * MvPolynomial.X i := by
          intro i
          rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul]; ring
        simp_rw [hterm, hGH, Matrix.one_apply]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi
          simp [f.injective.ne hi]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [← hsum]
      refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ ?_
      exact Ideal.mem_map_of_mem _
        (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (Proj.X_mem_one R j))
    exact hle hp
  change p ∈ (HomogeneousIdeal.map (linActionGradedHom G f)
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin m) R))).toIdeal
  rw [HomogeneousIdeal.toIdeal_map (linActionGradedHom G f)]
  exact hp'

/-- The projective action morphism `Proj R[u_i] ⟶ Proj R[x_j]` induced by an invertible matrix `G`. -/
private noncomputable def linActionProj {R : Type} [CommRing R] {m : ℕ}
    (G : Matrix (Fin m) (Fin m) R) (hG : IsUnit G.det) {ι : Type} [Fintype ι]
    (f : ι ↪ Fin m) :
    Proj (homogeneousSubmodule ι R) ⟶ Proj (homogeneousSubmodule (Fin m) R) :=
  Proj.map (linActionGradedHom G f) (linAction_irrelevant_le G hG f)

@[reassoc]
private lemma linActionProj_projToSpec {R : Type} [CommRing R] {m : ℕ}
    (G : Matrix (Fin m) (Fin m) R) (hG : IsUnit G.det) {ι : Type} [Fintype ι]
    (f : ι ↪ Fin m) :
    linActionProj G hG f ≫ Proj.projToSpec (Fin m) R = Proj.projToSpec ι R := by
  rw [linActionProj, Proj.projToSpec, Proj.projToSpec,
    AlgebraicGeometry.Proj.map_toSpecZero_assoc, ← Spec.map_comp]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun r => Subtype.ext ?_)
  simp [linActionGradedHom, linActionAlgHom]

/-- If `G` is invertible over `R` and `u` generates the unit ideal of an `R`-algebra `A`
(via `φ : R →+* A`), then `x_j = ∑ i, φ (G (f i) j) * u i` also generates the unit ideal. -/
private lemma span_linAction_eq_top {R A : Type} [CommRing R] [CommRing A] {m : ℕ}
    (G : Matrix (Fin m) (Fin m) R) (hG : IsUnit G.det) (φ : R →+* A)
    {ι : Type} [Fintype ι] (f : ι ↪ Fin m) (u : ι → A) (hu : Ideal.span (Set.range u) = ⊤) :
    Ideal.span (Set.range (fun j : Fin m => ∑ i : ι, φ (G (f i) j) * u i)) = ⊤ := by
  let H := G⁻¹
  have hGH : G * H = 1 := Matrix.mul_nonsing_inv G hG
  rw [eq_top_iff, ← hu, Ideal.span_le]
  rintro _ ⟨i₀, rfl⟩
  have hsum : (∑ j : Fin m, φ (H j (f i₀)) * ∑ i : ι, φ (G (f i) j) * u i) = u i₀ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ i : ι, ∑ j : Fin m, φ (H j (f i₀)) * (φ (G (f i) j) * u i) =
        φ ((G * H) (f i) (f i₀)) * u i := by
      intro i
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]; ring
    simp_rw [hterm, hGH, Matrix.one_apply]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi
      simp [f.injective.ne hi]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  rw [← hsum]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- Action of `linActionProj` on a coordinate point `Spec A ⟶ Proj R[u_i]`. -/
private lemma linAction_coord_point {R A : Type} [CommRing R] [CommRing A]
    [Algebra ℂ R] [Algebra ℂ A] {k s : ℕ}
    (G : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (hG : IsUnit G.det) (φ : R →ₐ[ℂ] A)
    (f : Fin (s + 1) ↪ Fin (k + 1)) (u : Fin (s + 1) → A)
    (hu : Ideal.span (Set.range u) = ⊤)
    (pt : Spec (CommRingCat.of A) ⟶ Proj (homogeneousSubmodule (Fin (s + 1)) R))
    (hpt₁ : pt ≫ Proj.projToSpec (Fin (s + 1)) R = Spec.map (CommRingCat.ofHom φ.toRingHom))
    (hpt₂ : pt ≫ Proj.projMap (Fin (s + 1)) ℂ R ≫ (standardProjectiveComparison s).hom =
      projectiveCoordinatePoint (R := ℂ) u hu) :
    pt ≫ linActionProj G hG f ≫ Proj.projMap (Fin (k + 1)) ℂ R ≫
        (standardProjectiveComparison k).hom =
      projectiveCoordinatePoint (R := ℂ)
        (fun j : Fin (k + 1) => ∑ i : Fin (s + 1), φ (G (f i) j) * u i)
        (span_linAction_eq_top G hG φ.toRingHom f u hu) := by
  let x : Fin (k + 1) → A := fun j => ∑ i : Fin (s + 1), φ (G (f i) j) * u i
  have hx := span_linAction_eq_top G hG φ.toRingHom f u hu
  let eA := Scheme.ΓSpecIso (CommRingCat.of A)
  let ev_u : MvPolynomial (Fin (s + 1)) R →+* Γ(Spec (CommRingCat.of A), ⊤) :=
    eA.inv.hom.comp (MvPolynomial.eval₂Hom φ.toRingHom u)
  have hev_u : (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (s + 1)) R)).toIdeal.map ev_u = ⊤ := by
    rw [eq_top_iff, ← Ideal.map_top eA.inv.hom, ← hu, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have hX := Ideal.mem_map_of_mem ev_u
      (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (Proj.X_mem_one R i))
    simpa [ev_u] using hX
  let pt' : Spec (CommRingCat.of A) ⟶ Proj (homogeneousSubmodule (Fin (s + 1)) R) :=
    Proj.fromOfGlobalSections (homogeneousSubmodule (Fin (s + 1)) R) ev_u hev_u
  have hpt'_base : pt' ≫ Proj.projToSpec (Fin (s + 1)) R = Spec.map (CommRingCat.ofHom φ.toRingHom) := by
    dsimp only [pt', Proj.projToSpec]
    rw [Proj.fromOfGlobalSections_toSpecZero_assoc, ← Spec.map_comp,
      ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    change eA.hom.hom (ev_u (MvPolynomial.C r)) = φ r
    simp [ev_u]
  have hpt_eq : pt = pt' := by
    apply (cancel_mono (Proj.projBaseChangeIso (Fin (s + 1)) ℂ R).hom).mp
    apply pullback.hom_ext
    · rw [Category.assoc, Proj.projBaseChangeIso_hom_fst,
        Category.assoc, Proj.projBaseChangeIso_hom_fst, hpt₁, hpt'_base]
    · rw [Category.assoc, Proj.projBaseChangeIso_hom_snd,
        Category.assoc, Proj.projBaseChangeIso_hom_snd]
      apply (cancel_mono (standardProjectiveComparison s).hom).mp
      rw [Category.assoc, hpt₂, Category.assoc]
      apply pullback.hom_ext
      · change projectiveCoordinatePoint (R := ℂ) u hu ≫
            ProjectiveSpace.toBase (Fin (s + 1)) (Spec (CommRingCat.of ℂ)) =
          (pt' ≫ Proj.projMap (Fin (s + 1)) ℂ R ≫ (standardProjectiveComparison s).hom) ≫
            ProjectiveSpace.toBase (Fin (s + 1)) (Spec (CommRingCat.of ℂ))
        rw [projectiveCoordinatePoint_toBase, Category.assoc, Category.assoc,
          standardProjectiveComparison_hom_toBase s, Proj.projMap_projToSpec, reassoc_of% hpt'_base,
          ← Spec.map_comp]
        congr 1
        refine CommRingCat.hom_ext (RingHom.ext fun c => (φ.commutes c).symm)
      · obtain ⟨hfu, hpu⟩ := projectiveCoordinatePoint_snd (R := ℂ) u hu
        dsimp only [ProjectiveSpace] at hpu ⊢
        erw [hpu]
        rw [Category.assoc, Category.assoc]
        have hsnd : (standardProjectiveComparison s).hom ≫
            pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
              (terminal.from (Proj (homogeneousSubmodule (Fin (s + 1)) (ULift.{0, 0} ℤ)))) =
            @Proj.projMap (Fin (s + 1)) (ULift.{0, 0} ℤ) _ ℂ _
              ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra :=
          standardProjectiveComparison_hom_snd s
        erw [hsnd]
        dsimp only [pt', Proj.projMap]
        rw [Proj.fromOfGlobalSections_map_assoc, Proj.fromOfGlobalSections_map]
        congr 1
        apply MvPolynomial.ringHom_ext
        · rintro ⟨n⟩
          simp [ev_u, Proj.gradedMap_apply]
          change (n : _) = (CommRingCat.Hom.hom eA.inv) (algebraMap ℂ A (n : ℂ))
          rw [map_intCast, map_intCast]
        · intro i
          simp [ev_u, Proj.gradedMap_apply]
          rfl
  rw [hpt_eq]
  apply pullback.hom_ext
  · change (pt' ≫ linActionProj G hG f ≫ Proj.projMap (Fin (k + 1)) ℂ R ≫
        (standardProjectiveComparison k).hom) ≫
        ProjectiveSpace.toBase (Fin (k + 1)) (Spec (CommRingCat.of ℂ)) =
      projectiveCoordinatePoint (R := ℂ) x hx ≫
        ProjectiveSpace.toBase (Fin (k + 1)) (Spec (CommRingCat.of ℂ))
    rw [projectiveCoordinatePoint_toBase, Category.assoc, Category.assoc, Category.assoc,
      standardProjectiveComparison_hom_toBase k, Proj.projMap_projToSpec, linActionProj_projToSpec_assoc,
      reassoc_of% hpt'_base, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun c => φ.commutes c)
  · obtain ⟨hfx, hpx⟩ := projectiveCoordinatePoint_snd (R := ℂ) x hx
    dsimp only [ProjectiveSpace] at hpx ⊢
    erw [hpx]
    rw [Category.assoc, Category.assoc, Category.assoc]
    have hsnd : (standardProjectiveComparison k).hom ≫
        pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
          (terminal.from (Proj (homogeneousSubmodule (Fin (k + 1)) (ULift.{0, 0} ℤ)))) =
        @Proj.projMap (Fin (k + 1)) (ULift.{0, 0} ℤ) _ ℂ _
          ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra :=
      standardProjectiveComparison_hom_snd k
    erw [hsnd]
    dsimp only [pt', linActionProj, Proj.projMap]
    rw [Proj.fromOfGlobalSections_map_assoc, Proj.fromOfGlobalSections_map_assoc,
      Proj.fromOfGlobalSections_map]
    congr 1
    apply MvPolynomial.ringHom_ext
    · rintro ⟨n⟩
      simp [ev_u, Proj.gradedMap_apply, linActionGradedHom, linActionAlgHom]
      change (CommRingCat.Hom.hom eA.inv) (algebraMap ℂ A (n : ℂ)) = (n : _)
      rw [map_intCast, map_intCast]
    · intro j
      simp [ev_u, x, Proj.gradedMap_apply, linActionGradedHom, linActionAlgHom, map_sum,
        map_mul, eA]

/-- The local ring homomorphism of the frame action on standard affine charts is standard smooth
of relative dimension `m^2 - m`. -/
private lemma chart_ringHom_isStandardSmoothOfRelativeDimension
    (m a b : ℕ) (hm : m = a + b + 2)
    (e : Fin (a + 1) ⊕ Fin (b + 1) ≃ Fin m)
    (i₀ : Fin (a + 1)) (j₀ : Fin (b + 1)) (p q : Fin m)
    (detP : MvPolynomial (Fin m × Fin m) ℂ) :
    let T := {i : Fin (a + 1) // i ≠ i₀} ⊕ {j : Fin (b + 1) // j ≠ j₀}
    let P := MvPolynomial ((Fin m × Fin m) ⊕ T) ℂ
    let R₀ := MvPolynomial ({k : Fin m // k ≠ p} ⊕ {k : Fin m // k ≠ q}) ℂ
    let uPoly : Fin (a + 1) → P := fun i => if h : i = i₀ then 1 else X (.inr (.inl ⟨i, h⟩))
    let vPoly : Fin (b + 1) → P := fun j => if h : j = j₀ then 1 else X (.inr (.inr ⟨j, h⟩))
    let xPoly : Fin m → P := fun k => ∑ i, X (.inl (e (.inl i), k)) * uPoly i
    let yPoly : Fin m → P := fun k => ∑ j, X (.inl (e (.inr j), k)) * vPoly j
    let d : P := MvPolynomial.rename Sum.inl detP * xPoly p * yPoly q
    let L := Localization.Away d
    ∀ (ψ : R₀ →ₐ[ℂ] L),
      (∀ k : {k : Fin m // k ≠ p}, ψ (X (.inl k)) * algebraMap P L (xPoly p) =
        algebraMap P L (xPoly k.1)) →
      (∀ k : {k : Fin m // k ≠ q}, ψ (X (.inr k)) * algebraMap P L (yPoly q) =
        algebraMap P L (yPoly k.1)) →
      RingHom.IsStandardSmoothOfRelativeDimension (m ^ 2 - m) ψ.toRingHom := by
  intro T P R₀ uPoly vPoly xPoly yPoly d L ψ hψx hψy
  let r₀ : Fin m := e (.inl i₀)
  let s₀ : Fin m := e (.inr j₀)
  have hr₀s₀ : r₀ ≠ s₀ := fun h => by
    have := e.injective h; exact Sum.inl_ne_inr this
  -- 1. Elementary row-shear automorphism of `P` mapping `xPoly k ↦ X (r₀, k)`, `yPoly k ↦ X (s₀, k)`
  let sumU (k : Fin m) : P :=
    ∑ i : {i : Fin (a + 1) // i ≠ i₀}, X (.inl (e (.inl i.1), k)) * X (.inr (.inl i))
  let sumV (k : Fin m) : P :=
    ∑ j : {j : Fin (b + 1) // j ≠ j₀}, X (.inl (e (.inr j.1), k)) * X (.inr (.inr j))
  let shearVal : (Fin m × Fin m) ⊕ T → P := fun z =>
    match z with
    | .inl (r, k) =>
      if r = r₀ then X (.inl (r₀, k)) - sumU k
      else if r = s₀ then X (.inl (s₀, k)) - sumV k
      else X (.inl (r, k))
    | .inr t => X (.inr t)
  let shear : P →ₐ[ℂ] P := MvPolynomial.aeval shearVal
  have hshear_X : ∀ z, shear (X z) = shearVal z := fun z => MvPolynomial.aeval_X shearVal z
  have hshear_sumU : ∀ k, shear (sumU k) = sumU k := by
    intro k
    dsimp only [sumU]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : e (.inl i.1) ≠ r₀ := fun h => i.2 (Sum.inl.inj (e.injective h))
    have h2 : e (.inl i.1) ≠ s₀ := fun h => Sum.inl_ne_inr (e.injective h)
    rw [map_mul, hshear_X, hshear_X]
    simp only [shearVal, h1, h2, ↓reduceIte]
  have hshear_sumV : ∀ k, shear (sumV k) = sumV k := by
    intro k
    dsimp only [sumV]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : e (.inr j.1) ≠ r₀ := fun h => Sum.inr_ne_inl (e.injective h)
    have h2 : e (.inr j.1) ≠ s₀ := fun h => j.2 (Sum.inr.inj (e.injective h))
    rw [map_mul, hshear_X, hshear_X]
    simp only [shearVal, h1, h2, ↓reduceIte]
  have hxPoly_eq : ∀ k, xPoly k = X (.inl (r₀, k)) + sumU k := by
    intro k
    dsimp only [xPoly, r₀, sumU]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h0 : X (.inl (e (.inl i₀), k)) * uPoly i₀ = X (.inl (e (.inl i₀), k)) := by
      simp [uPoly]
    rw [h0]
    congr 1
    rw [← Finset.sum_attach (Finset.univ.erase i₀)]
    refine Finset.sum_equiv (Equiv.subtypeEquivRight fun i => by simp) (fun _ => by simp) fun i _ => ?_
    simp only [uPoly, (Finset.mem_erase.mp i.2).1, ↓reduceDIte]
    rfl
  have hyPoly_eq : ∀ k, yPoly k = X (.inl (s₀, k)) + sumV k := by
    intro k
    dsimp only [yPoly, s₀, sumV]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have h0 : X (.inl (e (.inr j₀), k)) * vPoly j₀ = X (.inl (e (.inr j₀), k)) := by
      simp [vPoly]
    rw [h0]
    congr 1
    rw [← Finset.sum_attach (Finset.univ.erase j₀)]
    refine Finset.sum_equiv (Equiv.subtypeEquivRight fun j => by simp) (fun _ => by simp) fun j _ => ?_
    simp only [vPoly, (Finset.mem_erase.mp j.2).1, ↓reduceDIte]
    rfl
  have hshear_x : ∀ k, shear (xPoly k) = X (.inl (r₀, k)) := by
    intro k
    rw [hxPoly_eq, map_add, hshear_X, hshear_sumU]
    simp only [shearVal, ↓reduceIte, sub_add_cancel]
  have hshear_y : ∀ k, shear (yPoly k) = X (.inl (s₀, k)) := by
    intro k
    rw [hyPoly_eq, map_add, hshear_X, hshear_sumV]
    simp only [shearVal, hr₀s₀.symm, ↓reduceIte, sub_add_cancel]
  -- 2. Coordinates `(λ, μ, remaining matrix entries, T)` over `R₀`
  let σ := Bool ⊕ ({r : Fin m // r ≠ r₀ ∧ r ≠ s₀} × Fin m) ⊕ T
  have hcard : Nat.card σ = m ^ 2 - m := by
    rw [Nat.card_eq_fintype_card]
    simp only [σ, T, Fintype.card_sum, Fintype.card_bool, Fintype.card_prod,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have hrem : Fintype.card {r : Fin m // r ≠ r₀ ∧ r ≠ s₀} = m - 2 := by
      have : Fintype.card {r : Fin m // r ∈ ({r₀, s₀} : Finset (Fin m))ᶜ} = m - 2 := by
        rw [Fintype.card_coe, Finset.card_compl, Finset.card_pair hr₀s₀, Fintype.card_fin]
      convert this using 1
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun r => by simp)
    rw [hrem]
    have ha1 : a + 1 - 1 = a := by omega
    have hb1 : b + 1 - 1 = b := by omega
    rw [ha1, hb1]
    zify [show 2 ≤ m by omega, show m ≤ m ^ 2 by nlinarith]
    nlinarith
  let Q := MvPolynomial σ R₀
  let lam : Q := X (.inl true)
  let mu : Q := X (.inl false)
  let ΦPVal : (Fin m × Fin m) ⊕ T → Q := fun z =>
    match z with
    | .inl (r, k) =>
      if hr1 : r = r₀ then if hk : k = p then lam else lam * C (X (.inl ⟨k, hk⟩))
      else if hr2 : r = s₀ then if hk : k = q then mu else mu * C (X (.inr ⟨k, hk⟩))
      else X (.inr (.inl (⟨r, ⟨hr1, hr2⟩⟩, k)))
    | .inr t => X (.inr (.inr t))
  let ΦP : P →ₐ[ℂ] Q := MvPolynomial.aeval ΦPVal
  have hΦP_X : ∀ z, ΦP (X z) = ΦPVal z := fun z => MvPolynomial.aeval_X ΦPVal z
  let Φ : P →ₐ[ℂ] Q := ΦP.comp shear
  let dQ : Q := Φ d
  let LQ := Localization.Away dQ
  -- Forward map `f₁ : L →+* LQ`
  let f₁ : L →+* LQ := IsLocalization.Away.lift d (g := (algebraMap Q LQ).comp Φ.toRingHom)
    (by simpa [dQ] using IsLocalization.Away.algebraMap_isUnit dQ)
  -- Backward map `f₂ : LQ →+* L`
  let g₀Val : σ → L := fun s =>
    match s with
    | .inl true => algebraMap P L (xPoly p)
    | .inl false => algebraMap P L (yPoly q)
    | .inr (.inl (r, k)) => algebraMap P L (X (.inl (r.1, k)))
    | .inr (.inr t) => algebraMap P L (X (.inr t))
  let g₀ : Q →+* L := MvPolynomial.eval₂Hom ψ.toRingHom g₀Val
  have hg₀_C : ∀ r : R₀, g₀ (C r) = ψ r := fun r => MvPolynomial.eval₂Hom_C _ _ r
  have hg₀_X : ∀ s : σ, g₀ (X s) = g₀Val s := fun s => MvPolynomial.eval₂Hom_X' _ _ s
  have hg₀_sumU : ∀ k, g₀ (ΦP (sumU k)) = algebraMap P L (sumU k) := by
    intro k
    dsimp only [sumU]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : e (.inl i.1) ≠ r₀ := fun h => i.2 (Sum.inl.inj (e.injective h))
    have h2 : e (.inl i.1) ≠ s₀ := fun h => Sum.inl_ne_inr (e.injective h)
    rw [map_mul, map_mul, map_mul, hΦP_X, hΦP_X]
    simp only [ΦPVal, h1, h2, ↓reduceDIte, hg₀_X, g₀Val]
  have hg₀_sumV : ∀ k, g₀ (ΦP (sumV k)) = algebraMap P L (sumV k) := by
    intro k
    dsimp only [sumV]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : e (.inr j.1) ≠ r₀ := fun h => Sum.inr_ne_inl (e.injective h)
    have h2 : e (.inr j.1) ≠ s₀ := fun h => j.2 (Sum.inr.inj (e.injective h))
    rw [map_mul, map_mul, map_mul, hΦP_X, hΦP_X]
    simp only [ΦPVal, h1, h2, ↓reduceDIte, hg₀_X, g₀Val]
  have hg₀_comp_Φ : g₀.comp Φ.toRingHom = algebraMap P L := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ← MvPolynomial.algebraMap_eq (R := ℂ) (σ := (Fin m × Fin m) ⊕ T), AlgHom.commutes]
      rw [IsScalarTower.algebraMap_apply ℂ R₀ Q, MvPolynomial.algebraMap_eq, hg₀_C,
        AlgHom.commutes, IsScalarTower.algebraMap_apply ℂ P L]
    · rintro (⟨r, k⟩ | t)
      · change g₀ (ΦP (shear (X (.inl (r, k))))) = algebraMap P L (X (.inl (r, k)))
        rw [hshear_X]
        by_cases hr1 : r = r₀
        · rw [hr1]
          simp only [shearVal, ↓reduceIte, map_sub, hg₀_sumU, hΦP_X, ΦPVal, ↓reduceDIte]
          by_cases hk : k = p
          · rw [hk]
            simp only [↓reduceDIte, lam, hg₀_X, g₀Val]
            rw [hxPoly_eq p, map_add, add_sub_cancel_right]
          · simp only [hk, ↓reduceDIte, map_mul, lam, hg₀_X, g₀Val, hg₀_C]
            rw [mul_comm, hψx ⟨k, hk⟩, hxPoly_eq k, map_add, add_sub_cancel_right]
        · by_cases hr2 : r = s₀
          · rw [hr2]
            simp only [shearVal, hr2 ▸ hr1, ↓reduceIte, map_sub, hg₀_sumV, hΦP_X, ΦPVal,
              ↓reduceDIte]
            by_cases hk : k = q
            · rw [hk]
              simp only [↓reduceDIte, mu, hg₀_X, g₀Val]
              rw [hyPoly_eq q, map_add, add_sub_cancel_right]
            · simp only [hk, ↓reduceDIte, map_mul, mu, hg₀_X, g₀Val, hg₀_C]
              rw [mul_comm, hψy ⟨k, hk⟩, hyPoly_eq k, map_add, add_sub_cancel_right]
          · simp only [shearVal, hr1, hr2, ↓reduceIte, hΦP_X, ΦPVal, ↓reduceDIte, hg₀_X, g₀Val]
      · change g₀ (ΦP (shear (X (.inr t)))) = algebraMap P L (X (.inr t))
        rw [hshear_X, hΦP_X, hg₀_X]
  have hg₀_dQ : IsUnit (g₀ dQ) := by
    change IsUnit ((g₀.comp Φ.toRingHom) d)
    rw [hg₀_comp_Φ]
    exact IsLocalization.Away.algebraMap_isUnit d
  let f₂ : LQ →+* L := IsLocalization.Away.lift dQ (g := g₀) hg₀_dQ
  have hf₂₁ : f₂.comp f₁ = RingHom.id L := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro z
    simp only [RingHom.comp_apply, RingHom.id_apply, f₁, f₂]
    rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, IsLocalization.Away.lift_eq]
    exact RingHom.congr_fun hg₀_comp_Φ z
  have hΦ_xp : Φ (xPoly p) = lam := by
    rw [show Φ = ΦP.comp shear from rfl, AlgHom.comp_apply, hshear_x, hΦP_X]
    simp only [ΦPVal, ↓reduceDIte]
  have hΦ_yq : Φ (yPoly q) = mu := by
    rw [show Φ = ΦP.comp shear from rfl, AlgHom.comp_apply, hshear_y, hΦP_X]
    simp only [ΦPVal, hr₀s₀.symm, ↓reduceDIte]
  have hΦ_xk : ∀ k : {k : Fin m // k ≠ p}, Φ (xPoly k.1) = lam * C (X (.inl k)) := fun k => by
    rw [show Φ = ΦP.comp shear from rfl, AlgHom.comp_apply, hshear_x, hΦP_X]
    simp only [ΦPVal, k.2, ↓reduceDIte]
  have hΦ_yk : ∀ k : {k : Fin m // k ≠ q}, Φ (yPoly k.1) = mu * C (X (.inr k)) := fun k => by
    rw [show Φ = ΦP.comp shear from rfl, AlgHom.comp_apply, hshear_y, hΦP_X]
    simp only [ΦPVal, hr₀s₀.symm, k.2, ↓reduceDIte]
  have hd_unit_mul : IsUnit (algebraMap Q LQ (Φ (MvPolynomial.rename Sum.inl detP)) *
      algebraMap Q LQ lam * algebraMap Q LQ mu) := by
    have hd_unit : IsUnit (algebraMap Q LQ dQ) := IsLocalization.Away.algebraMap_isUnit dQ
    have hd_eq : algebraMap Q LQ dQ = algebraMap Q LQ (Φ (MvPolynomial.rename Sum.inl detP)) *
        algebraMap Q LQ lam * algebraMap Q LQ mu := by
      rw [← map_mul, ← map_mul]
      congr 1
      change Φ (MvPolynomial.rename Sum.inl detP * xPoly p * yPoly q) = _
      rw [map_mul, map_mul, hΦ_xp, hΦ_yq]
    exact hd_eq ▸ hd_unit
  have hlam_unit : IsUnit (algebraMap Q LQ lam) :=
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hd_unit_mul)
  have hmu_unit : IsUnit (algebraMap Q LQ mu) :=
    isUnit_of_mul_isUnit_right hd_unit_mul
  have hf₁₂ : f₁.comp f₂ = RingHom.id LQ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers dQ)
    have hcomp : (f₁.comp f₂).comp (algebraMap Q LQ) = (RingHom.id LQ).comp (algebraMap Q LQ) := by
      rw [RingHom.id_comp]
      apply MvPolynomial.ringHom_ext
      · intro r₀_el
        have hR : ((f₁.comp f₂).comp (algebraMap Q LQ)).comp (MvPolynomial.C : R₀ →+* Q) =
            (algebraMap Q LQ).comp MvPolynomial.C := by
          apply MvPolynomial.ringHom_ext
          · intro c
            simp only [RingHom.comp_apply, f₂, IsLocalization.Away.lift_eq, hg₀_C]
            change f₁ (ψ (algebraMap ℂ R₀ c)) = algebraMap Q LQ (algebraMap R₀ Q (algebraMap ℂ R₀ c))
            rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℂ P L]
            simp only [f₁, IsLocalization.Away.lift_eq, RingHom.comp_apply,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
              IsScalarTower.algebraMap_apply ℂ R₀ Q]
          · rintro (k | k)
            · apply hlam_unit.mul_left_cancel
              have hx := congrArg f₁ (hψx k)
              rw [map_mul] at hx
              have hfxp : f₁ (algebraMap P L (xPoly p)) = algebraMap Q LQ lam := by
                simp only [f₁, IsLocalization.Away.lift_eq, RingHom.comp_apply,
                  AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hΦ_xp]
              have hfxk : f₁ (algebraMap P L (xPoly k.1)) =
                  algebraMap Q LQ lam * algebraMap Q LQ (C (X (.inl k))) := by
                simp only [f₁, IsLocalization.Away.lift_eq, RingHom.comp_apply,
                  AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hΦ_xk k, map_mul]
              rw [hfxp, hfxk] at hx
              simp only [RingHom.comp_apply, f₂, IsLocalization.Away.lift_eq, hg₀_C]
              rw [mul_comm (algebraMap Q LQ lam), hx]
            · apply hmu_unit.mul_left_cancel
              have hy := congrArg f₁ (hψy k)
              rw [map_mul] at hy
              have hfyq : f₁ (algebraMap P L (yPoly q)) = algebraMap Q LQ mu := by
                simp only [f₁, IsLocalization.Away.lift_eq, RingHom.comp_apply,
                  AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hΦ_yq]
              have hfyk : f₁ (algebraMap P L (yPoly k.1)) =
                  algebraMap Q LQ mu * algebraMap Q LQ (C (X (.inr k))) := by
                simp only [f₁, IsLocalization.Away.lift_eq, RingHom.comp_apply,
                  AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hΦ_yk k, map_mul]
              rw [hfyq, hfyk] at hy
              simp only [RingHom.comp_apply, f₂, IsLocalization.Away.lift_eq, hg₀_C]
              rw [mul_comm (algebraMap Q LQ mu), hy]
        exact RingHom.congr_fun hR r₀_el
      · rintro (b | ⟨⟨r, hr1, hr2⟩, k⟩ | t)
        · cases b
          · simp only [RingHom.comp_apply, f₂, IsLocalization.Away.lift_eq, hg₀_X, g₀Val,
              f₁, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hΦ_yq]
            rfl
          · simp only [RingHom.comp_apply, f₂, IsLocalization.Away.lift_eq, hg₀_X, g₀Val,
              f₁, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hΦ_xp]
            rfl
        · simp only [RingHom.comp_apply, f₂, IsLocalization.Away.lift_eq, hg₀_X, g₀Val, f₁,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          congr 1
          change ΦP (shear (X (.inl (r, k)))) = _
          rw [hshear_X]
          simp only [shearVal, hr1, hr2, ↓reduceIte, hΦP_X, ΦPVal, ↓reduceDIte]
        · simp only [RingHom.comp_apply, f₂, IsLocalization.Away.lift_eq, hg₀_X, g₀Val, f₁,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          congr 1
          change ΦP (shear (X (.inr t))) = _
          rw [hshear_X, hΦP_X]
    exact hcomp
  let eL : LQ ≃+* L :=
    { f₂ with
      invFun := f₁
      left_inv := RingHom.congr_fun hf₁₂
      right_inv := RingHom.congr_fun hf₂₁ }
  have hψ_eq : ψ.toRingHom = eL.toRingHom.comp ((algebraMap Q LQ).comp (algebraMap R₀ Q)) := by
    apply RingHom.ext
    intro r
    change ψ r = f₂ (algebraMap Q LQ (C r))
    rw [IsLocalization.Away.lift_eq, hg₀_C]
  rw [hψ_eq]
  have h1 : RingHom.IsStandardSmoothOfRelativeDimension (m ^ 2 - m) (algebraMap R₀ Q) := by
    rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    rw [← hcard]
    exact Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial R₀ σ
  have h2 : RingHom.IsStandardSmoothOfRelativeDimension 0 (algebraMap Q LQ) := by
    rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    exact Algebra.IsStandardSmoothOfRelativeDimension.localization_away dQ
  have h3 : RingHom.IsStandardSmoothOfRelativeDimension 0 eL.toRingHom :=
    RingHom.IsStandardSmoothOfRelativeDimension.equiv eL
  simpa using h3.comp (h2.comp h1)

/-- If `f ≫ j` is smooth of relative dimension `d` and `j` is a monomorphism (e.g. an open
immersion), then `f` is smooth of relative dimension `d`. -/
private lemma smoothOfRelativeDimension_of_comp_mono {X U Y : Scheme.{0}} {d : ℕ}
    (f : X ⟶ U) (j : U ⟶ Y) [Mono j] [SmoothOfRelativeDimension d (f ≫ j)] :
    SmoothOfRelativeDimension d f := by
  have hpb : IsPullback (𝟙 X) f (f ≫ j) j := IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  exact (smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback hpb inferInstance

/-- Any morphism `y : Spec S ⟶ Spec R` equals `Spec.map` of its global-sections map conjugated
by `Scheme.ΓSpecIso`. -/
private lemma spec_hom_eq_map {R S : Type} [CommRing R] [CommRing S]
    (y : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) :
    y = Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ y.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of S)).hom) := by
  apply (cancel_mono (Spec (CommRingCat.of R)).toSpecΓ).mp
  rw [Scheme.toSpecΓ_naturality]
  rw [← SpecMap_ΓSpecIso_hom (CommRingCat.of S), ← SpecMap_ΓSpecIso_hom (CommRingCat.of R),
    ← Spec.map_comp, ← Spec.map_comp, Iso.hom_inv_id_assoc]

/-- If `X ⟶ Y` is covered at every point `x` by affine open immersions `iV : Spec B ⟶ X`
and `iU : Spec A ⟶ Y` with a commutative square `iV ≫ f = Spec.map φ ≫ iU` where `φ` is
standard smooth of relative dimension `d`, then `f` is smooth of relative dimension `d`. -/
private lemma smoothOfRelativeDimension_of_openImmersion_cover {X Y : Scheme.{0}} {d : ℕ}
    (f : X ⟶ Y)
    (h : ∀ x : X, ∃ (A B : Type) (_ : CommRing A) (_ : CommRing B)
      (φ : A →+* B) (iU : Spec (CommRingCat.of A) ⟶ Y) (iV : Spec (CommRingCat.of B) ⟶ X)
      (_ : IsOpenImmersion iU) (_ : IsOpenImmersion iV),
      x ∈ Set.range iV.base ∧
      iV ≫ f = Spec.map (CommRingCat.ofHom φ) ≫ iU ∧
      RingHom.IsStandardSmoothOfRelativeDimension d φ) :
    SmoothOfRelativeDimension d f := by
  choose A B _ _ φ iU iV _ _ hx hsq hφ using h
  have hsup : ⨆ x : X, (iV x).opensRange = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension d) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @SmoothOfRelativeDimension d) _ hsup]
  intro x
  have _hspec : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (φ x))) :=
    (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)).mpr
      (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso (φ x) (hφ x))
  have _hcomp : SmoothOfRelativeDimension (d + 0)
      (Spec.map (CommRingCat.ofHom (φ x)) ≫ iU x) :=
    smoothOfRelativeDimension_comp d 0 (Spec.map (CommRingCat.ofHom (φ x))) (iU x)
  rw [add_zero, ← hsq x] at _hcomp
  have hfac : (iV x).opensRange.ι ≫ f = (iV x).isoOpensRange.inv ≫ ((iV x) ≫ f) := by
    rw [← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
  rw [hfac]
  have h0 : SmoothOfRelativeDimension (0 + d) ((iV x).isoOpensRange.inv ≫ ((iV x) ≫ f)) :=
    smoothOfRelativeDimension_comp 0 d (iV x).isoOpensRange.inv ((iV x) ≫ f)
  simpa only [zero_add] using h0

/-- Standard affine chart `Spec ℂ[y_i : i ≠ s] ⟶ ℙ(Fin (k + 1); Spec ℂ)`. -/
private noncomputable def stdChart (k : ℕ) (s : Fin (k + 1)) :
    Spec (CommRingCat.of (MvPolynomial {i : Fin (k + 1) // i ≠ s} ℂ)) ⟶
      ProjectiveSpace.{0, 0} (Fin (k + 1)) (Spec (CommRingCat.of ℂ)) :=
  Spec.map (CommRingCat.ofHom (Proj.dehom ℂ s (X s) rfl).symm.toRingHom) ≫
    Proj.awayι (homogeneousSubmodule (Fin (k + 1)) ℂ) (X s) (Proj.X_mem_one ℂ s) one_pos ≫
    (standardProjectiveComparison k).hom

private lemma stdChart_props (k : ℕ) (s : Fin (k + 1)) :
    IsOpenImmersion (stdChart k s) ∧
      stdChart k s ≫ ProjectiveSpace.toBase (Fin (k + 1)) (Spec (CommRingCat.of ℂ)) =
        Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (MvPolynomial {i : Fin (k + 1) // i ≠ s} ℂ))) ∧
      (∀ y : ProjectiveSpace.{0, 0} (Fin (k + 1)) (Spec (CommRingCat.of ℂ)),
        ∃ t : Fin (k + 1), y ∈ Set.range (stdChart k t).base) := by
  have hiso : ∀ t : Fin (k + 1),
      IsIso (Spec.map (CommRingCat.ofHom (Proj.dehom ℂ t (X t) rfl).symm.toRingHom)) := fun t => by
    change IsIso (Spec.map (Proj.dehom ℂ t (X t) rfl).symm.toRingEquiv.toCommRingCatIso.hom)
    infer_instance
  refine ⟨?_, ?_, ?_⟩
  · have := hiso s
    dsimp only [stdChart]
    infer_instance
  · dsimp only [stdChart]
    simp only [Category.assoc, standardProjectiveComparison_hom_toBase k,
      Proj.awayι_projToSpec (Fin (k + 1)) ℂ (X s) (Proj.X_mem_one ℂ s), ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    exact (Proj.dehom ℂ s (X s) rfl).symm.commutes c
  · intro y
    let y' := (standardProjectiveComparison k).inv.base y
    obtain ⟨t, wt, hwt⟩ : ∃ t : Fin (k + 1),
        y' ∈ Set.range
          (Proj.awayι (homogeneousSubmodule (Fin (k + 1)) ℂ) (X t) (Proj.X_mem_one ℂ t) one_pos).base := by
      have hc := (Proj.standardCover (Fin (k + 1)) ℂ).covers y'
      exact ⟨(Proj.standardCover (Fin (k + 1)) ℂ).idx y', hc⟩
    have := hiso t
    let eSpec := Spec.map (CommRingCat.ofHom (Proj.dehom ℂ t (X t) rfl).symm.toRingHom)
    refine ⟨t, (inv eSpec).base wt, ?_⟩
    dsimp only [stdChart]
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
      show eSpec.base ((inv eSpec).base wt) = wt from by
        rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl,
      hwt]
    dsimp only [y']
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl

/-- A projective coordinate point whose `s`-th coordinate is a unit factors through `stdChart k s`,
and conversely if the point lands in `range (stdChart k s)` then `u s ∉ w.asIdeal`. -/
private lemma projectiveCoordinatePoint_stdChart {k : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
    (u : Fin (k + 1) → A) (hu : Ideal.span (Set.range u) = ⊤) (s : Fin (k + 1)) :
    (∀ (hs : IsUnit (u s)) (g : MvPolynomial {i : Fin (k + 1) // i ≠ s} ℂ →ₐ[ℂ] A),
      (∀ i : {i : Fin (k + 1) // i ≠ s}, g (X i) * u s = u i.1) →
      projectiveCoordinatePoint (R := ℂ) u hu =
        Spec.map (CommRingCat.ofHom g.toRingHom) ≫ stdChart k s) ∧
    (∀ w : Spec (CommRingCat.of A),
      (projectiveCoordinatePoint (R := ℂ) u hu).base w ∈ Set.range (stdChart k s).base →
      u s ∉ w.asIdeal) := by
  let σ := Fin (k + 1)
  let R₀ := ULift.{0, 0} ℤ
  let algZℂ : Algebra R₀ ℂ := ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra
  let 𝒜 := homogeneousSubmodule σ R₀
  have hstd_snd : stdChart k s ≫
      pullback.snd (terminal.from (Spec (CommRingCat.of ℂ))) (terminal.from (Proj 𝒜)) =
      Spec.map (CommRingCat.ofHom
        ((Proj.dehom ℂ s (Proj.gradedMap R₀ ℂ (X s)) (Proj.gradedMap_X R₀ ℂ s)).symm.toRingHom.comp
          (Away.map (Proj.gradedMap R₀ ℂ) (X s)))) ≫
      Proj.awayι 𝒜 (X s) (Proj.X_mem_one R₀ s) one_pos := by
    dsimp only [stdChart, ProjectiveSpace]
    rw [Category.assoc, Category.assoc]
    erw [standardProjectiveComparison_hom_snd k]
    have hgs : Proj.gradedMap R₀ ℂ (X s) = X s := Proj.gradedMap_X R₀ ℂ s
    have hstep : ∀ (g : MvPolynomial σ ℂ) (hg : g = X s),
        Spec.map (CommRingCat.ofHom (Proj.dehom ℂ s g hg).symm.toRingHom) ≫
          Proj.awayι (homogeneousSubmodule σ ℂ) g (hg ▸ Proj.X_mem_one ℂ s) one_pos =
        Spec.map (CommRingCat.ofHom (Proj.dehom ℂ s (X s) rfl).symm.toRingHom) ≫
          Proj.awayι (homogeneousSubmodule σ ℂ) (X s) (Proj.X_mem_one ℂ s) one_pos := by
      rintro _ rfl; rfl
    rw [← Category.assoc, ← hstep _ hgs, Category.assoc]
    have hmap := Proj.awayι_comp_map (Proj.gradedMap R₀ ℂ)
      (Proj.irrelevant_le_map_gradedMap σ R₀ ℂ) one_pos (X s) (Proj.X_mem_one R₀ s)
    erw [hmap]
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  obtain ⟨hf, hp⟩ := projectiveCoordinatePoint_snd (R := ℂ) u hu
  let eA := Scheme.ΓSpecIso (CommRingCat.of A)
  let ev : MvPolynomial σ R₀ →+* A := eval₂Hom ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) u
  let f : MvPolynomial σ R₀ →+* Γ(Spec (CommRingCat.of A), ⊤) := eA.inv.hom.comp ev
  constructor
  · intro hs g hg
    apply pullback.hom_ext
    · change projectiveCoordinatePoint (R := ℂ) u hu ≫
          ProjectiveSpace.toBase (Fin (k + 1)) (Spec (CommRingCat.of ℂ)) =
        (Spec.map (CommRingCat.ofHom g.toRingHom) ≫ stdChart k s) ≫
          ProjectiveSpace.toBase (Fin (k + 1)) (Spec (CommRingCat.of ℂ))
      rw [projectiveCoordinatePoint_toBase, Category.assoc, (stdChart_props k s).2.1,
        ← Spec.map_comp]
      congr 1
      refine CommRingCat.hom_ext (RingHom.ext fun c => (g.commutes c).symm)
    · dsimp only [ProjectiveSpace] at hp ⊢
      erw [hp]
      erw [Category.assoc]
      erw [hstd_snd]
      rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
      have hfu_top : IsUnit (f (X s)) := by
        have : f (X s) = eA.inv.hom (u s) := by simp [f, ev]
        rw [this]; exact hs.map eA.inv.hom.toMonoidHom
      let U := (Spec (CommRingCat.of A)).basicOpen (f (X s))
      have hU : U = ⊤ := Scheme.basicOpen_of_isUnit _ hfu_top
      have hres := congrArg (fun k => k ≫ (Proj.basicOpen 𝒜 (X s)).ι)
        (Proj.fromOfGlobalSections_resLE 𝒜 f hf one_pos (Proj.X_mem_one R₀ s))
      rw [Scheme.Hom.resLE_comp_ι,
        TauCeti.ProjectiveSpectrum.toBasicOpenOfGlobalSections_eq 𝒜 f one_pos (Proj.X_mem_one R₀ s),
        Category.assoc, Category.assoc, Proj.basicOpenIsoSpec_inv_ι] at hres
      let r : Γ(Spec (CommRingCat.of A), ⊤) →+* Γ(Spec (CommRingCat.of A), U) :=
        ((Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top).op).hom
      have hfu_U : IsUnit ((r.comp f) (X s)) := by
        exact (Spec (CommRingCat.of A)).toRingedSpace.isUnit_res_basicOpen (f (X s))
      have hlift_eq : Away.lift 𝒜 (r.comp f) hfu_U =
          r.comp (Away.lift 𝒜 f hfu_top) := by
        ext z
        obtain ⟨n, p, hp', rfl⟩ := Away.mk_surjective 𝒜 (Proj.X_mem_one R₀ s) z
        rw [Away.lift_mk (r.comp f) hfu_U]
        dsimp only [RingHom.comp_apply]
        rw [Away.lift_mk f hfu_top]
        rw [map_mul]
        congr 1
        have h2 : (↑(hfu_U.unit ^ n)⁻¹ : Γ(Spec (CommRingCat.of A), U)) * r (f (X s)) ^ n = 1 := by
          have h0 := Units.inv_mul (hfu_U.unit ^ n)
          rwa [Units.val_pow_eq_pow_val, IsUnit.unit_spec] at h0
        have h3 : r ↑(hfu_top.unit ^ n)⁻¹ * r (f (X s)) ^ n = 1 := by
          rw [← map_pow, ← map_mul]
          have : (↑(hfu_top.unit ^ n)⁻¹ : Γ(Spec (CommRingCat.of A), ⊤)) * f (X s) ^ n = 1 := by
            have h0 := Units.inv_mul (hfu_top.unit ^ n)
            rwa [Units.val_pow_eq_pow_val, IsUnit.unit_spec] at h0
          rw [this, map_one]
        exact ((hfu_top.map r.toMonoidHom).pow n).mul_right_cancel (h2.trans h3.symm)
      have hU_toSpec : U.toSpecΓ ≫ Spec.map ((Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top).op) =
          U.ι ≫ (Spec (CommRingCat.of A)).toSpecΓ := by
        simp [Scheme.Hom.appLE, Scheme.Hom.resLE]
      erw [hlift_eq, CommRingCat.ofHom_comp, Spec.map_comp_assoc] at hres
      rw [show Spec.map (CommRingCat.ofHom r) =
        Spec.map ((Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top).op) from rfl,
        reassoc_of% hU_toSpec] at hres
      have : IsIso U.ι := by
        rw [hU, ← Scheme.topIso_hom]; infer_instance
      let gTop : Away 𝒜 (X s) →+* Γ(Spec (CommRingCat.of A), ⊤) := Away.lift 𝒜 f hfu_top
      have hfrom : Proj.fromOfGlobalSections 𝒜 f hf =
          (Spec (CommRingCat.of A)).toSpecΓ ≫
            Spec.map (CommRingCat.ofHom (S := Γ(Spec (CommRingCat.of A), ⊤)) gTop) ≫
            Proj.awayι 𝒜 (X s) (Proj.X_mem_one R₀ s) one_pos :=
        (cancel_epi U.ι).mp hres
      rw [hfrom, show (Spec (CommRingCat.of A)).toSpecΓ = Spec.map eA.hom from by
        have := Scheme.isoSpec_Spec_inv (CommRingCat.of A)
        rw [← cancel_mono (Scheme.isoSpec (Spec (CommRingCat.of A))).inv]
        change (Spec (CommRingCat.of A)).isoSpec.hom ≫ (Spec (CommRingCat.of A)).isoSpec.inv = _
        rw [Iso.hom_inv_id, this, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id],
        ← Spec.map_comp_assoc]
      congr 2
      apply CommRingCat.hom_ext
      refine RingHom.ext fun z => ?_
      obtain ⟨q, rfl⟩ := (Proj.dehom R₀ s (X s) rfl).surjective z
      have heq : (eA.hom.hom.comp gTop).comp (Proj.dehom R₀ s (X s) rfl).toRingHom =
          (g.toRingHom.comp
            ((Proj.dehom ℂ s (Proj.gradedMap R₀ ℂ (X s)) (Proj.gradedMap_X R₀ ℂ s)).symm.toRingHom.comp
              (Away.map (Proj.gradedMap R₀ ℂ) (X s)))).comp (Proj.dehom R₀ s (X s) rfl).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · rintro ⟨n⟩
          have h1 : (C (ULift.up n : R₀) : MvPolynomial {i // i ≠ s} R₀) = (n : MvPolynomial {i // i ≠ s} R₀) := by
            change (C (n : R₀) : MvPolynomial {i // i ≠ s} R₀) = _
            rw [map_intCast]
          rw [h1, map_intCast, map_intCast]
        · intro i
          change eA.hom.hom (Away.lift 𝒜 f hfu_top (Proj.dehom R₀ s (X s) rfl (X i))) =
            g ((Proj.dehom ℂ s (Proj.gradedMap R₀ ℂ (X s)) (Proj.gradedMap_X R₀ ℂ s)).symm
              (Away.map (Proj.gradedMap R₀ ℂ) (X s) (Proj.dehom R₀ s (X s) rfl (X i))))
          rw [Proj.dehom_apply, Proj.awayMap_dehomAux]
          have hrhs : (Proj.dehom ℂ s (Proj.gradedMap R₀ ℂ (X s)) (Proj.gradedMap_X R₀ ℂ s)).symm
              (Proj.dehomAux ℂ s (Proj.gradedMap R₀ ℂ (X s)) (Proj.gradedMap_X R₀ ℂ s)
                (MvPolynomial.map (algebraMap R₀ ℂ) (X i))) = X i := by
            rw [map_X]
            exact (Proj.dehom ℂ s (Proj.gradedMap R₀ ℂ (X s))
              (Proj.gradedMap_X R₀ ℂ s)).symm_apply_apply (X i)
          rw [hrhs]
          apply hs.mul_right_cancel
          rw [hg i]
          rw [Proj.dehomAux, aeval_X, Proj.mkX,
            Away.lift_mk f hfu_top (Proj.X_mem_one R₀ s) 1 (X i.1) (Proj.X_mem_one R₀ i.1)]
          simp only [pow_one, map_mul]
          have hu_eq : u s = eA.hom.hom (f (X s)) := by
            simp [f, ev]
          rw [hu_eq, mul_assoc, ← map_mul, hfu_top.val_inv_mul, map_one, mul_one]
          simp [f, ev]
      exact RingHom.congr_fun heq q
  · rintro w ⟨t, ht⟩
    have hmem : (pullback.snd (terminal.from (Spec (CommRingCat.of ℂ))) (terminal.from (Proj 𝒜))).base
        ((projectiveCoordinatePoint (R := ℂ) u hu).base w) ∈ Proj.basicOpen 𝒜 (X s) := by
      rw [← ht]
      change (stdChart k s ≫ pullback.snd _ _).base t ∈ Proj.basicOpen 𝒜 (X s)
      rw [hstd_snd, ← Proj.opensRange_awayι 𝒜 (X s) (Proj.X_mem_one R₀ s) one_pos]
      exact ⟨_, rfl⟩
    have hw : w ∈ ((projectiveCoordinatePoint (R := ℂ) u hu ≫ pullback.snd _ _) ⁻¹ᵁ
        Proj.basicOpen 𝒜 (X s)) := hmem
    erw [hp, Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hf one_pos (Proj.X_mem_one R₀ s)] at hw
    rw [show f (X s) = eA.inv.hom (u s) by simp [f, ev]] at hw
    simp [eA] at hw
    exact hw

/-- Pullback of two open immersions over a common base is an open immersion whose range consists of
points whose two projections lie in the respective ranges. -/
private lemma isOpenImmersion_pullback_map_and_range {U₁ U₂ Y₁ Y₂ S : Scheme.{0}}
    (f₁ : U₁ ⟶ S) (f₂ : U₂ ⟶ S) (g₁ : Y₁ ⟶ S) (g₂ : Y₂ ⟶ S)
    (i₁ : U₁ ⟶ Y₁) (i₂ : U₂ ⟶ Y₂) [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    (w₁ : f₁ ≫ 𝟙 S = i₁ ≫ g₁) (w₂ : f₂ ≫ 𝟙 S = i₂ ≫ g₂) :
    IsOpenImmersion (pullback.map f₁ f₂ g₁ g₂ i₁ i₂ (𝟙 S) w₁ w₂) ∧
      ∀ z : ↥(pullback g₁ g₂),
        (pullback.fst g₁ g₂).base z ∈ Set.range i₁.base →
        (pullback.snd g₁ g₂).base z ∈ Set.range i₂.base →
        z ∈ Set.range (pullback.map f₁ f₂ g₁ g₂ i₁ i₂ (𝟙 S) w₁ w₂).base := by
  let P := pullback g₁ g₂
  let P₁ := pullback (pullback.fst g₁ g₂) i₁
  let P₁₂ := pullback (pullback.fst (pullback.fst g₁ g₂) i₁ ≫ pullback.snd g₁ g₂) i₂
  let p₁ : P₁ ⟶ P := pullback.fst (pullback.fst g₁ g₂) i₁
  let p₂ : P₁₂ ⟶ P₁ := pullback.fst (p₁ ≫ pullback.snd g₁ g₂) i₂
  have h1 : IsPullback p₁ (pullback.snd (pullback.fst g₁ g₂) i₁) (pullback.fst g₁ g₂) i₁ :=
    IsPullback.of_hasPullback _ _
  have h2 : IsPullback p₂ (pullback.snd (p₁ ≫ pullback.snd g₁ g₂) i₂) (p₁ ≫ pullback.snd g₁ g₂) i₂ :=
    IsPullback.of_hasPullback _ _
  have : IsOpenImmersion p₁ := MorphismProperty.pullback_fst (P := @IsOpenImmersion) (pullback.fst g₁ g₂) i₁ inferInstance
  have : IsOpenImmersion p₂ := MorphismProperty.pullback_fst (P := @IsOpenImmersion) (p₁ ≫ pullback.snd g₁ g₂) i₂ inferInstance
  let α : P₁₂ ⟶ pullback f₁ f₂ :=
    pullback.lift (p₂ ≫ pullback.snd (pullback.fst g₁ g₂) i₁)
      (pullback.snd (p₁ ≫ pullback.snd g₁ g₂) i₂) (by
        simp only [Category.assoc]
        rw [show f₁ = i₁ ≫ g₁ from by simpa using w₁,
          show f₂ = i₂ ≫ g₂ from by simpa using w₂,
          ← pullback.condition_assoc, pullback.condition,
          show p₂ ≫ pullback.fst (pullback.fst g₁ g₂) i₁ ≫ pullback.snd g₁ g₂ ≫ g₂ =
            (p₂ ≫ (p₁ ≫ pullback.snd g₁ g₂)) ≫ g₂ by simp [p₁, Category.assoc],
          pullback.condition, Category.assoc])
  let β : pullback f₁ f₂ ⟶ P₁₂ :=
    pullback.lift
      (pullback.lift (pullback.map f₁ f₂ g₁ g₂ i₁ i₂ (𝟙 S) w₁ w₂) (pullback.fst f₁ f₂)
        (by simp))
      (pullback.snd f₁ f₂) (by simp)
  have hαβ : α ≫ β = 𝟙 P₁₂ := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · apply pullback.hom_ext
        · simp only [Category.assoc, β, pullback.lift_fst, pullback.lift_fst_assoc,
            α, Category.id_comp, pullback.condition, pullback.map]
          rfl
        · simp only [Category.assoc, β, pullback.lift_fst, pullback.lift_snd,
            α, Category.id_comp, pullback.map, pullback.lift_snd_assoc]
          exact (show p₂ ≫ p₁ ≫ pullback.snd g₁ g₂ =
            pullback.snd (p₁ ≫ pullback.snd g₁ g₂) i₂ ≫ i₂ from pullback.condition).symm
      · simp only [Category.assoc, β, pullback.lift_snd, α,
          pullback.lift_fst, Category.id_comp]
        rfl
    · simp only [Category.assoc, β, pullback.lift_snd, α, Category.id_comp]
      rfl
  have hβα : β ≫ α = 𝟙 (pullback f₁ f₂) := by
    apply pullback.hom_ext <;> simp only [α, β, p₁, p₂, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, pullback.lift_snd, Category.id_comp]
  have hfac : pullback.map f₁ f₂ g₁ g₂ i₁ i₂ (𝟙 S) w₁ w₂ = β ≫ p₂ ≫ p₁ := by
    simp [β, p₁, p₂]
  have : IsIso β := ⟨α, hβα, hαβ⟩
  refine ⟨by rw [hfac]; infer_instance, ?_⟩
  intro z hz₁ hz₂
  have hmem₁ : z ∈ Set.range p₁.base := by
    rw [Scheme.Pullback.range_fst]; exact hz₁
  obtain ⟨z₁, rfl⟩ := hmem₁
  have hmem₂ : z₁ ∈ Set.range p₂.base := by
    rw [Scheme.Pullback.range_fst]; exact hz₂
  obtain ⟨z₂, rfl⟩ := hmem₂
  refine ⟨α.base z₂, ?_⟩
  rw [hfac, ← Scheme.Hom.comp_apply, ← Category.assoc, hαβ, Category.id_comp]
  rfl

/-- `Spec R[α ⊕ β]` is the pullback of `Spec R[α]` and `Spec R[β]` over `Spec R`. -/
private lemma isPullback_spec_mvPolySum (R : Type) [CommRing R] (α β : Type) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := R) (Sum.inl : α → α ⊕ β)).toRingHom))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := R) (Sum.inr : β → α ⊕ β)).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial α R))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial β R)))) := by
  refine isPullback_SpecMap_of_isPushout _ _ _ _ ?_
  let eqv := (MvPolynomial.tensorEquivSum R α β R).toRingEquiv.toCommRingCatIso
  refine (CommRingCat.isPushout_tensorProduct R (MvPolynomial α R) (MvPolynomial β R)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) eqv (by simp) (by simp) ?_ ?_
  · apply CommRingCat.hom_ext; refine RingHom.ext fun p => ?_
    simp [eqv, MvPolynomial.tensorEquivSum_tmul_one]
  · apply CommRingCat.hom_ext; refine RingHom.ext fun q => ?_
    simp [eqv, MvPolynomial.tensorEquivSum_one_tmul]
    rw [MvPolynomial.map_id]

/-- `Spec S[α]` is the pullback of `Spec S` and `Spec R[α]` over `Spec R`. -/
private lemma isPullback_spec_mvPolyBaseChange (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S] (α : Type) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap S (MvPolynomial α S))))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap R S) : MvPolynomial α R →+* MvPolynomial α S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial α R)))) := by
  refine isPullback_SpecMap_of_isPushout _ _ _ _ ?_
  let eqv := (MvPolynomial.algebraTensorAlgEquiv (σ := α) R S).toRingEquiv.toCommRingCatIso
  refine (CommRingCat.isPushout_tensorProduct R S (MvPolynomial α R)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) eqv (by simp) (by simp) ?_ ?_
  · apply CommRingCat.hom_ext; refine RingHom.ext fun s => ?_
    simp [eqv, MvPolynomial.algebraTensorAlgEquiv_tmul, Algebra.smul_def]
  · apply CommRingCat.hom_ext; refine RingHom.ext fun q => ?_
    simp [eqv, MvPolynomial.algebraTensorAlgEquiv_tmul]

/-- Transport `chart_ringHom_isStandardSmoothOfRelativeDimension` to the localization of
`R_GLm[T]` away from `xE p * yE q`. -/
private lemma eloc_chart_isStandardSmooth
    (m a b : ℕ) (hm : m = a + b + 2)
    (e : Fin (a + 1) ⊕ Fin (b + 1) ≃ Fin m)
    (detPolyM : MvPolynomial (Fin m × Fin m) ℂ)
    (i₀ : Fin (a + 1)) (j₀ : Fin (b + 1)) (p q : Fin m) :
    let R_GLm := Localization.Away detPolyM
    let T := {i : Fin (a + 1) // i ≠ i₀} ⊕ {j : Fin (b + 1) // j ≠ j₀}
    let E := MvPolynomial T R_GLm
    let uE : Fin (a + 1) → E := fun i => if h : i = i₀ then 1 else MvPolynomial.X (.inl ⟨i, h⟩)
    let vE : Fin (b + 1) → E := fun j => if h : j = j₀ then 1 else MvPolynomial.X (.inr ⟨j, h⟩)
    let xE : Fin m → E := fun k =>
      ∑ i, C (algebraMap (MvPolynomial (Fin m × Fin m) ℂ) R_GLm (MvPolynomial.X (e (.inl i), k))) * uE i
    let yE : Fin m → E := fun k =>
      ∑ j, C (algebraMap (MvPolynomial (Fin m × Fin m) ℂ) R_GLm (MvPolynomial.X (e (.inr j), k))) * vE j
    let R₀ := MvPolynomial ({k : Fin m // k ≠ p} ⊕ {k : Fin m // k ≠ q}) ℂ
    let Eloc := Localization.Away (xE p * yE q)
    ∀ (ψ : R₀ →ₐ[ℂ] Eloc),
      (∀ k : {k : Fin m // k ≠ p}, ψ (MvPolynomial.X (.inl k)) * algebraMap E Eloc (xE p) =
        algebraMap E Eloc (xE k.1)) →
      (∀ k : {k : Fin m // k ≠ q}, ψ (MvPolynomial.X (.inr k)) * algebraMap E Eloc (yE q) =
        algebraMap E Eloc (yE k.1)) →
      RingHom.IsStandardSmoothOfRelativeDimension (m ^ 2 - m) ψ.toRingHom := by
  intro R_GLm T E uE vE xE yE R₀ Eloc ψ hψx hψy
  let P := MvPolynomial ((Fin m × Fin m) ⊕ T) ℂ
  let uPoly : Fin (a + 1) → P := fun i => if h : i = i₀ then 1 else MvPolynomial.X (.inr (.inl ⟨i, h⟩))
  let vPoly : Fin (b + 1) → P := fun j => if h : j = j₀ then 1 else MvPolynomial.X (.inr (.inr ⟨j, h⟩))
  let xPoly : Fin m → P := fun k => ∑ i, MvPolynomial.X (.inl (e (.inl i), k)) * uPoly i
  let yPoly : Fin m → P := fun k => ∑ j, MvPolynomial.X (.inl (e (.inr j), k)) * vPoly j
  let d : P := MvPolynomial.rename Sum.inl detPolyM * xPoly p * yPoly q
  let L := Localization.Away d
  let toE : P →ₐ[ℂ] E :=
    MvPolynomial.aeval (Sum.elim
      (fun ij => C (algebraMap (MvPolynomial (Fin m × Fin m) ℂ) R_GLm (MvPolynomial.X ij)))
      (fun t => MvPolynomial.X t))
  have htoE_X : ∀ z, toE (MvPolynomial.X z) =
      Sum.elim (fun ij => C (algebraMap (MvPolynomial (Fin m × Fin m) ℂ) R_GLm (MvPolynomial.X ij)))
        (fun t => MvPolynomial.X t) z := fun z => by
    dsimp only [toE]; exact MvPolynomial.aeval_X _ z
  have htoE_C : ∀ c : ℂ, toE (C c) = C (algebraMap ℂ R_GLm c) := fun c => by
    rw [show (C c : P) = algebraMap ℂ P c from rfl, AlgHom.commutes,
      IsScalarTower.algebraMap_apply ℂ R_GLm E, MvPolynomial.algebraMap_eq]
  have htoE_det : toE (MvPolynomial.rename Sum.inl detPolyM) =
      C (algebraMap (MvPolynomial (Fin m × Fin m) ℂ) R_GLm detPolyM) := by
    have : ∀ f : MvPolynomial (Fin m × Fin m) ℂ,
        toE (MvPolynomial.rename Sum.inl f) =
          C (algebraMap (MvPolynomial (Fin m × Fin m) ℂ) R_GLm f) := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C c =>
        rw [rename_C, htoE_C]
        rfl
      | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | mul_X f ij hf => rw [map_mul, rename_X, map_mul, hf, htoE_X, Sum.elim_inl, map_mul, map_mul]
    exact this detPolyM
  have htoE_x : ∀ k, toE (xPoly k) = xE k := fun k => by
    simp only [xPoly, xE, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [htoE_X, Sum.elim_inl]
    congr 1
    dsimp only [uPoly, uE]; split_ifs
    · exact map_one toE
    · rw [htoE_X, Sum.elim_inr]
  have htoE_y : ∀ k, toE (yPoly k) = yE k := fun k => by
    simp only [yPoly, yE, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [htoE_X, Sum.elim_inl]
    congr 1
    dsimp only [vPoly, vE]; split_ifs
    · exact map_one toE
    · rw [htoE_X, Sum.elim_inr]
  have hxy_unit : IsUnit (algebraMap E Eloc (xE p * yE q)) :=
    IsLocalization.Away.algebraMap_isUnit (xE p * yE q)
  rw [map_mul, IsUnit.mul_iff] at hxy_unit
  have hd_unit_Eloc : IsUnit (algebraMap E Eloc (toE d)) := by
    rw [show d = MvPolynomial.rename Sum.inl detPolyM * (xPoly p * yPoly q) from by ring,
      map_mul, map_mul, map_mul, map_mul, htoE_det, htoE_x, htoE_y]
    exact (((IsLocalization.Away.algebraMap_isUnit detPolyM).map C.toMonoidHom).map
      (algebraMap E Eloc).toMonoidHom).mul (hxy_unit.1.mul hxy_unit.2)
  let f₁ : L →+* Eloc :=
    IsLocalization.Away.lift d (g := (algebraMap E Eloc).comp toE.toRingHom) hd_unit_Eloc
  have hd_unit_L : IsUnit (algebraMap P L (MvPolynomial.rename Sum.inl detPolyM * (xPoly p * yPoly q))) := by
    have h0 : IsUnit (algebraMap P L d) := IsLocalization.Away.algebraMap_isUnit d
    rwa [show algebraMap P L d = algebraMap P L (MvPolynomial.rename Sum.inl detPolyM * (xPoly p * yPoly q))
      from congrArg (algebraMap P L) (mul_assoc _ _ _)] at h0
  rw [map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff] at hd_unit_L
  let detL_unit : IsUnit (((algebraMap P L).comp (MvPolynomial.rename (R := ℂ) Sum.inl).toRingHom) detPolyM) :=
    hd_unit_L.1
  let rToL : R_GLm →+* L :=
    IsLocalization.Away.lift detPolyM
      (g := (algebraMap P L).comp (MvPolynomial.rename (R := ℂ) Sum.inl).toRingHom) detL_unit
  let eToL : E →+* L := eval₂Hom rToL (fun t => algebraMap P L (MvPolynomial.X (.inr t)))
  have heToL_toE : ∀ f : P, eToL (toE f) = algebraMap P L f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [htoE_C, MvPolynomial.eval₂Hom_C,
        show algebraMap ℂ R_GLm c = algebraMap (MvPolynomial (Fin m × Fin m) ℂ) R_GLm (C c)
          from rfl]
      dsimp only [rToL]
      rw [IsLocalization.Away.lift_eq]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C]
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X f z hf =>
      rw [map_mul, map_mul, map_mul, hf, htoE_X]
      congr 1
      cases z with
      | inl ij =>
        rw [Sum.elim_inl, MvPolynomial.eval₂Hom_C]
        dsimp only [rToL]
        rw [IsLocalization.Away.lift_eq]
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
      | inr t =>
        rw [Sum.elim_inr]
        exact MvPolynomial.eval₂Hom_X' rToL _ t
  have hxy_unit_L : IsUnit (eToL (xE p * yE q)) := by
    rw [← htoE_x p, ← htoE_y q, ← map_mul, heToL_toE, map_mul]
    exact IsUnit.mul hd_unit_L.2.1 hd_unit_L.2.2
  let f₂ : Eloc →+* L := IsLocalization.Away.lift (xE p * yE q) (g := eToL) hxy_unit_L
  have hf₁₂ : ∀ z : Eloc, f₁ (f₂ z) = z := by
    have hcomp : f₁.comp f₂ = RingHom.id Eloc := by
      refine IsLocalization.ringHom_ext (Submonoid.powers (xE p * yE q)) ?_
      apply MvPolynomial.ringHom_ext
      · intro r
        refine RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers detPolyM)
          (j := ((f₁.comp f₂).comp (algebraMap E Eloc)).comp C)
          (k := ((RingHom.id Eloc).comp (algebraMap E Eloc)).comp C) ?_) r
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, RingHom.id_apply]
          dsimp only [f₂]
          rw [IsLocalization.Away.lift_eq]
          dsimp only [eToL]
          rw [MvPolynomial.eval₂Hom_C]
          dsimp only [rToL]
          rw [IsLocalization.Away.lift_eq]
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C]
          dsimp only [f₁]
          rw [IsLocalization.Away.lift_eq]
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, htoE_C]
          rfl
        · intro ij
          simp only [RingHom.comp_apply, RingHom.id_apply]
          dsimp only [f₂]
          rw [IsLocalization.Away.lift_eq]
          dsimp only [eToL]
          rw [MvPolynomial.eval₂Hom_C]
          dsimp only [rToL]
          rw [IsLocalization.Away.lift_eq]
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
          dsimp only [f₁]
          rw [IsLocalization.Away.lift_eq]
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, htoE_X, Sum.elim_inl]
      · intro t
        simp only [RingHom.comp_apply, RingHom.id_apply]
        dsimp only [f₂]
        rw [IsLocalization.Away.lift_eq]
        dsimp only [eToL]
        rw [MvPolynomial.eval₂Hom_X']
        dsimp only [f₁]
        rw [IsLocalization.Away.lift_eq]
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, htoE_X, Sum.elim_inr]
    exact fun z => RingHom.congr_fun hcomp z
  have hf₂₁ : ∀ z : L, f₂ (f₁ z) = z := by
    have hcomp : f₂.comp f₁ = RingHom.id L := by
      refine IsLocalization.ringHom_ext (Submonoid.powers d) ?_
      refine RingHom.ext fun f => ?_
      simp only [RingHom.comp_apply, RingHom.id_apply]
      dsimp only [f₁]
      rw [IsLocalization.Away.lift_eq]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      dsimp only [f₂]
      rw [IsLocalization.Away.lift_eq, heToL_toE]
    exact fun z => RingHom.congr_fun hcomp z
  let eL : L ≃+* Eloc := { f₁ with invFun := f₂, left_inv := hf₂₁, right_inv := hf₁₂ }
  let ψL : R₀ →ₐ[ℂ] L :=
    { f₂.comp ψ.toRingHom with
      commutes' := fun c => by
        change f₂ (ψ (algebraMap ℂ R₀ c)) = algebraMap ℂ L c
        rw [AlgHom.commutes]
        have : algebraMap ℂ Eloc c = algebraMap E Eloc (toE (algebraMap ℂ P c)) := by
          rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℂ E Eloc]
        rw [this]
        dsimp only [f₂]
        rw [IsLocalization.Away.lift_eq, heToL_toE, ← IsScalarTower.algebraMap_apply ℂ P L] }
  have hf₂_alg : ∀ x : E, f₂ (algebraMap E Eloc x) = eToL x := fun x =>
    IsLocalization.Away.lift_eq (xE p * yE q) hxy_unit_L x
  have hsmL : RingHom.IsStandardSmoothOfRelativeDimension (m ^ 2 - m) ψL.toRingHom :=
    chart_ringHom_isStandardSmoothOfRelativeDimension m a b hm e i₀ j₀ p q detPolyM ψL
      (fun k => by
        have := congrArg f₂ (hψx k)
        change f₂ (ψ (MvPolynomial.X (.inl k))) * algebraMap P L (xPoly p) = algebraMap P L (xPoly k.1)
        rw [← heToL_toE, ← heToL_toE, htoE_x, htoE_x]
        rw [map_mul, hf₂_alg, hf₂_alg] at this
        exact this)
      (fun k => by
        have := congrArg f₂ (hψy k)
        change f₂ (ψ (MvPolynomial.X (.inr k))) * algebraMap P L (yPoly q) = algebraMap P L (yPoly k.1)
        rw [← heToL_toE, ← heToL_toE, htoE_y, htoE_y]
        rw [map_mul, hf₂_alg, hf₂_alg] at this
        exact this)
  have hψ_eq : ψ.toRingHom = eL.toRingHom.comp ψL.toRingHom := by
    refine RingHom.ext fun r => ?_
    exact (hf₁₂ (ψ r)).symm
  rw [hψ_eq]
  exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1 ψL.toRingHom eL hsmL

/-- If a point of the affine chart pullback maps into the diagonal chart locus, then the `p`-th
coordinate `yE p` lies in its prime ideal (contradicting localization away from `yE p`). -/
private lemma yE_mem_of_diag_spec_eq
    {m a b : ℕ} (R E Eloc : Type) [CommRing R] [CommRing E] [CommRing Eloc]
    [Algebra R E] [Algebra ℂ E] [Algebra ℂ Eloc] [Algebra E Eloc]
    (G : Matrix (Fin m) (Fin m) R) (hG_det : IsUnit G.det)
    (fa : Fin (a + 1) ↪ Fin m) (fb : Fin (b + 1) ↪ Fin m)
    (hdisj : ∀ i j, fb j ≠ fa i)
    (i₀ : Fin (a + 1)) (uE : Fin (a + 1) → E) (huE : uE i₀ = 1)
    (vE : Fin (b + 1) → E)
    (xE yE : Fin m → E)
    (hxE_def : ∀ k, xE k = ∑ i, algebraMap R E (G (fa i) k) * uE i)
    (hyE_def : ∀ k, yE k = ∑ j, algebraMap R E (G (fb j) k) * vE j)
    (p : Fin m)
    (ψ : MvPolynomial ({k : Fin m // k ≠ p} ⊕ {k : Fin m // k ≠ p}) ℂ →ₐ[ℂ] Eloc)
    (hψx : ∀ k : {k : Fin m // k ≠ p}, ψ (MvPolynomial.X (.inl k)) * algebraMap E Eloc (xE p) =
      algebraMap E Eloc (xE k.1))
    (hψy : ∀ k : {k : Fin m // k ≠ p}, ψ (MvPolynomial.X (.inr k)) * algebraMap E Eloc (yE p) =
      algebraMap E Eloc (yE k.1))
    (w : ↥(Spec (CommRingCat.of E))) (w' : ↥(Spec (CommRingCat.of Eloc)))
    (tp : ↥(Spec (CommRingCat.of (MvPolynomial {k : Fin m // k ≠ p} ℂ))))
    (hw' : (Spec.map (CommRingCat.ofHom (algebraMap E Eloc))).base w' = w)
    (hspec_eq : (Spec.map (CommRingCat.ofHom ψ.toRingHom)).base w' =
      (Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval (R := ℂ) (Sum.elim MvPolynomial.X MvPolynomial.X)).toRingHom)).base tp) :
    yE p ∈ w.asIdeal := by
  let R₀ := MvPolynomial ({k : Fin m // k ≠ p} ⊕ {k : Fin m // k ≠ p}) ℂ
  let δ : R₀ →ₐ[ℂ] MvPolynomial {k : Fin m // k ≠ p} ℂ :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X MvPolynomial.X)
  have hcross : ∀ k : Fin m, xE k * yE p - yE k * xE p ∈ w.asIdeal := by
    intro k
    by_cases hkp : k = p
    · subst hkp; rw [mul_comm, sub_self]; exact w.asIdeal.zero_mem
    · have hmemδ : δ (MvPolynomial.X (.inl ⟨k, hkp⟩) - MvPolynomial.X (.inr ⟨k, hkp⟩)) ∈ tp.asIdeal := by
        dsimp only [δ]
        rw [map_sub]
        erw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        simp
      have hmemψ : ψ (MvPolynomial.X (.inl ⟨k, hkp⟩)) - ψ (MvPolynomial.X (.inr ⟨k, hkp⟩)) ∈ w'.asIdeal := by
        rw [← map_sub]
        have h := congrArg (fun (q : PrimeSpectrum R₀) =>
          (MvPolynomial.X (.inl ⟨k, hkp⟩) - MvPolynomial.X (.inr ⟨k, hkp⟩) : R₀) ∈ q.asIdeal) hspec_eq
        exact h.mpr hmemδ
      have hmul := w'.asIdeal.mul_mem_left (algebraMap E Eloc (xE p * yE p)) hmemψ
      rw [map_mul, mul_sub] at hmul
      have h1 : algebraMap E Eloc (xE p) * algebraMap E Eloc (yE p) * ψ (MvPolynomial.X (.inl ⟨k, hkp⟩)) =
          algebraMap E Eloc (xE k * yE p) := by
        rw [map_mul]; calc
          _ = (ψ (MvPolynomial.X (.inl ⟨k, hkp⟩)) * algebraMap E Eloc (xE p)) * algebraMap E Eloc (yE p) := by ring
          _ = algebraMap E Eloc (xE k) * algebraMap E Eloc (yE p) := by rw [hψx ⟨k, hkp⟩]
      have h2 : algebraMap E Eloc (xE p) * algebraMap E Eloc (yE p) * ψ (MvPolynomial.X (.inr ⟨k, hkp⟩)) =
          algebraMap E Eloc (yE k * xE p) := by
        rw [map_mul]; calc
          _ = (ψ (MvPolynomial.X (.inr ⟨k, hkp⟩)) * algebraMap E Eloc (yE p)) * algebraMap E Eloc (xE p) := by ring
          _ = algebraMap E Eloc (yE k) * algebraMap E Eloc (xE p) := by rw [hψy ⟨k, hkp⟩]
      rw [h1, h2, ← map_sub] at hmul
      rw [← hw']
      exact hmul
  have hsum : ∑ k : Fin m, algebraMap R E (G⁻¹ k (fa i₀)) * (xE k * yE p - yE k * xE p) ∈ w.asIdeal :=
    w.asIdeal.sum_mem fun k _ => w.asIdeal.mul_mem_left _ (hcross k)
  have hGG : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG_det
  have hx_sum : ∑ k : Fin m, algebraMap R E (G⁻¹ k (fa i₀)) * xE k = 1 := by
    simp only [hxE_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ i : Fin (a + 1), ∑ k : Fin m, algebraMap R E (G⁻¹ k (fa i₀)) * (algebraMap R E (G (fa i) k) * uE i)
          = ∑ i : Fin (a + 1), algebraMap R E ((G * G⁻¹) (fa i) (fa i₀)) * uE i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
      _ = uE i₀ := by
            rw [hGG, Finset.sum_eq_single i₀]
            · simp [Matrix.one_apply_eq]
            · intro i _ hi
              simp [Matrix.one_apply_ne (fun h => hi (fa.injective h))]
            · intro h; exact absurd (Finset.mem_univ i₀) h
      _ = 1 := huE
  have hy_sum : ∑ k : Fin m, algebraMap R E (G⁻¹ k (fa i₀)) * yE k = 0 := by
    simp only [hyE_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ j : Fin (b + 1), ∑ k : Fin m, algebraMap R E (G⁻¹ k (fa i₀)) * (algebraMap R E (G (fb j) k) * vE j)
          = ∑ j : Fin (b + 1), algebraMap R E ((G * G⁻¹) (fb j) (fa i₀)) * vE j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
      _ = 0 := by
            rw [hGG]
            exact Finset.sum_eq_zero fun j _ => by simp [Matrix.one_apply_ne (hdisj i₀ j)]
  have hsum_eq : ∑ k : Fin m, algebraMap R E (G⁻¹ k (fa i₀)) * (xE k * yE p - yE k * xE p) = yE p := by
    calc
      _ = (∑ k : Fin m, algebraMap R E (G⁻¹ k (fa i₀)) * xE k) * yE p -
          (∑ k : Fin m, algebraMap R E (G⁻¹ k (fa i₀)) * yE k) * xE p := by
            rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ => by ring
      _ = yE p := by rw [hx_sum, hy_sum]; ring
  rwa [hsum_eq] at hsum

end FrameActionHelpers

/-- For `m = a + b + 2`, the action morphism `Φ : GL_m × (P^a × P^b) → (P^(m-1) × P^(m-1)) \ Δ`
sending `((M, N), ([u], [v]))` to `([uM], [vN])` is smooth of relative dimension `m^2 - m`
over `Spec ℂ` and acts by the linear combinations `uM` and `vN` on unimodular homogeneous
coordinates over every complex frame `y : Spec ℂ → GL_m`. -/
@[blueprint "incidence_frame_action_smooth"]
theorem incidence_frame_action_smooth
    (m a b : ℕ) (hm : m = a + b + 2) :
    let e : Fin (a + 1) ⊕ Fin (b + 1) ≃ Fin m :=
      finSumFinEquiv.trans (finCongr (by omega))
    let detPolyM : MvPolynomial (Fin m × Fin m) ℂ :=
      (Matrix.of fun (i j : Fin m) =>
        (MvPolynomial.X (i, j) : MvPolynomial (Fin m × Fin m) ℂ)).det
    let R_GLm := Localization.Away detPolyM
    let GLm : Scheme.{0} := Spec (CommRingCat.of R_GLm)
    let toSpecGLm : GLm ⟶ Spec (CommRingCat.of ℂ) :=
      Spec.map (CommRingCat.ofHom (algebraMap ℂ R_GLm))
    let Pab : Scheme.{0} :=
      pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
    let toSpecPab : Pab ⟶ Spec (CommRingCat.of ℂ) :=
      pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
        (standardProjectiveO1 a).1.hom
    let Pm : Scheme.{0} := ProjectiveSpace (Fin m) (Spec (CommRingCat.of ℂ))
    let toBasePm : Pm ⟶ Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin m) (Spec (CommRingCat.of ℂ))
    let Prodm : Scheme.{0} := pullback toBasePm toBasePm
    let diagm : Pm ⟶ Prodm := pullback.diagonal toBasePm
    let Uopenm : Prodm.Opens := ⟨(Set.range diagm)ᶜ,
      isOpen_compl_iff.mpr diagm.isClosedEmbedding.isClosed_range⟩
    let Inc : Scheme.{0} := Uopenm.toScheme
    let openImmm : Inc ⟶ Prodm := Uopenm.ι
    let structureInc : Inc ⟶ Spec (CommRingCat.of ℂ) :=
      openImmm ≫ pullback.fst toBasePm toBasePm ≫ toBasePm
    ∃ Φ : pullback toSpecGLm toSpecPab ⟶ Inc,
      Φ ≫ structureInc = pullback.fst toSpecGLm toSpecPab ≫ toSpecGLm ∧
      SmoothOfRelativeDimension (m ^ 2 - m) Φ ∧
      ∀ (y : Spec (CommRingCat.of ℂ) ⟶ GLm) (hy : y ≫ toSpecGLm = 𝟙 _),
        let φy : R_GLm →+* ℂ :=
          ((Scheme.ΓSpecIso (CommRingCat.of R_GLm)).inv ≫ y.appTop ≫
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom
        let M : Matrix (Fin (a + 1)) (Fin m) ℂ :=
          Matrix.of fun i j =>
            φy (algebraMap (MvPolynomial (Fin m × Fin m) ℂ) R_GLm
              (MvPolynomial.X (e (Sum.inl i), j)))
        let N : Matrix (Fin (b + 1)) (Fin m) ℂ :=
          Matrix.of fun i j =>
            φy (algebraMap (MvPolynomial (Fin m × Fin m) ℂ) R_GLm
              (MvPolynomial.X (e (Sum.inr i), j)))
        let ιy : Pab ⟶ pullback toSpecGLm toSpecPab :=
          pullback.lift (toSpecPab ≫ y) (𝟙 Pab) (by simp [Category.assoc, hy])
        ∀ (A : Type) [CommRing A] [Algebra ℂ A]
          (u : Fin (a + 1) → A) (v : Fin (b + 1) → A)
          (hu : Ideal.span (Set.range u) = ⊤) (hv : Ideal.span (Set.range v) = ⊤)
          (w : (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv) ≫
              (standardProjectiveO1 a).1.hom =
            (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) ≫
              (standardProjectiveO1 b).1.hom),
          let p : Spec (CommRingCat.of A) ⟶ Pab :=
            pullback.lift
              (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
              (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w
          ∃ (hx : Ideal.span (Set.range (fun j : Fin m =>
              ∑ i, algebraMap ℂ A (M i j) * u i)) = ⊤)
            (hy' : Ideal.span (Set.range (fun j : Fin m =>
              ∑ i, algebraMap ℂ A (N i j) * v i)) = ⊤),
            (p ≫ ιy ≫ Φ) ≫ openImmm ≫ pullback.fst toBasePm toBasePm =
              projectiveCoordinatePoint (R := ℂ)
                (fun j : Fin m => ∑ i, algebraMap ℂ A (M i j) * u i) hx ∧
            (p ≫ ιy ≫ Φ) ≫ openImmm ≫ pullback.snd toBasePm toBasePm =
              projectiveCoordinatePoint (R := ℂ)
                (fun j : Fin m => ∑ i, algebraMap ℂ A (N i j) * v i) hy' := by
  have hm2 : m = (a + b + 1) + 1 := by omega
  subst hm2
  let m : ℕ := (a + b + 1) + 1
  have hm' : m = a + b + 2 := by omega
  intro e detPolyM R_GLm GLm toSpecGLm Pab toSpecPab Pm toBasePm Prodm diagm Uopenm Inc
    openImmm structureInc
  let S : Scheme.{0} := Spec (CommRingCat.of ℂ)
  let G : Matrix (Fin m) (Fin m) R_GLm :=
    Matrix.of fun i j => algebraMap (MvPolynomial (Fin m × Fin m) ℂ) R_GLm (MvPolynomial.X (i, j))
  have hG_det : IsUnit G.det := by
    have hdet : G.det = algebraMap (MvPolynomial (Fin m × Fin m) ℂ) R_GLm detPolyM := by
      simp only [detPolyM, G, RingHom.map_det]
      rfl
    rw [hdet]
    exact IsLocalization.Away.algebraMap_isUnit detPolyM
  let fa : Fin (a + 1) ↪ Fin m := Function.Embedding.inl.trans e.toEmbedding
  let fb : Fin (b + 1) ↪ Fin m := Function.Embedding.inr.trans e.toEmbedding
  let PaR : Scheme.{0} := Proj (homogeneousSubmodule (Fin (a + 1)) R_GLm)
  let PbR : Scheme.{0} := Proj (homogeneousSubmodule (Fin (b + 1)) R_GLm)
  let PmR : Scheme.{0} := Proj (homogeneousSubmodule (Fin m) R_GLm)
  let X : Scheme.{0} := pullback toSpecGLm toSpecPab
  -- Projections from `X` to `PaR` and `PbR`
  let q_a : X ⟶ PaR :=
    pullback.lift
      (pullback.fst toSpecGLm toSpecPab)
      (pullback.snd toSpecGLm toSpecPab ≫
        pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
        (standardProjectiveComparison a).hom ≫ (standardProjectiveComparison a).inv)
      (by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← standardProjectiveO1_hom_eq_projToSpec a]
        exact pullback.condition) ≫
    (Proj.projBaseChangeIso (Fin (a + 1)) ℂ R_GLm).inv
  let q_b : X ⟶ PbR :=
    pullback.lift
      (pullback.fst toSpecGLm toSpecPab)
      (pullback.snd toSpecGLm toSpecPab ≫
        pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
        (standardProjectiveComparison b).hom ≫ (standardProjectiveComparison b).inv)
      (by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← standardProjectiveO1_hom_eq_projToSpec b]
        rw [← pullback.condition]
        exact pullback.condition) ≫
    (Proj.projBaseChangeIso (Fin (b + 1)) ℂ R_GLm).inv
  -- Two components `Φ₁, Φ₂ : X ⟶ Pm`
  let Φ₁ : X ⟶ Pm :=
    q_a ≫ linActionProj G hG_det fa ≫ Proj.projMap (Fin m) ℂ R_GLm ≫
      (standardProjectiveComparison (a + b + 1)).hom
  let Φ₂ : X ⟶ Pm :=
    q_b ≫ linActionProj G hG_det fb ≫ Proj.projMap (Fin m) ℂ R_GLm ≫
      (standardProjectiveComparison (a + b + 1)).hom
  have hqa_base : q_a ≫ Proj.projToSpec (Fin (a + 1)) R_GLm = pullback.fst toSpecGLm toSpecPab := by
    dsimp only [q_a]
    rw [Category.assoc, ← Proj.projBaseChangeIso_hom_fst (Fin (a + 1)) ℂ R_GLm, Iso.inv_hom_id_assoc,
      pullback.lift_fst]
  have hqb_base : q_b ≫ Proj.projToSpec (Fin (b + 1)) R_GLm = pullback.fst toSpecGLm toSpecPab := by
    dsimp only [q_b]
    rw [Category.assoc, ← Proj.projBaseChangeIso_hom_fst (Fin (b + 1)) ℂ R_GLm, Iso.inv_hom_id_assoc,
      pullback.lift_fst]
  have hqa_snd : q_a ≫ Proj.projMap (Fin (a + 1)) ℂ R_GLm =
      pullback.snd toSpecGLm toSpecPab ≫
        pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
        (standardProjectiveComparison a).hom ≫ (standardProjectiveComparison a).inv := by
    dsimp only [q_a]
    rw [Category.assoc, show (Proj.projBaseChangeIso (Fin (a + 1)) ℂ R_GLm).inv ≫
        Proj.projMap (Fin (a + 1)) ℂ R_GLm = pullback.snd _ _ from by
      rw [Iso.inv_comp_eq]; exact (Proj.projBaseChangeIso_hom_snd (Fin (a + 1)) ℂ R_GLm).symm,
      pullback.lift_snd]
  have hqb_snd : q_b ≫ Proj.projMap (Fin (b + 1)) ℂ R_GLm =
      pullback.snd toSpecGLm toSpecPab ≫
        pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
        (standardProjectiveComparison b).hom ≫ (standardProjectiveComparison b).inv := by
    dsimp only [q_b]
    rw [Category.assoc, show (Proj.projBaseChangeIso (Fin (b + 1)) ℂ R_GLm).inv ≫
        Proj.projMap (Fin (b + 1)) ℂ R_GLm = pullback.snd _ _ from by
      rw [Iso.inv_comp_eq]; exact (Proj.projBaseChangeIso_hom_snd (Fin (b + 1)) ℂ R_GLm).symm,
      pullback.lift_snd]
  have hΦ₁_base : Φ₁ ≫ toBasePm = pullback.fst toSpecGLm toSpecPab ≫ toSpecGLm := by
    dsimp only [Φ₁]
    simp only [Category.assoc]
    rw [show (standardProjectiveComparison (a + b + 1)).hom ≫ toBasePm =
        Proj.projToSpec (Fin m) ℂ from by
      dsimp only [toBasePm, m]
      exact standardProjectiveComparison_hom_toBase (a + b + 1),
      show Proj.projMap (Fin m) ℂ R_GLm ≫ Proj.projToSpec (Fin m) ℂ =
        Proj.projToSpec (Fin m) R_GLm ≫ toSpecGLm from Proj.projMap_projToSpec (Fin m) ℂ R_GLm,
      linActionProj_projToSpec_assoc, reassoc_of% hqa_base]
  have hΦ₂_base : Φ₂ ≫ toBasePm = pullback.fst toSpecGLm toSpecPab ≫ toSpecGLm := by
    dsimp only [Φ₂]
    simp only [Category.assoc]
    rw [show (standardProjectiveComparison (a + b + 1)).hom ≫ toBasePm =
        Proj.projToSpec (Fin m) ℂ from by
      dsimp only [toBasePm, m]
      exact standardProjectiveComparison_hom_toBase (a + b + 1),
      show Proj.projMap (Fin m) ℂ R_GLm ≫ Proj.projToSpec (Fin m) ℂ =
        Proj.projToSpec (Fin m) R_GLm ≫ toSpecGLm from Proj.projMap_projToSpec (Fin m) ℂ R_GLm,
      linActionProj_projToSpec_assoc, reassoc_of% hqb_base]
  let Φ_prod : X ⟶ Prodm := pullback.lift Φ₁ Φ₂ (hΦ₁_base.trans hΦ₂_base.symm)
  -- Shared standard affine charts covering `X` and `Prodm`
  let prodChart {Y₁ Y₂ : Scheme.{0}} (g₁ : Y₁ ⟶ S) (g₂ : Y₂ ⟶ S) {α β : Type}
      (c₁ : Spec (CommRingCat.of (MvPolynomial α ℂ)) ⟶ Y₁)
      (c₂ : Spec (CommRingCat.of (MvPolynomial β ℂ)) ⟶ Y₂)
      (h₁ : c₁ ≫ g₁ = Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial α ℂ))))
      (h₂ : c₂ ≫ g₂ = Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial β ℂ)))) :
      Spec (CommRingCat.of (MvPolynomial (α ⊕ β) ℂ)) ⟶ pullback g₁ g₂ :=
    (isPullback_spec_mvPolySum ℂ α β).isoPullback.hom ≫
      pullback.map _ _ g₁ g₂ c₁ c₂ (𝟙 S) (by rw [Category.comp_id, h₁]) (by rw [Category.comp_id, h₂])
  have hprodChart_fst : ∀ {Y₁ Y₂ : Scheme.{0}} (g₁ : Y₁ ⟶ S) (g₂ : Y₂ ⟶ S) {α β : Type}
      (c₁ : Spec (CommRingCat.of (MvPolynomial α ℂ)) ⟶ Y₁)
      (c₂ : Spec (CommRingCat.of (MvPolynomial β ℂ)) ⟶ Y₂) (h₁) (h₂),
      prodChart g₁ g₂ c₁ c₂ h₁ h₂ ≫ pullback.fst g₁ g₂ =
        Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Sum.inl : α → α ⊕ β)).toRingHom) ≫ c₁ := by
    intros; dsimp only [prodChart]
    rw [Category.assoc, pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc]
  have hprodChart_snd : ∀ {Y₁ Y₂ : Scheme.{0}} (g₁ : Y₁ ⟶ S) (g₂ : Y₂ ⟶ S) {α β : Type}
      (c₁ : Spec (CommRingCat.of (MvPolynomial α ℂ)) ⟶ Y₁)
      (c₂ : Spec (CommRingCat.of (MvPolynomial β ℂ)) ⟶ Y₂) (h₁) (h₂),
      prodChart g₁ g₂ c₁ c₂ h₁ h₂ ≫ pullback.snd g₁ g₂ =
        Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Sum.inr : β → α ⊕ β)).toRingHom) ≫ c₂ := by
    intros; dsimp only [prodChart]
    rw [Category.assoc, pullback.lift_snd, IsPullback.isoPullback_hom_snd_assoc]
  have hcover_X : ∀ (i₀ : Fin (a + 1)) (j₀ : Fin (b + 1)),
      let T := {i : Fin (a + 1) // i ≠ i₀} ⊕ {j : Fin (b + 1) // j ≠ j₀}
      let E := MvPolynomial T R_GLm
      let uE : Fin (a + 1) → E := fun i => if h : i = i₀ then 1 else MvPolynomial.X (.inl ⟨i, h⟩)
      let vE : Fin (b + 1) → E := fun j => if h : j = j₀ then 1 else MvPolynomial.X (.inr ⟨j, h⟩)
      let xE : Fin m → E := fun k => ∑ i, C (G (fa i) k) * uE i
      let yE : Fin m → E := fun k => ∑ j, C (G (fb j) k) * vE j
      ∃ (chartX : Spec (CommRingCat.of E) ⟶ X) (hxE : Ideal.span (Set.range xE) = ⊤)
        (hyE : Ideal.span (Set.range yE) = ⊤),
        IsOpenImmersion chartX ∧
        chartX ≫ Φ₁ = projectiveCoordinatePoint (R := ℂ) xE hxE ∧
        chartX ≫ Φ₂ = projectiveCoordinatePoint (R := ℂ) yE hyE ∧
        (∀ z : X,
          (pullback.snd toSpecGLm toSpecPab ≫
            pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
            (standardProjectiveComparison a).hom).base z ∈ Set.range (stdChart a i₀).base →
          (pullback.snd toSpecGLm toSpecPab ≫
            pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
            (standardProjectiveComparison b).hom).base z ∈ Set.range (stdChart b j₀).base →
          z ∈ Set.range chartX.base) := by
    intro i₀ j₀ T E uE vE xE yE
    let cA := stdChart a i₀ ≫ (standardProjectiveComparison a).inv
    let cB := stdChart b j₀ ≫ (standardProjectiveComparison b).inv
    have hcA_open : IsOpenImmersion cA := by
      have := (stdChart_props a i₀).1; infer_instance
    have hcB_open : IsOpenImmersion cB := by
      have := (stdChart_props b j₀).1; infer_instance
    have hcA_base : cA ≫ (standardProjectiveO1 a).1.hom =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial {i : Fin (a + 1) // i ≠ i₀} ℂ))) := by
      dsimp only [cA]
      rw [Category.assoc, standardProjectiveComparison_inv_toBase a,
        (stdChart_props a i₀).2.1]
    have hcB_base : cB ≫ (standardProjectiveO1 b).1.hom =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial {j : Fin (b + 1) // j ≠ j₀} ℂ))) := by
      dsimp only [cB]
      rw [Category.assoc, standardProjectiveComparison_inv_toBase b,
        (stdChart_props b j₀).2.1]
    let cPab := prodChart (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
      cA cB hcA_base hcB_base
    have hPab_mr := isOpenImmersion_pullback_map_and_range _ _
      (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom cA cB
      (by rw [Category.comp_id, hcA_base]) (by rw [Category.comp_id, hcB_base])
    have hcPab_open : IsOpenImmersion cPab := by
      have := hPab_mr.1; dsimp only [cPab, prodChart]; infer_instance
    have hcPab_base : cPab ≫ toSpecPab =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial T ℂ))) := by
      dsimp only [cPab, toSpecPab]
      rw [← Category.assoc, hprodChart_fst _ _ _ _ hcA_base hcB_base, Category.assoc, hcA_base,
        ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; ext c; simp
    let chartX : Spec (CommRingCat.of E) ⟶ X :=
      (isPullback_spec_mvPolyBaseChange ℂ R_GLm T).isoPullback.hom ≫
        pullback.map _ _ toSpecGLm toSpecPab (𝟙 GLm) cPab (𝟙 S)
          (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hcPab_base])
    have hX_mr := isOpenImmersion_pullback_map_and_range _ _ toSpecGLm toSpecPab
      (𝟙 GLm) cPab (by rw [Category.comp_id, Category.id_comp])
      (by rw [Category.comp_id, hcPab_base])
    have hchartX_open : IsOpenImmersion chartX := by
      have := hX_mr.1; dsimp only [chartX]; infer_instance
    have hchartX_fst : chartX ≫ pullback.fst toSpecGLm toSpecPab =
        Spec.map (CommRingCat.ofHom (algebraMap R_GLm E)) := by
      dsimp only [chartX]
      rw [Category.assoc, pullback.lift_fst, Category.comp_id, IsPullback.isoPullback_hom_fst]
    have hchartX_snd : chartX ≫ pullback.snd toSpecGLm toSpecPab =
        Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap ℂ R_GLm) : MvPolynomial T ℂ →+* E)) ≫ cPab := by
      dsimp only [chartX]
      rw [Category.assoc, pullback.lift_snd, IsPullback.isoPullback_hom_snd_assoc]
    have huE : Ideal.span (Set.range uE) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i₀, by simp [uE]⟩) isUnit_one
    have hvE : Ideal.span (Set.range vE) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j₀, by simp [vE]⟩) isUnit_one
    have hxE := span_linAction_eq_top G hG_det (algebraMap R_GLm E) fa uE huE
    have hyE := span_linAction_eq_top G hG_det (algebraMap R_GLm E) fb vE hvE
    refine ⟨chartX, hxE, hyE, hchartX_open, ?_, ?_, ?_⟩
    · dsimp only [Φ₁]
      rw [← Category.assoc]
      refine linAction_coord_point G hG_det (IsScalarTower.toAlgHom ℂ R_GLm E) fa uE huE (chartX ≫ q_a) ?_ ?_
      · rw [Category.assoc, hqa_base, hchartX_fst]; rfl
      · rw [Category.assoc, reassoc_of% hqa_snd, reassoc_of% hchartX_snd,
          reassoc_of% (hprodChart_fst _ _ _ _ hcA_base hcB_base)]
        simp only [cA, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
          ← Spec.map_comp_assoc]
        have hga : projectiveCoordinatePoint (R := ℂ) uE huE =
            Spec.map (CommRingCat.ofHom ((MvPolynomial.aeval fun i : {i : Fin (a + 1) // i ≠ i₀} =>
              (MvPolynomial.X (.inl i) : E) : MvPolynomial {i : Fin (a + 1) // i ≠ i₀} ℂ →ₐ[ℂ] E).toRingHom)) ≫
              stdChart a i₀ :=
          (projectiveCoordinatePoint_stdChart uE huE i₀).1 (by simp [uE]) _
            (fun i => by simp [uE, i.2])
        rw [hga]
        refine congrArg (· ≫ stdChart a i₀) (congrArg Spec.map (CommRingCat.hom_ext ?_))
        apply MvPolynomial.ringHom_ext
        · intro c
          (try simp [MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_apply ℂ R_GLm E]) <;>
            first | rfl | (rw [MvPolynomial.algebraMap_eq])
        · intro i; simp
    · dsimp only [Φ₂]
      rw [← Category.assoc]
      refine linAction_coord_point G hG_det (IsScalarTower.toAlgHom ℂ R_GLm E) fb vE hvE (chartX ≫ q_b) ?_ ?_
      · rw [Category.assoc, hqb_base, hchartX_fst]; rfl
      · rw [Category.assoc, reassoc_of% hqb_snd, reassoc_of% hchartX_snd,
          reassoc_of% (hprodChart_snd _ _ _ _ hcA_base hcB_base)]
        simp only [cB, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
          ← Spec.map_comp_assoc]
        have hgb : projectiveCoordinatePoint (R := ℂ) vE hvE =
            Spec.map (CommRingCat.ofHom ((MvPolynomial.aeval fun j : {j : Fin (b + 1) // j ≠ j₀} =>
              (MvPolynomial.X (.inr j) : E) : MvPolynomial {j : Fin (b + 1) // j ≠ j₀} ℂ →ₐ[ℂ] E).toRingHom)) ≫
              stdChart b j₀ :=
          (projectiveCoordinatePoint_stdChart vE hvE j₀).1 (by simp [vE]) _
            (fun j => by simp [vE, j.2])
        rw [hgb]
        refine congrArg (· ≫ stdChart b j₀) (congrArg Spec.map (CommRingCat.hom_ext ?_))
        apply MvPolynomial.ringHom_ext
        · intro c
          (try simp [MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_apply ℂ R_GLm E]) <;>
            first | rfl | (rw [MvPolynomial.algebraMap_eq])
        · intro j; simp
    · intro z hza hzb
      obtain ⟨ta, hta⟩ := hza
      obtain ⟨tb, htb⟩ := hzb
      have hmem_Pab : (pullback.snd toSpecGLm toSpecPab).base z ∈ Set.range cPab.base := by
        have h1 : (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom).base
            ((pullback.snd toSpecGLm toSpecPab).base z) ∈ Set.range cA.base := by
          refine ⟨ta, ?_⟩
          have := congrArg (standardProjectiveComparison a).inv.base hta
          dsimp only [cA]
          rw [Scheme.Hom.comp_apply, this, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
            Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, Scheme.Hom.comp_apply]
        have h2 : (pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom).base
            ((pullback.snd toSpecGLm toSpecPab).base z) ∈ Set.range cB.base := by
          refine ⟨tb, ?_⟩
          have := congrArg (standardProjectiveComparison b).inv.base htb
          dsimp only [cB]
          rw [Scheme.Hom.comp_apply, this, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
            Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, Scheme.Hom.comp_apply]
        obtain ⟨u, hu⟩ := hPab_mr.2 _ h1 h2
        refine ⟨(isPullback_spec_mvPolySum ℂ _ _).isoPullback.inv.base u, ?_⟩
        dsimp only [cPab, prodChart]
        rw [← Scheme.Hom.comp_apply, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        exact hu
      obtain ⟨v, hv⟩ := hX_mr.2 z ⟨_, rfl⟩ hmem_Pab
      refine ⟨(isPullback_spec_mvPolyBaseChange ℂ R_GLm T).isoPullback.inv.base v, ?_⟩
      dsimp only [chartX]
      rw [← Scheme.Hom.comp_apply, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      exact hv
  have hchart_square : ∀ (i₀ : Fin (a + 1)) (j₀ : Fin (b + 1)) (p q : Fin m),
      let T := {i : Fin (a + 1) // i ≠ i₀} ⊕ {j : Fin (b + 1) // j ≠ j₀}
      let E := MvPolynomial T R_GLm
      let uE : Fin (a + 1) → E := fun i => if h : i = i₀ then 1 else MvPolynomial.X (.inl ⟨i, h⟩)
      let vE : Fin (b + 1) → E := fun j => if h : j = j₀ then 1 else MvPolynomial.X (.inr ⟨j, h⟩)
      let xE : Fin m → E := fun k => ∑ i, C (G (fa i) k) * uE i
      let yE : Fin m → E := fun k => ∑ j, C (G (fb j) k) * vE j
      let R₀ := MvPolynomial ({k : Fin m // k ≠ p} ⊕ {k : Fin m // k ≠ q}) ℂ
      let iU : Spec (CommRingCat.of R₀) ⟶ Prodm :=
        prodChart toBasePm toBasePm (stdChart (a + b + 1) p) (stdChart (a + b + 1) q)
          (stdChart_props (a + b + 1) p).2.1 (stdChart_props (a + b + 1) q).2.1
      ∀ (chartX : Spec (CommRingCat.of E) ⟶ X) (hxE : Ideal.span (Set.range xE) = ⊤)
        (hyE : Ideal.span (Set.range yE) = ⊤),
        IsOpenImmersion chartX →
        chartX ≫ Φ₁ = projectiveCoordinatePoint (R := ℂ) xE hxE →
        chartX ≫ Φ₂ = projectiveCoordinatePoint (R := ℂ) yE hyE →
        let Eloc := Localization.Away (xE p * yE q)
        let iV : Spec (CommRingCat.of Eloc) ⟶ X :=
          Spec.map (CommRingCat.ofHom (algebraMap E Eloc)) ≫ chartX
        ∃ (ψ : R₀ →ₐ[ℂ] Eloc),
          IsOpenImmersion iU ∧
          IsOpenImmersion iV ∧
          iV ≫ Φ_prod = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ iU ∧
          (∀ k : {k : Fin m // k ≠ p}, ψ (MvPolynomial.X (.inl k)) * algebraMap E Eloc (xE p) =
            algebraMap E Eloc (xE k.1)) ∧
          (∀ k : {k : Fin m // k ≠ q}, ψ (MvPolynomial.X (.inr k)) * algebraMap E Eloc (yE q) =
            algebraMap E Eloc (yE k.1)) ∧
          RingHom.IsStandardSmoothOfRelativeDimension (m ^ 2 - m) ψ.toRingHom := by
    intro i₀ j₀ p q T E uE vE xE yE R₀ iU chartX hxE hyE hchartX_open hΦ₁_c hΦ₂_c Eloc iV
    have hxy_unit : IsUnit (algebraMap E Eloc (xE p * yE q)) :=
      IsLocalization.Away.algebraMap_isUnit (xE p * yE q)
    rw [map_mul, IsUnit.mul_iff] at hxy_unit
    let ψ : R₀ →ₐ[ℂ] Eloc :=
      MvPolynomial.aeval (Sum.elim
        (fun k : {k : Fin m // k ≠ p} => algebraMap E Eloc (xE k.1) * ↑hxy_unit.1.unit⁻¹)
        (fun k : {k : Fin m // k ≠ q} => algebraMap E Eloc (yE k.1) * ↑hxy_unit.2.unit⁻¹))
    have hψ_X : ∀ z, ψ (MvPolynomial.X z) =
        Sum.elim
          (fun k : {k : Fin m // k ≠ p} => algebraMap E Eloc (xE k.1) * ↑hxy_unit.1.unit⁻¹)
          (fun k : {k : Fin m // k ≠ q} => algebraMap E Eloc (yE k.1) * ↑hxy_unit.2.unit⁻¹) z :=
      fun z => MvPolynomial.aeval_X _ z
    have hψx : ∀ k : {k : Fin m // k ≠ p}, ψ (MvPolynomial.X (.inl k)) * algebraMap E Eloc (xE p) =
        algebraMap E Eloc (xE k.1) := fun k => by
      rw [hψ_X, Sum.elim_inl, mul_assoc, hxy_unit.1.val_inv_mul, mul_one]
    have hψy : ∀ k : {k : Fin m // k ≠ q}, ψ (MvPolynomial.X (.inr k)) * algebraMap E Eloc (yE q) =
        algebraMap E Eloc (yE k.1) := fun k => by
      rw [hψ_X, Sum.elim_inr, mul_assoc, hxy_unit.2.val_inv_mul, mul_one]
    have hiU_open : IsOpenImmersion iU := by
      have := (stdChart_props (a + b + 1) p).1
      have := (stdChart_props (a + b + 1) q).1
      have := (isOpenImmersion_pullback_map_and_range _ _ toBasePm toBasePm
        (stdChart (a + b + 1) p) (stdChart (a + b + 1) q)
        (by simpa using (stdChart_props (a + b + 1) p).2.1.symm)
        (by simpa using (stdChart_props (a + b + 1) q).2.1.symm)).1
      dsimp only [iU, prodChart]; infer_instance
    have hiV_open : IsOpenImmersion iV := by
      have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap E Eloc))) :=
        Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of E) (xE p * yE q)
      dsimp only [iV]; infer_instance
    have hsq : iV ≫ Φ_prod = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ iU := by
      apply pullback.hom_ext
      · dsimp only [iV, Φ_prod, iU]
        rw [Category.assoc, pullback.lift_fst, Category.assoc, hΦ₁_c]
        conv_rhs => rw [Category.assoc,
          hprodChart_fst _ _ _ _ (stdChart_props (a + b + 1) p).2.1 (stdChart_props (a + b + 1) q).2.1]
        have hxEloc : Ideal.span (Set.range fun k => IsScalarTower.toAlgHom ℂ E Eloc (xE k)) = ⊤ := by
          rw [eq_top_iff, ← Ideal.map_top (algebraMap E Eloc), ← hxE, Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact Ideal.subset_span ⟨k, rfl⟩
        erw [projectiveCoordinatePoint_map (IsScalarTower.toAlgHom ℂ E Eloc) xE hxE hxEloc]
        rw [← Spec.map_comp_assoc]
        exact (projectiveCoordinatePoint_stdChart _ hxEloc p).1 hxy_unit.1
          (ψ.comp (MvPolynomial.rename Sum.inl)) (fun k => by
            dsimp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
            erw [MvPolynomial.rename_X]; exact hψx k)
      · dsimp only [iV, Φ_prod, iU]
        rw [Category.assoc, pullback.lift_snd, Category.assoc, hΦ₂_c]
        conv_rhs => rw [Category.assoc,
          hprodChart_snd _ _ _ _ (stdChart_props (a + b + 1) p).2.1 (stdChart_props (a + b + 1) q).2.1]
        have hyEloc : Ideal.span (Set.range fun k => IsScalarTower.toAlgHom ℂ E Eloc (yE k)) = ⊤ := by
          rw [eq_top_iff, ← Ideal.map_top (algebraMap E Eloc), ← hyE, Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact Ideal.subset_span ⟨k, rfl⟩
        erw [projectiveCoordinatePoint_map (IsScalarTower.toAlgHom ℂ E Eloc) yE hyE hyEloc]
        rw [← Spec.map_comp_assoc]
        exact (projectiveCoordinatePoint_stdChart _ hyEloc q).1 hxy_unit.2
          (ψ.comp (MvPolynomial.rename Sum.inr)) (fun k => by
            dsimp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
            erw [MvPolynomial.rename_X]; exact hψy k)
    refine ⟨ψ, hiU_open, hiV_open, hsq, hψx, hψy,
      eloc_chart_isStandardSmooth m a b hm' e detPolyM i₀ j₀ p q ψ hψx hψy⟩
  have hrange : Set.range Φ_prod.base ⊆ (Uopenm : Set Prodm) := by
    rintro _ ⟨z, rfl⟩ ⟨t, ht⟩
    obtain ⟨i₀, hi₀⟩ := (stdChart_props a 0).2.2
      ((pullback.snd toSpecGLm toSpecPab ≫
        pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
        (standardProjectiveComparison a).hom).base z)
    obtain ⟨j₀, hj₀⟩ := (stdChart_props b 0).2.2
      ((pullback.snd toSpecGLm toSpecPab ≫
        pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
        (standardProjectiveComparison b).hom).base z)
    let T := {i : Fin (a + 1) // i ≠ i₀} ⊕ {j : Fin (b + 1) // j ≠ j₀}
    let E := MvPolynomial T R_GLm
    let uE : Fin (a + 1) → E := fun i => if h : i = i₀ then 1 else MvPolynomial.X (.inl ⟨i, h⟩)
    let vE : Fin (b + 1) → E := fun j => if h : j = j₀ then 1 else MvPolynomial.X (.inr ⟨j, h⟩)
    let xE : Fin m → E := fun k => ∑ i, C (G (fa i) k) * uE i
    let yE : Fin m → E := fun k => ∑ j, C (G (fb j) k) * vE j
    obtain ⟨chartX, hxE, hyE, hchartX_open, hΦ₁_c, hΦ₂_c, hcov⟩ := hcover_X i₀ j₀
    obtain ⟨w, rfl⟩ := hcov z hi₀ hj₀
    have ⟨p, hp⟩ : ∃ p : Fin m, xE p ∉ w.asIdeal := by
      by_contra hall
      push Not at hall
      have : (⊤ : Ideal E) ≤ w.asIdeal := hxE ▸ Ideal.span_le.mpr (by rintro _ ⟨p, rfl⟩; exact hall p)
      exact w.isPrime.ne_top (top_le_iff.mp this)
    have ht₁ : (projectiveCoordinatePoint (R := ℂ) xE hxE).base w = t := by
      have h := congrArg (pullback.fst toBasePm toBasePm).base ht
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
        show Φ_prod ≫ pullback.fst toBasePm toBasePm = Φ₁ from pullback.lift_fst _ _ _,
        show diagm ≫ pullback.fst toBasePm toBasePm = 𝟙 Pm from pullback.diagonal_fst _,
        ← Scheme.Hom.comp_apply, hΦ₁_c] at h
      exact h.symm
    have ht₂ : (projectiveCoordinatePoint (R := ℂ) yE hyE).base w = t := by
      have h := congrArg (pullback.snd toBasePm toBasePm).base ht
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
        show Φ_prod ≫ pullback.snd toBasePm toBasePm = Φ₂ from pullback.lift_snd _ _ _,
        show diagm ≫ pullback.snd toBasePm toBasePm = 𝟙 Pm from pullback.diagonal_snd _,
        ← Scheme.Hom.comp_apply, hΦ₂_c] at h
      exact h.symm
    have hxt_in : t ∈ Set.range (stdChart (a + b + 1) p).base := by
      let Ep := Localization.Away (xE p)
      have hw_p : w ∈ (Spec.map (CommRingCat.ofHom (algebraMap E Ep))).opensRange := by
        rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of E) (xE p)]
        exact hp
      obtain ⟨wp, hwp⟩ := hw_p
      have hxp_u : IsUnit (algebraMap E Ep (xE p)) := IsLocalization.Away.algebraMap_isUnit (xE p)
      let gp : MvPolynomial {k : Fin m // k ≠ p} ℂ →ₐ[ℂ] Ep :=
        MvPolynomial.aeval fun k => algebraMap E Ep (xE k.1) * ↑hxp_u.unit⁻¹
      have hxp_span : Ideal.span (Set.range fun k => IsScalarTower.toAlgHom ℂ E Ep (xE k)) = ⊤ := by
        rw [eq_top_iff, ← Ideal.map_top (algebraMap E Ep), ← hxE, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact Ideal.subset_span ⟨k, rfl⟩
      have hfac := projectiveCoordinatePoint_map (IsScalarTower.toAlgHom ℂ E Ep) xE hxE hxp_span
      have hstd := (projectiveCoordinatePoint_stdChart _ hxp_span p).1 hxp_u gp
        (fun k => by
          simp only [gp, MvPolynomial.aeval_X, mul_assoc, IsScalarTower.coe_toAlgHom']
          rw [hxp_u.val_inv_mul, mul_one])
      refine ⟨(Spec.map (CommRingCat.ofHom gp.toRingHom)).base wp, ?_⟩
      rw [← ht₁, ← hwp]
      have := congrArg (fun f => f.base wp) (hfac.trans hstd)
      simpa using this.symm
    have hq : yE p ∉ w.asIdeal :=
      (projectiveCoordinatePoint_stdChart yE hyE p).2 w (ht₂.symm ▸ hxt_in)
    obtain ⟨tp, htp⟩ := hxt_in
    obtain ⟨ψ, hiU_open, hiV_open, hsq, hψx, hψy, _⟩ :=
      hchart_square i₀ j₀ p p chartX hxE hyE hchartX_open hΦ₁_c hΦ₂_c
    let Eloc := Localization.Away (xE p * yE p)
    have hw_loc : w ∈ (Spec.map (CommRingCat.ofHom (algebraMap E Eloc))).opensRange := by
      rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of E) (xE p * yE p)]
      exact fun h => (w.isPrime.mem_or_mem h).elim hp hq
    obtain ⟨w', hw'⟩ := hw_loc
    let R₀ := MvPolynomial ({k : Fin m // k ≠ p} ⊕ {k : Fin m // k ≠ p}) ℂ
    let δ : R₀ →ₐ[ℂ] MvPolynomial {k : Fin m // k ≠ p} ℂ :=
      MvPolynomial.aeval (Sum.elim MvPolynomial.X MvPolynomial.X)
    let iU : Spec (CommRingCat.of R₀) ⟶ Prodm :=
      prodChart toBasePm toBasePm (stdChart (a + b + 1) p) (stdChart (a + b + 1) p)
        (stdChart_props (a + b + 1) p).2.1 (stdChart_props (a + b + 1) p).2.1
    have hδ_diag : stdChart (a + b + 1) p ≫ diagm = Spec.map (CommRingCat.ofHom δ.toRingHom) ≫ iU := by
      apply pullback.hom_ext
      · dsimp only [diagm, iU]
        rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc,
          hprodChart_fst _ _ _ _ (stdChart_props (a + b + 1) p).2.1 (stdChart_props (a + b + 1) p).2.1,
          ← Spec.map_comp_assoc]
        have : δ.toRingHom.comp (MvPolynomial.rename Sum.inl).toRingHom = RingHom.id _ := by
          apply MvPolynomial.ringHom_ext
          · intro c
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              RingHom.id_apply, MvPolynomial.rename_C]
            exact δ.commutes c
          · intro k
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              RingHom.id_apply, MvPolynomial.rename_X]
            erw [MvPolynomial.aeval_X]; rfl
        rw [← CommRingCat.ofHom_comp, this, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
      · dsimp only [diagm, iU]
        rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, Category.assoc,
          hprodChart_snd _ _ _ _ (stdChart_props (a + b + 1) p).2.1 (stdChart_props (a + b + 1) p).2.1,
          ← Spec.map_comp_assoc]
        have : δ.toRingHom.comp (MvPolynomial.rename Sum.inr).toRingHom = RingHom.id _ := by
          apply MvPolynomial.ringHom_ext
          · intro c
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              RingHom.id_apply, MvPolynomial.rename_C]
            exact δ.commutes c
          · intro k
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              RingHom.id_apply, MvPolynomial.rename_X]
            erw [MvPolynomial.aeval_X]; rfl
        rw [← CommRingCat.ofHom_comp, this, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
    have hiU_eq : iU.base ((Spec.map (CommRingCat.ofHom ψ.toRingHom)).base w') =
        iU.base ((Spec.map (CommRingCat.ofHom δ.toRingHom)).base tp) := by
      have h1 := congrArg (fun f => f.base w') hsq
      have h2 := congrArg (fun f => f.base tp) hδ_diag
      rw [← Scheme.Hom.comp_apply, ← h1, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      change Φ_prod.base (chartX.base ((Spec.map (CommRingCat.ofHom (algebraMap E Eloc))).base w')) = _
      rw [hw', ← ht, ← htp, ← Scheme.Hom.comp_apply, h2, Scheme.Hom.comp_apply]
    have hspec_eq : (Spec.map (CommRingCat.ofHom ψ.toRingHom)).base w' =
        (Spec.map (CommRingCat.ofHom δ.toRingHom)).base tp := hiU_open.base_open.isInducing.injective hiU_eq
    exact hq (yE_mem_of_diag_spec_eq R_GLm E Eloc G hG_det fa fb
      (fun i j h => Sum.inr_ne_inl (e.injective h)) i₀ uE (by simp [uE]) vE xE yE
      (fun _ => rfl) (fun _ => rfl) p ψ hψx hψy w w' tp hw' hspec_eq)
  let Φ : X ⟶ Inc := IsOpenImmersion.lift openImmm Φ_prod
    (by change Set.range Φ_prod.base ⊆ Set.range Uopenm.ι; rw [Scheme.Opens.range_ι]; exact hrange)
  have hΦ_open : Φ ≫ openImmm = Φ_prod := IsOpenImmersion.lift_fac openImmm Φ_prod _
  refine ⟨Φ, ?_, ?_, ?_⟩
  · -- Structure map over `Spec ℂ`
    dsimp only [structureInc]
    rw [← Category.assoc, hΦ_open]
    simp only [Φ_prod, pullback.lift_fst_assoc, hΦ₁_base]
  · -- Smooth of relative dimension `m^2 - m`
    have hsmooth_prod : SmoothOfRelativeDimension (m ^ 2 - m) (Φ ≫ openImmm) := by
      rw [hΦ_open]
      refine smoothOfRelativeDimension_of_openImmersion_cover Φ_prod fun z => ?_
      obtain ⟨i₀, hi₀⟩ := (stdChart_props a 0).2.2
        ((pullback.snd toSpecGLm toSpecPab ≫
          pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
          (standardProjectiveComparison a).hom).base z)
      obtain ⟨j₀, hj₀⟩ := (stdChart_props b 0).2.2
        ((pullback.snd toSpecGLm toSpecPab ≫
          pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
          (standardProjectiveComparison b).hom).base z)
      let T := {i : Fin (a + 1) // i ≠ i₀} ⊕ {j : Fin (b + 1) // j ≠ j₀}
      let E := MvPolynomial T R_GLm
      let uE : Fin (a + 1) → E := fun i => if h : i = i₀ then 1 else MvPolynomial.X (.inl ⟨i, h⟩)
      let vE : Fin (b + 1) → E := fun j => if h : j = j₀ then 1 else MvPolynomial.X (.inr ⟨j, h⟩)
      let xE : Fin m → E := fun k => ∑ i, C (G (fa i) k) * uE i
      let yE : Fin m → E := fun k => ∑ j, C (G (fb j) k) * vE j
      obtain ⟨chartX, hxE, hyE, hchartX_open, hΦ₁_c, hΦ₂_c, hcov⟩ := hcover_X i₀ j₀
      obtain ⟨w, rfl⟩ := hcov z hi₀ hj₀
      have ⟨p, hp⟩ : ∃ p : Fin m, xE p ∉ w.asIdeal := by
        by_contra hall; push Not at hall
        exact w.isPrime.ne_top (top_le_iff.mp (hxE ▸ Ideal.span_le.mpr (by rintro _ ⟨p, rfl⟩; exact hall p)))
      have ⟨q, hq⟩ : ∃ q : Fin m, yE q ∉ w.asIdeal := by
        by_contra hall; push Not at hall
        exact w.isPrime.ne_top (top_le_iff.mp (hyE ▸ Ideal.span_le.mpr (by rintro _ ⟨q, rfl⟩; exact hall q)))
      obtain ⟨ψ, hiU_open, hiV_open, hsq, _, _, hsm⟩ :=
        hchart_square i₀ j₀ p q chartX hxE hyE hchartX_open hΦ₁_c hΦ₂_c
      let Eloc := Localization.Away (xE p * yE q)
      have hw_loc : w ∈ (Spec.map (CommRingCat.ofHom (algebraMap E Eloc))).opensRange := by
        rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of E) (xE p * yE q)]
        exact fun h => (w.isPrime.mem_or_mem h).elim hp hq
      obtain ⟨w', hw'⟩ := hw_loc
      exact ⟨_, _, _, _, ψ.toRingHom, _, _, hiU_open, hiV_open,
        ⟨w', by simpa using congrArg chartX.base hw'⟩, hsq, hsm⟩
    exact smoothOfRelativeDimension_of_comp_mono Φ openImmm
  · -- Action on complex points `y : Spec ℂ ⟶ GLm` and `A`-points `([u], [v])`
    intro y hy φy M N ιy A _ _ u v hu hv w p
    have hφy_alg : ∀ c : ℂ, φy (algebraMap ℂ R_GLm c) = c := by
      intro c
      have h := congrArg (fun f => ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom c) hy
      dsimp only [toSpecGLm] at h
      simp only [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop, Category.id_comp,
        Iso.inv_hom_id, CommRingCat.hom_id, RingHom.id_apply] at h
      rw [show (Spec.map (CommRingCat.ofHom (algebraMap ℂ R_GLm))).appTop =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ≫ CommRingCat.ofHom (algebraMap ℂ R_GLm) ≫
          (Scheme.ΓSpecIso (CommRingCat.of R_GLm)).inv by
        rw [← Scheme.ΓSpecIso_naturality_assoc, Iso.hom_inv_id, Category.comp_id]] at h
      simp only [Category.assoc, Iso.inv_hom_id_assoc] at h
      simpa only [φy, CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] using h
    have hy_spec : y = Spec.map (CommRingCat.ofHom φy) := spec_hom_eq_map y
    let φA : R_GLm →ₐ[ℂ] A :=
      { (algebraMap ℂ A).comp φy with
        commutes' := fun c => by simp [hφy_alg c] }
    have hM_eq : (fun j : Fin m => ∑ i, algebraMap ℂ A (M i j) * u i) =
        fun j : Fin m => ∑ i, φA (G (fa i) j) * u i := rfl
    have hN_eq : (fun j : Fin m => ∑ i, algebraMap ℂ A (N i j) * v i) =
        fun j : Fin m => ∑ i, φA (G (fb i) j) * v i := rfl
    have hx := span_linAction_eq_top G hG_det φA.toRingHom fa u hu
    have hy' := span_linAction_eq_top G hG_det φA.toRingHom fb v hv
    refine ⟨hM_eq.symm ▸ hx, hN_eq.symm ▸ hy', ?_, ?_⟩
    · simp only [Category.assoc]
      rw [reassoc_of% hΦ_open]
      simp only [Φ_prod, pullback.lift_fst]
      have h1 : (p ≫ ιy ≫ q_a) ≫ linActionProj G hG_det fa ≫ Proj.projMap (Fin m) ℂ R_GLm ≫
          (standardProjectiveComparison (a + b + 1)).hom =
          projectiveCoordinatePoint (R := ℂ) (fun j : Fin m => ∑ i, φA (G (fa i) j) * u i) hx := by
        refine linAction_coord_point G hG_det φA fa u hu (p ≫ ιy ≫ q_a) ?_ ?_
        · rw [Category.assoc, Category.assoc, hqa_base]
          dsimp only [ιy]
          rw [pullback.lift_fst]
          dsimp only [p, toSpecPab]
          simp only [pullback.lift_fst_assoc, Category.assoc,
            reassoc_of% (standardProjectiveComparison_inv_toBase a),
            reassoc_of% (projectiveCoordinatePoint_toBase (R := ℂ) u hu),
            hy_spec, ← Spec.map_comp]
          rfl
        · rw [Category.assoc, Category.assoc, reassoc_of% hqa_snd]
          dsimp only [ιy]
          rw [pullback.lift_snd_assoc]
          dsimp only [p]
          simp only [Category.id_comp, pullback.lift_fst_assoc, Category.assoc,
            Iso.inv_hom_id, Category.comp_id]
      dsimp only [Pm]
      exact h1
    · simp only [Category.assoc]
      rw [reassoc_of% hΦ_open]
      simp only [Φ_prod, pullback.lift_snd]
      have h2 : (p ≫ ιy ≫ q_b) ≫ linActionProj G hG_det fb ≫ Proj.projMap (Fin m) ℂ R_GLm ≫
          (standardProjectiveComparison (a + b + 1)).hom =
          projectiveCoordinatePoint (R := ℂ) (fun j : Fin m => ∑ i, φA (G (fb i) j) * v i) hy' := by
        refine linAction_coord_point G hG_det φA fb v hv (p ≫ ιy ≫ q_b) ?_ ?_
        · rw [Category.assoc, Category.assoc, hqb_base]
          dsimp only [ιy]
          rw [pullback.lift_fst]
          dsimp only [p, toSpecPab]
          simp only [pullback.lift_fst_assoc, Category.assoc,
            reassoc_of% (standardProjectiveComparison_inv_toBase a),
            reassoc_of% (projectiveCoordinatePoint_toBase (R := ℂ) u hu),
            hy_spec, ← Spec.map_comp]
          rfl
        · rw [Category.assoc, Category.assoc, reassoc_of% hqb_snd]
          dsimp only [ιy]
          rw [pullback.lift_snd_assoc]
          dsimp only [p]
          simp only [Category.id_comp, pullback.lift_snd_assoc, Category.assoc,
            Iso.inv_hom_id, Category.comp_id]
      dsimp only [Pm]
      exact h2

end HodgeAtoms
