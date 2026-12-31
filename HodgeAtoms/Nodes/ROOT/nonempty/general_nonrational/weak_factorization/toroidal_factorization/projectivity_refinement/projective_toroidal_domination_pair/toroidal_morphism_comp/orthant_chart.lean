module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
public import TauCeti.Geometry.Toric.Algebraic.Fan.AffineSpace.Scheme
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import TauCeti.Geometry.Toric.Algebraic.FaceLocalization
import Mathlib.LinearAlgebra.Pi

/-!
# Charts of the faces of the fan of affine space
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.Toric Multiplicative

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A point of affine space lies in the chart of the face of the orthant spanned by the basis
vectors of `J` exactly when no coordinate outside `J` vanishes at it. -/
@[blueprint "mem_range_affineSpace_chart_iff"]
theorem mem_range_affineSpace_chart_iff {n : Type} [Fintype n]
    (hn : IsIntegralLattice ((Int.castAddHom ℝ).compLeft n)) (J : Set n)
    (τ : (Fan.affineSpace (Pi.basisFun ℤ n) hn).cones)
    (hτ : τ.1 = PointedCone.hull ℝ
      ((fun i => (Int.castAddHom ℝ).compLeft n (Pi.basisFun ℤ n i)) '' J))
    (y : (Fan.affineSpace (Pi.basisFun ℤ n) hn).algebraicRealization) :
    y ∈ Set.range ((Fan.affineSpace (Pi.basisFun ℤ n) hn).affineToricChartι τ) ↔
      ∀ i ∉ J, (Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ n) hn).hom y ∉
        (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 i} := by
  classical
  let Φ := Fan.affineSpace (Pi.basisFun ℤ n) hn
  let M := Fan.affineSpaceMaximalCone (Pi.basisFun ℤ n) hn
  have hM : M.1 = PointedCone.hull ℝ
      (Set.range fun i => (Int.castAddHom ℝ).compLeft n (Pi.basisFun ℤ n i)) :=
    projectiveSpaceCone_compl_none _
  have hbasis (i : n) : (Int.castAddHom ℝ).compLeft n (Pi.basisFun ℤ n i) =
      (Pi.single i 1 : n → ℝ) := by
    funext j
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h]
  -- The orthant consists of the vectors with nonnegative coordinates.
  have hhull (K : Set n) (v : n → ℝ) :
      v ∈ PointedCone.hull ℝ ((fun i => (Int.castAddHom ℝ).compLeft n (Pi.basisFun ℤ n i)) '' K) ↔
        (∀ i, 0 ≤ v i) ∧ ∀ i ∉ K, v i = 0 := by
    constructor
    · intro hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := hx
        refine ⟨fun j => ?_, fun j hj => ?_⟩
        · simp only [hbasis, Pi.single_apply]
          split_ifs <;> norm_num
        · simp only [hbasis]
          exact Pi.single_eq_of_ne (fun h : j = i => hj (by rw [h]; exact hi)) _
      | zero => exact ⟨fun _ => le_rfl, fun _ _ => rfl⟩
      | add x z _ _ hx hz =>
        exact ⟨fun i => add_nonneg (hx.1 i) (hz.1 i),
          fun i hi => by rw [Pi.add_apply, hx.2 i hi, hz.2 i hi, add_zero]⟩
      | smul a x _ hx =>
        exact ⟨fun i => mul_nonneg a.2 (hx.1 i),
          fun i hi => by rw [Pi.smul_apply, hx.2 i hi, smul_zero]⟩
    · rintro ⟨h0, hK⟩
      rw [← Finset.univ_sum_single v]
      refine sum_mem fun i _ => ?_
      by_cases hi : i ∈ K
      · have : (Pi.single i (v i) : n → ℝ) =
            (⟨v i, h0 i⟩ : {c : ℝ // 0 ≤ c}) • (Int.castAddHom ℝ).compLeft n (Pi.basisFun ℤ n i) := by
          rw [hbasis]
          change _ = v i • (Pi.single i 1 : n → ℝ)
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · rw [hK i hi, Pi.single_zero]
        exact zero_mem _
  let S : Finset n := Finset.univ.filter fun i => i ∉ J
  let χ (i : n) : dualSemigroup Φ.lattice M.1 :=
    ⟨((Pi.basisFun ℤ n).coord i).toAddMonoidHom,
      Fan.coord_mem_dualSemigroup_affineSpace _ _ i M⟩
  let m : dualSemigroup Φ.lattice M.1 := ∑ i ∈ S, χ i
  have hchar (v : n → ℝ) : Φ.lattice.realCharacter (m : (n → ℤ) →+ ℤ) v = ∑ i ∈ S, v i := by
    have h : Φ.lattice.realCharacter (m : (n → ℤ) →+ ℤ) =
        ∑ i ∈ S, (LinearMap.proj i : (n → ℝ) →ₗ[ℝ] ℝ) := by
      symm
      apply Φ.lattice.eq_realCharacter
      intro w
      simp [m, χ, LinearMap.sum_apply, Pi.basisFun]
    rw [h, LinearMap.sum_apply]
    rfl
  have hface := PointedCone.isFaceOf_inf_ker ((mem_dualSemigroup Φ.lattice _).1 m.property)
  have hτF : τ.1 = M.1 ⊓ PointedCone.ofSubmodule
      (LinearMap.ker (Φ.lattice.realCharacter (m : (n → ℤ) →+ ℤ))) := by
    ext v
    rw [hτ, hhull]
    change _ ↔ v ∈ M.1 ∧ Φ.lattice.realCharacter (m : (n → ℤ) →+ ℤ) v = 0
    have hMv : v ∈ M.1 ↔ ∀ i, 0 ≤ v i := by
      rw [hM, ← Set.image_univ, hhull]
      simp
    rw [hMv, hchar]
    refine and_congr_right fun h0 => ?_
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 i]
    simp [S]
  obtain ⟨y₀, rfl⟩ : y ∈ Set.range (Φ.affineToricChartι M) := by
    have : Surjective (Φ.affineToricChartι M) := by
      have : IsIso (Φ.affineToricChartι M) := by
        have h := Fan.affineToricChartι_comp_affineSpaceAlgebraicIso_hom (Pi.basisFun ℤ n) hn
        have h' : IsIso (CommRingCat.ofHom
            (Fan.affineSpaceCoordinateRingEquiv (Pi.basisFun ℤ n) hn).symm.toRingHom) :=
          (Fan.affineSpaceCoordinateRingEquiv (Pi.basisFun ℤ n) hn).symm.toRingEquiv.toCommRingCatIso.isIso_hom
        rw [← Iso.eq_comp_inv] at h
        rw [h]
        infer_instance
      infer_instance
    exact this.surj y
  -- The chart of the face is the basic open of the product of the coordinates outside `J`.
  have h1 : Φ.affineToricChartι M y₀ ∈ Set.range (Φ.affineToricChartι τ) ↔
      y₀ ∈ Set.range (faceAffineToricSchemeMap Φ.lattice hface) := by
    let ρ : Φ.cones := ⟨_, Φ.mem_of_isFaceOf M.property hface⟩
    have hρ : ρ = τ := Subtype.ext hτF.symm
    have h2 := Fan.faceAffineToricSchemeMap_comp_affineToricChartι (Φ := Φ) (τ := ρ) (σ := M) hface
    rw [← hρ, ← h2]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, (Φ.affineToricChartι M).isOpenEmbedding.injective hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, congrArg (Φ.affineToricChartι M) hz⟩
  have h3 : y₀ ∈ Set.range (faceAffineToricSchemeMap Φ.lattice hface) ↔
      (MonoidAlgebra.single (ofAdd m) (1 : ℂ) : affineCoordinateRing Φ.lattice M.1) ∉
        y₀.asIdeal := by
    have h4 := range_faceAffineToricSchemeMap Φ.lattice (Φ.isToricCone M.property).fg m
    exact iff_of_eq (congrArg (y₀ ∈ ·) h4)
  have h5 (i : n) : (Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ n) hn).hom
        (Φ.affineToricChartι M y₀) ∈ (𝔸(n; 𝐒)).basicOpen (AffineSpace.coord 𝐒 i) ↔
      (MonoidAlgebra.single (ofAdd (χ i)) (1 : ℂ) : affineCoordinateRing Φ.lattice M.1) ∉
        y₀.asIdeal := by
    let g := Φ.affineToricChartι M ≫ (Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ n) hn).hom
    have h6 := Scheme.preimage_basicOpen g (AffineSpace.coord 𝐒 i)
    have h7 : g.appTop (AffineSpace.coord 𝐒 i) = (Scheme.ΓSpecIso _).inv
        (MonoidAlgebra.single (ofAdd (χ i)) 1) :=
      Fan.affineToricChartι_comp_affineSpaceAlgebraicIso_hom_appTop_coord _ _ i
    change y₀ ∈ g ⁻¹ᵁ (𝔸(n; 𝐒)).basicOpen (AffineSpace.coord 𝐒 i) ↔ _
    rw [h6]
    change y₀ ∈ (Spec _).basicOpen (g.appTop (AffineSpace.coord 𝐒 i)) ↔ _
    rw [h7, basicOpen_eq_of_affine]
    rfl
  have h8 : (MonoidAlgebra.single (ofAdd m) (1 : ℂ) : affineCoordinateRing Φ.lattice M.1) =
      ∏ i ∈ S, MonoidAlgebra.single (ofAdd (χ i)) (1 : ℂ) := by
    simp only [← MonoidAlgebra.of_apply]
    rw [← map_prod, ← ofAdd_sum]
  rw [h1, h3, h8, y₀.isPrime.prod_mem_iff]
  simp only [not_exists, not_and, S, Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall₂_congr fun i _ => ?_
  rw [Scheme.zeroLocus_singleton, Set.mem_compl_iff, SetLike.mem_coe, not_not, h5]

end HodgeAtoms
