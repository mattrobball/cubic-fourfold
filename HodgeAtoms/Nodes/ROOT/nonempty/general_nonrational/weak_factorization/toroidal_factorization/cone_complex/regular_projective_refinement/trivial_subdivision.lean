module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import TauCeti.Geometry.Toric.Algebraic.Ray.Face
import TauCeti.Geometry.Toric.Algebraic.Regular

/-!
# The trivial subdivision of a cone complex

The faces of the orthants of the cells form a subdivision with regular fans. It is projective: the
support function is zero, and a face of an orthant is cut out by the sum of the coordinates which
vanish on it.
-/

public section

namespace HodgeAtoms

open TauCeti TauCeti.Toric

universe u

/-- A face of the nonnegative orthant is the locus where the coordinates whose unit vectors are
outside the face vanish. -/
private theorem mem_face_positive_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : PointedCone ℝ (ι → ℝ)} (hF : F.IsFaceOf (PointedCone.positive ℝ (ι → ℝ))) {v : ι → ℝ}
    (hv : 0 ≤ v) : v ∈ F ↔ ∀ r, (Pi.single r 1 : ι → ℝ) ∉ F → v r = 0 := by
  constructor
  · intro hvF r hr
    by_contra hne
    have hpos : 0 < v r := lt_of_le_of_ne (hv r) (Ne.symm hne)
    refine hr (hF.mem_of_smul_add_mem (a := v r) (y := Function.update v r 0) ?_ ?_ hpos ?_)
    · exact (PointedCone.mem_positive ℝ _).2 (Pi.single_nonneg.2 zero_le_one)
    · refine (PointedCone.mem_positive ℝ _).2 fun s => ?_
      by_cases hs : s = r
      · subst hs
        rw [Function.update_self]
        exact le_rfl
      · rw [Function.update_of_ne hs]
        exact hv s
    · have h1 : v r • (Pi.single r 1 : ι → ℝ) + Function.update v r 0 = v := by
        funext s
        by_cases hs : s = r
        · subst hs
          simp
        · simp [hs]
      rw [h1]
      exact hvF
  · intro h
    have h1 : v = ∑ r, v r • (Pi.single r 1 : ι → ℝ) := by
      funext s
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h1]
    refine Submodule.sum_mem _ fun r _ => ?_
    by_cases hr : (Pi.single r 1 : ι → ℝ) ∈ F
    · exact PointedCone.smul_mem _ (hv r) hr
    · rw [h r hr, zero_smul]
      exact Submodule.zero_mem _

/-- The orthants with their faces form a projective subdivision with regular fans, whose cones in
each cell are the faces of the orthant. (The given subdivision only records that the integral
vectors of each cell form a lattice.) -/
theorem ConeComplex.Subdivision.exists_trivial_cones {K : ConeComplex.{u}} (Δ : K.Subdivision) :
    ∃ Δ₀ : K.Subdivision, (∀ c, (Δ₀.fan c).IsRegular) ∧ Δ₀.IsProjective ∧
      ∀ c, (Δ₀.fan c).cones = {σ | σ.IsFaceOf (PointedCone.positive ℝ (K.rays c → ℝ))} := by
  classical
  have hray : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
  let _ : ∀ c : K.Cell, Fintype (K.rays c) := fun c => Fintype.ofFinite _
  have hreg : ∀ c, IsRegularCone (K.cellLattice c) (PointedCone.positive ℝ (K.rays c → ℝ)) := by
    intro c
    have h1 := isRegularCone_hull_image_basis (Δ.fan c).lattice (Pi.basisFun ℤ (K.rays c)) Set.univ
    have h2 : PointedCone.hull ℝ (K.cellLattice c '' (Pi.basisFun ℤ (K.rays c) '' Set.univ)) =
        PointedCone.positive ℝ (K.rays c → ℝ) := by
      have h3 : ∀ r, K.cellLattice c (Pi.basisFun ℤ (K.rays c) r) = Pi.single r 1 := by
        intro r
        funext s
        change ((Pi.basisFun ℤ (K.rays c) r s : ℤ) : ℝ) = _
        rw [Pi.basisFun_apply, Pi.single_apply, Pi.single_apply]
        split_ifs <;> simp
      refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
      · rintro _ ⟨_, ⟨r, -, rfl⟩, rfl⟩
        rw [h3 r]
        exact (PointedCone.mem_positive ℝ _).2 (Pi.single_nonneg.2 zero_le_one)
      · have hv' := (PointedCone.mem_positive ℝ _).1 hv
        have h1 : v = ∑ r, v r • (Pi.single r 1 : K.rays c → ℝ) := by
          funext s
          simp [Finset.sum_apply, Pi.single_apply]
        rw [h1]
        refine Submodule.sum_mem _ fun r _ => PointedCone.smul_mem _ (hv' r) ?_
        exact PointedCone.subset_hull ⟨_, ⟨r, trivial, rfl⟩, h3 r⟩
    exact h2 ▸ h1
  have hpos : ∀ c (v : K.rays c → ℝ), v ∈ PointedCone.positive ℝ (K.rays c → ℝ) ↔ ∀ r, 0 ≤ v r :=
    fun c v => PointedCone.mem_positive ℝ _
  refine ⟨⟨fun c => Fan.ofCone (Δ.fan c).lattice (hreg c).toIsToricCone,
    fun c => Fan.support_ofCone _ _, fun c d h _ => ?_⟩, fun c => Fan.isRegular_ofCone _ (hreg c),
    (ConeComplex.Subdivision.isProjective_iff _).2 ⟨fun _ _ => 0, fun _ _ _ _ _ _ _ => rfl,
      fun c σ hσ => ?_⟩, fun c => Set.ext fun σ => Fan.mem_ofCone_cones _ _⟩
  · ext C
    rw [Fan.mem_ofCone_cones]
    constructor
    · intro hC
      refine ⟨C.map (ConeComplex.faceExtend h), ⟨(Fan.mem_ofCone_cones _ _).2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rintro _ ⟨u, hu, rfl⟩
        refine (hpos _ _).2 fun r => ?_
        change 0 ≤ ConeComplex.faceExtend h u r
        rw [ConeComplex.faceExtend_apply]
        by_cases hr : r.1 ∈ K.rays d
        · rw [dite_eq_left hr]
          exact (hpos _ _).1 (hC.le hu) _
        · rw [dite_eq_right hr]
      · intro x y a hx hy ha hxy
        obtain ⟨u, hu, hux⟩ := hxy
        have hx' := (hpos _ _).1 hx
        have hy' := (hpos _ _).1 hy
        have hz : ∀ r : K.rays c, r.1 ∉ K.rays d → x r = 0 ∧ y r = 0 := by
          intro r hr
          have h1 : ConeComplex.faceExtend h u r = a * x r + y r := congrFun hux r
          rw [ConeComplex.faceExtend_apply, dite_eq_right hr] at h1
          have h2 := mul_nonneg ha.le (hx' r)
          have h3 := hy' r
          have h4 : a * x r = 0 := by linarith
          exact ⟨(mul_eq_zero.1 h4).resolve_left ha.ne', by linarith⟩
        refine ⟨LinearMap.funLeft ℝ ℝ (Set.inclusion h) x, ?_,
          ConeComplex.faceExtend_funLeft h fun r hr => (hz r hr).1⟩
        refine hC.mem_of_smul_add_mem (y := LinearMap.funLeft ℝ ℝ (Set.inclusion h) y)
          ((hpos _ _).2 fun r => hx' _) ((hpos _ _).2 fun r => hy' _) ha ?_
        have h5 := congrArg (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) hux
        have h6 : LinearMap.funLeft ℝ ℝ (Set.inclusion h) (ConeComplex.faceExtend h u) = u :=
          ConeComplex.funLeft_faceExtend h u
        rw [← map_smul, ← map_add]
        exact (h6.symm.trans h5) ▸ hu
      · rintro _ ⟨u, -, rfl⟩ r hr
        change ConeComplex.faceExtend h u r = 0
        rw [ConeComplex.faceExtend_apply, dite_eq_right hr]
      · ext x
        constructor
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          have h1 := ConeComplex.funLeft_faceExtend h v
          exact h1.symm ▸ hv
        · intro hx
          exact ⟨_, ⟨x, hx, rfl⟩, ConeComplex.funLeft_faceExtend h x⟩
    · rintro ⟨F, ⟨hF, hFv⟩, rfl⟩
      rw [Fan.mem_ofCone_cones] at hF
      refine ⟨?_, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact (hpos _ _).2 fun r => (hpos _ _).1 (hF.le hv) _
      · intro x y a hx hy ha hxy
        obtain ⟨v, hv, hvx⟩ := hxy
        have hnn : ∀ z ∈ PointedCone.positive ℝ (K.rays d → ℝ),
            ConeComplex.faceExtend h z ∈ PointedCone.positive ℝ (K.rays c → ℝ) := by
          intro z hz
          refine (hpos _ _).2 fun r => ?_
          rw [ConeComplex.faceExtend_apply]
          by_cases hr : r.1 ∈ K.rays d
          · rw [dite_eq_left hr]
            exact (hpos _ _).1 hz _
          · rw [dite_eq_right hr]
        refine ⟨ConeComplex.faceExtend h x, ?_, ConeComplex.funLeft_faceExtend h x⟩
        refine hF.mem_of_smul_add_mem (y := ConeComplex.faceExtend h y) (hnn x hx) (hnn y hy) ha ?_
        have h1 : ConeComplex.faceExtend h (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v) = v :=
          ConeComplex.faceExtend_funLeft h (hFv v hv)
        have h2 := congrArg (ConeComplex.faceExtend h) hvx
        rw [← map_smul, ← map_add]
        exact (h1.symm.trans h2) ▸ hv
  · have hF := (Fan.mem_ofCone_cones _ _).1 hσ
    refine ⟨-∑ r : K.rays c, if (Pi.single r 1 : K.rays c → ℝ) ∈ σ then 0 else LinearMap.proj r,
      fun n => ⟨-∑ r : K.rays c, if (Pi.single r 1 : K.rays c → ℝ) ∈ σ then 0 else n r, ?_⟩,
      fun v hv => ?_⟩
    · rw [LinearMap.neg_apply, LinearMap.sum_apply, Int.cast_neg, Int.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs
      · simp
      · rfl
    · have h1 : ∀ r : K.rays c, 0 ≤
          (if (Pi.single r 1 : K.rays c → ℝ) ∈ σ then (0 : (K.rays c → ℝ) →ₗ[ℝ] ℝ)
            else LinearMap.proj r) v := by
        intro r
        split_ifs
        · exact le_rfl
        · exact hv r
      rw [LinearMap.neg_apply, LinearMap.sum_apply]
      refine ⟨neg_nonpos.2 (Finset.sum_nonneg fun r _ => h1 r), ?_⟩
      rw [neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun r _ => h1 r, mem_face_positive_iff hF hv]
      refine forall_congr' fun r => ?_
      by_cases hr : (Pi.single r 1 : K.rays c → ℝ) ∈ σ
      · simp [hr]
      · simp [hr]

/-- The orthants with their faces form a projective subdivision with regular fans. (The given
subdivision only records that the integral vectors of each cell form a lattice.) -/
theorem ConeComplex.Subdivision.exists_trivial {K : ConeComplex.{u}} (Δ : K.Subdivision) :
    ∃ Δ₀ : K.Subdivision, (∀ c, (Δ₀.fan c).IsRegular) ∧ Δ₀.IsProjective := by
  obtain ⟨Δ₀, h1, h2, -⟩ := Δ.exists_trivial_cones
  exact ⟨Δ₀, h1, h2⟩

end HodgeAtoms
