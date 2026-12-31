module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at.api
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import TauCeti.Geometry.Toric.Algebraic.Fan.StarSubdivision
import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision
import TauCeti.Geometry.Toric.Algebraic.Ray.Generation
import TauCeti.Geometry.Toric.Algebraic.Ray.Primitive
import TauCeti.Geometry.Toric.Algebraic.Ray.Basic
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# Smooth star subdivisions preserve projectivity

A smooth star subdivision of a projective subdivision of a regular cone complex is
projective: subtract a small multiple of the star hat function of the subdivided cone
from a strictly convex support function of the original subdivision.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

universe u

/-- Every point of a regular cone is a nonnegative combination of its primitive ray
generators. -/
theorem ConeComplex.Subdivision.exists_starCoeff {K : ConeComplex.{u}} {Δ : K.Subdivision}
    (hΔ : ∀ c, (Δ.fan c).IsRegular) (c : K.Cell) (δ : PointedCone ℝ (K.rays c → ℝ))
    (hδ : δ ∈ (Δ.fan c).cones) [Fintype (ToricRay δ)] {z : K.rays c → ℝ} (hz : z ∈ δ) :
    ∃ coeff : ToricRay δ → ℝ, (∀ ρ, 0 ≤ coeff ρ) ∧
      ∑ ρ, coeff ρ • (K.cellLattice c)
        (primitiveGenerator (Δ.fan c).lattice ((TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) δ hδ).toIsToricCone) ρ) = z := by
  have hmem : z ∈ PointedCone.hull ℝ
      ((fun ρ => (K.cellLattice c)
        (primitiveGenerator (Δ.fan c).lattice ((TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) δ hδ).toIsToricCone) ρ)) '' Set.univ) := by
    have heq : (fun ρ => (K.cellLattice c)
          (primitiveGenerator (Δ.fan c).lattice
            ((TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) δ hδ).toIsToricCone) ρ)) '' Set.univ =
        (K.cellLattice c) '' Set.range
          (primitiveGenerator (Δ.fan c).lattice
            ((TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) δ hδ).toIsToricCone)) := by
      ext y
      constructor
      · rintro ⟨ρ, -, rfl⟩
        exact ⟨primitiveGenerator (Δ.fan c).lattice
          ((TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) δ hδ).toIsToricCone) ρ, ⟨ρ, rfl⟩, rfl⟩
      · rintro ⟨n, ⟨ρ, rfl⟩, rfl⟩
        exact ⟨ρ, Set.mem_univ ρ, rfl⟩
    rw [heq, (TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) δ hδ).toIsToricCone.hull_primitiveGenerator
      (Δ.fan c).lattice]
    exact hz
  obtain ⟨coeff, -, hcoeff0, hcoeffsum⟩ := (PointedCone.mem_hull_image_iff_sum).1 hmem
  exact ⟨coeff, hcoeff0, hcoeffsum⟩

/-- The coefficient of a primitive ray generator in the expansion of a point of a regular
cone in terms of its primitive ray generators, chosen once and for all. -/
noncomputable def ConeComplex.Subdivision.starCoeff {K : ConeComplex.{u}} {Δ : K.Subdivision}
    (hΔ : ∀ c, (Δ.fan c).IsRegular) (c : K.Cell) (δ : PointedCone ℝ (K.rays c → ℝ))
    (hδ : δ ∈ (Δ.fan c).cones) [Fintype (ToricRay δ)] (ρ : ToricRay δ)
    (z : K.rays c → ℝ) : ℝ :=
  @dite ℝ (z ∈ δ) (Classical.propDecidable (z ∈ δ))
    (fun hz => Classical.choose (ConeComplex.Subdivision.exists_starCoeff hΔ c δ hδ hz) ρ)
    (fun _ => 0)

/-- The chosen coefficients are nonnegative and reconstruct the point. -/
theorem ConeComplex.Subdivision.starCoeff_spec {K : ConeComplex.{u}} {Δ : K.Subdivision}
    (hΔ : ∀ c, (Δ.fan c).IsRegular) (c : K.Cell) (δ : PointedCone ℝ (K.rays c → ℝ))
    (hδ : δ ∈ (Δ.fan c).cones) [Fintype (ToricRay δ)] {z : K.rays c → ℝ} (hz : z ∈ δ) :
    (∀ ρ, 0 ≤ ConeComplex.Subdivision.starCoeff hΔ c δ hδ ρ z) ∧
    ∑ ρ, ConeComplex.Subdivision.starCoeff hΔ c δ hδ ρ z •
      (K.cellLattice c)
        (primitiveGenerator (Δ.fan c).lattice ((TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) δ hδ).toIsToricCone) ρ) = z := by
  unfold ConeComplex.Subdivision.starCoeff
  constructor
  · intro ρ
    rw [dif_pos hz]
    exact (Classical.choose_spec
      (ConeComplex.Subdivision.exists_starCoeff hΔ c δ hδ hz)).1 ρ
  · have hsum : ∀ ρ : ToricRay δ,
        (@dite ℝ (z ∈ δ) (Classical.propDecidable (z ∈ δ))
          (fun hz => Classical.choose
            (ConeComplex.Subdivision.exists_starCoeff hΔ c δ hδ hz) ρ)
          (fun _ => 0)) =
          Classical.choose (ConeComplex.Subdivision.exists_starCoeff hΔ c δ hδ hz) ρ := by
      intro ρ
      rw [dif_pos hz]
    simp only [hsum]
    exact (Classical.choose_spec
      (ConeComplex.Subdivision.exists_starCoeff hΔ c δ hδ hz)).2

/-- Coefficients in a face agree with coefficients in the whole cone, and coefficients at
rays outside the face vanish. -/
theorem ConeComplex.Subdivision.starCoeff_eq_of_isFaceOf {K : ConeComplex.{u}}
    {Δ : K.Subdivision} (hΔ : ∀ c, (Δ.fan c).IsRegular) {c : K.Cell}
    {δ τ : PointedCone ℝ (K.rays c → ℝ)} (hδ : δ ∈ (Δ.fan c).cones)
    (hτ : τ ∈ (Δ.fan c).cones) (hτδ : τ.IsFaceOf δ) [Fintype (ToricRay δ)]
    [Fintype (ToricRay τ)] {z : K.rays c → ℝ} (hzτ : z ∈ τ) (ρ : ToricRay τ) :
    ConeComplex.Subdivision.starCoeff hΔ c δ hδ (ToricRay.faceEmbedding hτδ ρ) z =
      ConeComplex.Subdivision.starCoeff hΔ c τ hτ ρ z ∧
    ∀ ρ' : ToricRay δ, ρ' ∉ Set.range (ToricRay.faceEmbedding hτδ) →
      ConeComplex.Subdivision.starCoeff hΔ c δ hδ ρ' z = 0 := by
  classical
  have hδreg := TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) δ hδ
  have hτreg := TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) τ hτ
  have hzδ : z ∈ δ := hτδ.le hzτ
  have hgen : ∀ ρ : ToricRay τ,
      (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice hδreg.toIsToricCone
        (ToricRay.faceEmbedding hτδ ρ)) =
      (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice hτreg.toIsToricCone ρ) := by
    intro ρ
    congr 1
    rw [primitiveGenerator_faceEmbedding]
  set d : ToricRay δ → ℝ := fun ρ' =>
    if h : ρ' ∈ Set.range (ToricRay.faceEmbedding hτδ) then
      ConeComplex.Subdivision.starCoeff hΔ c τ hτ (Classical.choose h) z
    else 0 with hd_def
  have hdemb : ∀ ρ : ToricRay τ,
      d (ToricRay.faceEmbedding hτδ ρ) =
        ConeComplex.Subdivision.starCoeff hΔ c τ hτ ρ z := by
    intro ρ
    have hρ : ToricRay.faceEmbedding hτδ ρ ∈ Set.range (ToricRay.faceEmbedding hτδ) :=
      ⟨ρ, rfl⟩
    simp only [hd_def, dif_pos hρ]
    have hchoose : Classical.choose hρ = ρ :=
      (ToricRay.faceEmbedding hτδ).injective (Classical.choose_spec hρ)
    rw [hchoose]
  have hd_out : ∀ ρ' : ToricRay δ, ρ' ∉ Set.range (ToricRay.faceEmbedding hτδ) →
      d ρ' = 0 := by
    intro ρ' hρ'
    simp only [hd_def, dif_neg hρ']
  have hdsum : ∑ ρ', d ρ' • (K.cellLattice c)
        (primitiveGenerator (Δ.fan c).lattice hδreg.toIsToricCone ρ') = z := by
    calc ∑ ρ', d ρ' • (K.cellLattice c)
          (primitiveGenerator (Δ.fan c).lattice hδreg.toIsToricCone ρ')
        = ∑ ρ' ∈ Finset.image (ToricRay.faceEmbedding hτδ) Finset.univ,
            d ρ' • (K.cellLattice c)
              (primitiveGenerator (Δ.fan c).lattice hδreg.toIsToricCone ρ') := by
          have houtside : ∀ ρ' ∈ (Finset.univ : Finset (ToricRay δ)),
              ρ' ∉ Finset.image (ToricRay.faceEmbedding hτδ) Finset.univ →
              d ρ' • (K.cellLattice c)
                (primitiveGenerator (Δ.fan c).lattice hδreg.toIsToricCone ρ') = 0 := by
            intro ρ' _ hρ'
            have h0 : d ρ' = 0 := by
              apply hd_out
              rw [ToricRay.range_faceEmbedding]
              intro hle
              apply hρ'
              have hrange : ρ' ∈ Set.range (ToricRay.faceEmbedding hτδ) := by
                rw [ToricRay.range_faceEmbedding]
                exact hle
              obtain ⟨ρ, hρ⟩ := hrange
              exact Finset.mem_image.2 ⟨ρ, Finset.mem_univ ρ, hρ⟩
            rw [h0, zero_smul]
          exact (Finset.sum_subset (Finset.subset_univ _) houtside).symm
      _ = ∑ ρ : ToricRay τ,
            ConeComplex.Subdivision.starCoeff hΔ c τ hτ ρ z •
              (K.cellLattice c)
                (primitiveGenerator (Δ.fan c).lattice hτreg.toIsToricCone ρ) := by
          rw [Finset.sum_image (fun ρ _ ρ' _ h =>
            (ToricRay.faceEmbedding hτδ).injective h)]
          exact Finset.sum_congr rfl fun ρ _ => by rw [hdemb ρ, hgen ρ]
      _ = z := (ConeComplex.Subdivision.starCoeff_spec hΔ c τ hτ hzτ).2
  have hunique : ∀ ρ' : ToricRay δ,
      ConeComplex.Subdivision.starCoeff hΔ c δ hδ ρ' z = d ρ' := by
    intro ρ'
    exact Fintype.linearIndependent_iffₛ.1
      (hδreg.linearIndependent_primitiveGenerator (Δ.fan c).lattice) _ _
      ((ConeComplex.Subdivision.starCoeff_spec hΔ c δ hδ hzδ).2.trans hdsum.symm) ρ'
  refine ⟨?_, ?_⟩
  · rw [hunique, hdemb ρ]
  · intro ρ' hρ'
    rw [hunique ρ', hd_out ρ' hρ']

/-- A cone of a cell fan is a copy of a chosen cone `τ` in a face cell if it is supported
on that face cell and restricts to `τ`. -/
def ConeComplex.Subdivision.IsStarCopy {K : ConeComplex.{u}} (Δ : K.Subdivision)
    (c₀ : K.Cell) (τ : PointedCone ℝ (K.rays c₀ → ℝ)) (c : K.Cell)
    (σ : PointedCone ℝ (K.rays c → ℝ)) : Prop :=
  σ ∈ (Δ.fan c).cones ∧
  (∀ v ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays c₀ → v r = 0) ∧
  ∃ h : K.rays c₀ ⊆ K.rays c,
    σ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ

/-- A copy of a chosen cone in a cell fan is unique. -/
theorem ConeComplex.Subdivision.IsStarCopy.unique {K : ConeComplex.{u}} {Δ : K.Subdivision}
    {c₀ : K.Cell} {τ : PointedCone ℝ (K.rays c₀ → ℝ)} {c : K.Cell}
    {σ₁ σ₂ : PointedCone ℝ (K.rays c → ℝ)}
    (h₁ : Δ.IsStarCopy c₀ τ c σ₁) (h₂ : Δ.IsStarCopy c₀ τ c σ₂) : σ₁ = σ₂ := by
  refine le_antisymm (fun v hv₁ => ?_) (fun v hv₂ => ?_)
  · obtain ⟨h, hmap⟩ := h₁.2.2
    obtain ⟨h', hmap'⟩ := h₂.2.2
    have hmem : (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) v ∈ τ := by
      rw [← hmap]
      exact ⟨v, hv₁, rfl⟩
    rw [← hmap'] at hmem
    obtain ⟨w, hw₂, hw⟩ := hmem
    have hvw : v = w := by
      funext r
      by_cases hr : r.1 ∈ K.rays c₀
      · have hfun := congrFun hw ⟨r.1, hr⟩
        simpa [LinearMap.funLeft_apply] using hfun.symm
      · rw [h₁.2.1 v hv₁ r hr, h₂.2.1 w hw₂ r hr]
    exact hvw.symm ▸ hw₂
  · obtain ⟨h, hmap⟩ := h₂.2.2
    obtain ⟨h', hmap'⟩ := h₁.2.2
    have hmem : (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) v ∈ τ := by
      rw [← hmap]
      exact ⟨v, hv₂, rfl⟩
    rw [← hmap'] at hmem
    obtain ⟨w, hw₁, hw⟩ := hmem
    have hvw : v = w := by
      funext r
      by_cases hr : r.1 ∈ K.rays c₀
      · have hfun := congrFun hw ⟨r.1, hr⟩
        simpa [LinearMap.funLeft_apply] using hfun.symm
      · rw [h₂.2.1 v hv₂ r hr, h₁.2.1 w hw₁ r hr]
    exact hvw.symm ▸ hw₁

/-- The least cone of a cell fan containing a given point of its support, or `⊥` outside
the support. -/
noncomputable def ConeComplex.Subdivision.leastConeOf {K : ConeComplex.{u}}
    (Δ : K.Subdivision) (c : K.Cell) (z : K.rays c → ℝ) :
    PointedCone ℝ (K.rays c → ℝ) := by
  classical
  exact if hz : z ∈ (Δ.fan c).support then
    ((Δ.fan c).finite_cones.toFinset.filter (fun δ => z ∈ δ)).inf'
      (by
        obtain ⟨δ, hδ, hzδ⟩ := (Δ.fan c).mem_support.1 hz
        exact ⟨δ, by simp [hδ, hzδ]⟩) id
  else ⊥

/-- The least cone of a cell fan containing a support point is a cone of the fan
containing the point and contained in every cone of the fan containing the point. -/
theorem ConeComplex.Subdivision.leastConeOf_spec {K : ConeComplex.{u}} {Δ : K.Subdivision}
    (c : K.Cell) {z : K.rays c → ℝ} (hz : z ∈ (Δ.fan c).support) :
    ConeComplex.Subdivision.leastConeOf Δ c z ∈ (Δ.fan c).cones ∧
    z ∈ ConeComplex.Subdivision.leastConeOf Δ c z ∧
    ∀ δ ∈ (Δ.fan c).cones, z ∈ δ → ConeComplex.Subdivision.leastConeOf Δ c z ≤ δ := by
  classical
  have hmem : ∀ (s : Finset (PointedCone ℝ (K.rays c → ℝ))) (hs : s.Nonempty),
      (∀ δ ∈ s, δ ∈ (Δ.fan c).cones) → s.inf' hs id ∈ (Δ.fan c).cones := by
    intro s
    induction s using Finset.induction with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | insert a s has ih =>
      intro hs hall
      by_cases hsne : s.Nonempty
      · have hinf : (insert a s).inf' hs id = a ⊓ s.inf' hsne id := by
          simp only [Finset.inf'_insert hsne, id_eq]
        rw [hinf]
        exact (Δ.fan c).inf_mem (hall a (Finset.mem_insert_self a s))
          (ih hsne (fun δ hδ => hall δ (Finset.mem_insert_of_mem hδ)))
      · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 hsne
        subst hs0
        simpa using hall a (Finset.mem_insert_self a ∅)
  have hzmem : ∀ (s : Finset (PointedCone ℝ (K.rays c → ℝ))) (hs : s.Nonempty),
      (∀ δ ∈ s, z ∈ δ) → z ∈ s.inf' hs id := by
    intro s
    induction s using Finset.induction with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | insert a s has ih =>
      intro hs hall
      by_cases hsne : s.Nonempty
      · have hinf : (insert a s).inf' hs id = a ⊓ s.inf' hsne id := by
          simp only [Finset.inf'_insert hsne, id_eq]
        rw [hinf, Submodule.mem_inf]
        exact ⟨hall a (Finset.mem_insert_self a s),
          ih hsne (fun δ hδ => hall δ (Finset.mem_insert_of_mem hδ))⟩
      · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 hsne
        subst hs0
        simpa using hall a (Finset.mem_insert_self a ∅)
  unfold ConeComplex.Subdivision.leastConeOf
  rw [dif_pos hz]
  refine ⟨?_, ?_, ?_⟩
  · exact hmem _ (by
      obtain ⟨δ, hδ, hzδ⟩ := (Δ.fan c).mem_support.1 hz
      exact ⟨δ, by simp [hδ, hzδ]⟩) (fun δ hδ =>
      (Δ.fan c).finite_cones.mem_toFinset.1 (Finset.mem_filter.1 hδ).1)
  · exact hzmem _ (by
      obtain ⟨δ, hδ, hzδ⟩ := (Δ.fan c).mem_support.1 hz
      exact ⟨δ, by simp [hδ, hzδ]⟩) (fun δ hδ => (Finset.mem_filter.1 hδ).2)
  · intro δ hδ hzδ
    have hmem : δ ∈ (Δ.fan c).finite_cones.toFinset.filter (fun δ => z ∈ δ) := by
      simp [hδ, hzδ]
    exact Finset.inf'_le id hmem

/-- Extension by zero of a function on the rays of a face cell to a function on the rays
of a larger cell, as a linear map. -/
noncomputable def ConeComplex.faceExtend {K : ConeComplex.{u}} {d c : K.Cell} (h : K.rays d ⊆ K.rays c) :
    (K.rays d → ℝ) →ₗ[ℝ] (K.rays c → ℝ) := by
  classical
  exact { toFun := fun w r => if hr : r.1 ∈ K.rays d then w ⟨r.1, hr⟩ else 0
          map_add' := by
            intro x y
            funext r
            by_cases hr : r.1 ∈ K.rays d <;> simp [hr]
          map_smul' := by
            intro a x
            funext r
            by_cases hr : r.1 ∈ K.rays d <;> simp [hr] }

/-- Extension by zero on integer ray functions, as a linear map. -/
noncomputable def ConeComplex.faceExtendInt {K : ConeComplex.{u}} {d c : K.Cell}
    (h : K.rays d ⊆ K.rays c) : (K.rays d → ℤ) →ₗ[ℤ] (K.rays c → ℤ) := by
  classical
  exact { toFun := fun w r => if hr : r.1 ∈ K.rays d then w ⟨r.1, hr⟩ else 0
          map_add' := by
            intro x y
            funext r
            by_cases hr : r.1 ∈ K.rays d <;> simp [hr]
          map_smul' := by
            intro a x
            funext r
            by_cases hr : r.1 ∈ K.rays d <;> simp [hr] }

/-- Extension by zero, pointwise. -/
theorem ConeComplex.faceExtend_apply {K : ConeComplex.{u}} {d c : K.Cell}
    (h : K.rays d ⊆ K.rays c) (w : K.rays d → ℝ) (r : K.rays c) :
    ConeComplex.faceExtend h w r =
      @dite ℝ (r.1 ∈ K.rays d) (Classical.propDecidable _)
        (fun hr => w ⟨r.1, hr⟩) (fun _ => 0) := by
  unfold ConeComplex.faceExtend
  rfl

/-- Integer extension by zero, pointwise. -/
theorem ConeComplex.faceExtendInt_apply {K : ConeComplex.{u}} {d c : K.Cell}
    (h : K.rays d ⊆ K.rays c) (w : K.rays d → ℤ) (r : K.rays c) :
    ConeComplex.faceExtendInt h w r =
      @dite ℤ (r.1 ∈ K.rays d) (Classical.propDecidable _)
        (fun hr => w ⟨r.1, hr⟩) (fun _ => 0) := by
  unfold ConeComplex.faceExtendInt
  rfl

/-- Restricting an extension by zero recovers the original function. -/
theorem ConeComplex.funLeft_faceExtend {K : ConeComplex.{u}} {d c : K.Cell}
    (h : K.rays d ⊆ K.rays c) (w : K.rays d → ℝ) :
    LinearMap.funLeft ℝ ℝ (Set.inclusion h) (ConeComplex.faceExtend h w) = w := by
  funext ⟨r, hr⟩
  rw [LinearMap.funLeft_apply, ConeComplex.faceExtend_apply]
  split_ifs with hr'
  · rfl
  · exact absurd hr hr'

/-- Extending the restriction of a supported function recovers the function. -/
theorem ConeComplex.faceExtend_funLeft {K : ConeComplex.{u}} {d c : K.Cell}
    (h : K.rays d ⊆ K.rays c) {v : K.rays c → ℝ}
    (hsupp : ∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0) :
    ConeComplex.faceExtend h (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v) = v := by
  funext r
  rw [ConeComplex.faceExtend_apply]
  split_ifs with hr
  · rw [LinearMap.funLeft_apply]
  · exact (hsupp r hr).symm

/-- Extending a restricted supported cone recovers the cone. -/
theorem ConeComplex.map_faceExtend_restrict {K : ConeComplex.{u}} {d c : K.Cell}
    (h : K.rays d ⊆ K.rays c) {σ : PointedCone ℝ (K.rays c → ℝ)}
    (hsupp : ∀ v ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0) :
    (σ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h))).map
      (ConeComplex.faceExtend h) = σ := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz, hzx⟩ := (PointedCone.mem_map).1 hx
    obtain ⟨y, hy, hyz⟩ := (PointedCone.mem_map).1 hz
    rw [← hzx, ← hyz, ConeComplex.faceExtend_funLeft h (hsupp y hy)]
    exact hy
  · intro hx
    exact (PointedCone.mem_map).2
      ⟨LinearMap.funLeft ℝ ℝ (Set.inclusion h) x,
        (PointedCone.mem_map).2 ⟨x, hx, rfl⟩,
        ConeComplex.faceExtend_funLeft h (hsupp x hx)⟩

/-- Transporting a cone of a face cell fan by extension by zero gives a cone of the
larger cell fan. -/
theorem ConeComplex.Subdivision.map_faceExtend_mem_fan {K : ConeComplex.{u}}
    {Δ : K.Subdivision} {d c : K.Cell} (h : K.rays d ⊆ K.rays c) (hface : K.faceLE d c)
    {δ' : PointedCone ℝ (K.rays d → ℝ)} (hδ' : δ' ∈ (Δ.fan d).cones) :
    δ'.map (ConeComplex.faceExtend h) ∈ (Δ.fan c).cones := by
  have himg := Δ.face_compat c d h hface
  rw [himg] at hδ'
  obtain ⟨δ, ⟨hδmem, hδsupp⟩, hδeq⟩ := hδ'
  rw [← hδeq, ConeComplex.map_faceExtend_restrict h hδsupp]
  exact hδmem

/-- The least cone of a point of a face cell, transported by extension by zero, is the
least cone of the extended point. -/
theorem ConeComplex.Subdivision.leastConeOf_faceExtend {K : ConeComplex.{u}}
    {Δ : K.Subdivision} {d c : K.Cell} (h : K.rays d ⊆ K.rays c) (hface : K.faceLE d c)
    {v' : K.rays d → ℝ} (hv' : v' ∈ (Δ.fan d).support) :
    Δ.leastConeOf c (ConeComplex.faceExtend h v') =
      (Δ.leastConeOf d v').map (ConeComplex.faceExtend h) := by
  have hδd := Δ.leastConeOf_spec d hv'
  have hv0' : 0 ≤ v' := by
    have h1 : v' ∈ (Δ.fan d).support := hv'
    rw [Δ.support_eq d] at h1
    exact (PointedCone.mem_positive ℝ (K.rays d → ℝ)).mp h1
  have hvEXT0 : 0 ≤ ConeComplex.faceExtend h v' := by
    rw [Pi.le_def]
    intro r
    rw [ConeComplex.faceExtend_apply]
    split_ifs with hr
    · exact (Pi.le_def.mp hv0') ⟨r.1, hr⟩
    · exact le_refl 0
  have hvEXTsupp : ConeComplex.faceExtend h v' ∈ (Δ.fan c).support := by
    rw [Δ.support_eq c]
    exact (PointedCone.mem_positive ℝ (K.rays c → ℝ)).mpr hvEXT0
  have hδc := Δ.leastConeOf_spec c hvEXTsupp
  have hmapmem := Δ.map_faceExtend_mem_fan h hface hδd.1
  have hEXTmem : ConeComplex.faceExtend h v' ∈
      (Δ.leastConeOf d v').map (ConeComplex.faceExtend h) :=
    (PointedCone.mem_map).2 ⟨v', hδd.2.1, rfl⟩
  have hδcle : Δ.leastConeOf c (ConeComplex.faceExtend h v') ≤
      (Δ.leastConeOf d v').map (ConeComplex.faceExtend h) :=
    hδc.2.2 _ hmapmem hEXTmem
  have hsuppδc : ∀ x ∈ Δ.leastConeOf c (ConeComplex.faceExtend h v'),
      ∀ r : K.rays c, r.1 ∉ K.rays d → x r = 0 := by
    intro x hx r hr
    obtain ⟨y, -, hxy⟩ := (PointedCone.mem_map).1 (hδcle hx)
    rw [← hxy, ConeComplex.faceExtend_apply, dif_neg hr]
  have hrestr_mem : (Δ.leastConeOf c (ConeComplex.faceExtend h v')).map
      (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) ∈ (Δ.fan d).cones := by
    rw [Δ.face_compat c d h hface]
    exact Set.mem_image_of_mem _ ⟨hδc.1, hsuppδc⟩
  have hv'mem : v' ∈ (Δ.leastConeOf c (ConeComplex.faceExtend h v')).map
      (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) :=
    (PointedCone.mem_map).2 ⟨ConeComplex.faceExtend h v', hδc.2.1,
      ConeComplex.funLeft_faceExtend h v'⟩
  have hδdle : Δ.leastConeOf d v' ≤ (Δ.leastConeOf c (ConeComplex.faceExtend h v')).map
      (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) :=
    hδd.2.2 _ hrestr_mem hv'mem
  have hmaple : (Δ.leastConeOf d v').map (ConeComplex.faceExtend h) ≤
      Δ.leastConeOf c (ConeComplex.faceExtend h v') := by
    calc (Δ.leastConeOf d v').map (ConeComplex.faceExtend h)
        ≤ ((Δ.leastConeOf c (ConeComplex.faceExtend h v')).map
          (LinearMap.funLeft ℝ ℝ (Set.inclusion h))).map
          (ConeComplex.faceExtend h) := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := (PointedCone.mem_map).1 hx
          exact (PointedCone.mem_map).2 ⟨_, hδdle hy, rfl⟩
      _ = Δ.leastConeOf c (ConeComplex.faceExtend h v') :=
          ConeComplex.map_faceExtend_restrict h hsuppδc
  exact le_antisymm hδcle hmaple

/-- A face relation held in a common larger cell passes to a cell whose rays contain
the smaller cell's rays. -/
theorem PreConeComplex.faceLE_of_common {K : ConeComplex.{u}} {a b d : K.Cell}
    (hab : K.faceLE a b) (hdb : K.faceLE d b) (hsub : K.rays a ⊆ K.rays d) :
    K.faceLE a d := by
  obtain ⟨-, -, -, htrans, -, hmono, hex, -⟩ := PreConeComplex.isRegular_iff.1 K.isRegular
  obtain ⟨a', ⟨ha'face, ha'rays⟩, huniq⟩ := hex d (K.rays a) hsub
  have h2 := hex b (K.rays a) (hsub.trans (hmono _ _ hdb))
  have haa : a' = a := h2.unique ⟨htrans _ _ _ ha'face hdb, ha'rays⟩ ⟨hab, rfl⟩
  rw [haa] at ha'face
  exact ha'face

/-- A nonzero toric cone has a ray. -/
theorem exists_toricRay_of_ne_bot {N V : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} {σ : PointedCone ℝ V}
    (hi : TauCeti.Toric.IsIntegralLattice i) (hσ : TauCeti.Toric.IsToricCone i σ)
    (h : σ ≠ ⊥) : Nonempty (ToricRay σ) := by
  by_contra hcon
  haveI : IsEmpty (ToricRay σ) := ⟨fun ρ => hcon ⟨ρ⟩⟩
  apply h
  rw [← hσ.hull_primitiveGenerator hi]
  have hrange : Set.range (primitiveGenerator hi hσ) = ∅ :=
    Set.range_eq_empty _
  rw [hrange, Set.image_empty]
  exact le_antisymm (Submodule.span_le.2 (Set.empty_subset _)) bot_le

/-- Two rays of a toric cone with the same underlying cone are equal. -/
theorem toricRay_eq_of_toPointedCone_eq {N V : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} {σ : PointedCone ℝ V}
    (hσ : TauCeti.Toric.IsToricCone i σ) {ρ₁ ρ₂ : ToricRay σ}
    (h : ρ₁.toPointedCone = ρ₂.toPointedCone) : ρ₁ = ρ₂ :=
  ToricRay.eq_of_toPointedCone_le hσ.salient (le_of_eq h)

/-- The ray of a mapped cone corresponding to a ray under an injective linear map. -/
noncomputable def mapRayOfInjective {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] {ι : V →ₗ[ℝ] V'} (hι : Function.Injective ι)
    {σ : PointedCone ℝ V} (ρ : ToricRay σ) : ToricRay (σ.map ι) :=
  ⟨⟨ρ.toPointedCone.map ι, PointedCone.IsFaceOf.map ι hι ρ.val.isFaceOf⟩, by
    have hgoal : (Submodule.span ℝ ((ρ.toPointedCone.map ι : PointedCone ℝ V') : Set V')) =
        (Submodule.span ℝ (ρ.toPointedCone : Set V)).map ι := by
      rw [Submodule.map_span]
      congr 1
    have h2 := (Submodule.equivMapOfInjective ι hι
      (Submodule.span ℝ (ρ.toPointedCone : Set V))).finrank_eq
    rw [hgoal]
    exact h2.symm.trans ρ.2⟩

/-- The underlying cone of a transported ray. -/
theorem mapRayOfInjective_toPointedCone {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] {ι : V →ₗ[ℝ] V'} (hι : Function.Injective ι)
    {σ : PointedCone ℝ V} (ρ : ToricRay σ) :
    (mapRayOfInjective hι ρ).toPointedCone = ρ.toPointedCone.map ι := by
  unfold mapRayOfInjective
  rfl

/-- Transport of rays along an injective linear map is bijective. -/
theorem mapRayOfInjective_bijective {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] {ι : V →ₗ[ℝ] V'} (hι : Function.Injective ι)
    {σ : PointedCone ℝ V} (hsal : (σ : ConvexCone ℝ V).Salient)
    (hsalmap : ((σ.map ι) : ConvexCone ℝ V').Salient) :
    Function.Bijective (mapRayOfInjective hι : ToricRay σ → ToricRay (σ.map ι)) := by
  have hle_of_map_eq : ∀ {a b : PointedCone ℝ V}, a.map ι = b.map ι → a ≤ b := by
    intro a b hab x hx
    obtain ⟨y, hy, hyy⟩ := (PointedCone.mem_map).1 (hab ▸
      (PointedCone.mem_map).2 ⟨x, hx, rfl⟩)
    have hyx : y = x := hι hyy
    subst hyx
    exact hy
  constructor
  · intro ρ₁ ρ₂ hh
    apply ToricRay.eq_of_toPointedCone_le hsal
    have hcc := congrArg ToricRay.toPointedCone hh
    rw [mapRayOfInjective_toPointedCone, mapRayOfInjective_toPointedCone] at hcc
    exact hle_of_map_eq hcc
  · intro ρ''
    set F := ρ''.toPointedCone with hFdef
    have hFle : F ≤ σ.map ι := ρ''.val.isFaceOf.le
    set F' := F.comap ι with hF'def
    have hmemF' : ∀ y : V, y ∈ F' ↔ ι y ∈ F := fun y => PointedCone.mem_comap
    have hmapF' : F'.map ι = F := by
      apply le_antisymm
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := (PointedCone.mem_map).1 hx
        exact (hmemF' y).1 hy
      · intro x hx
        obtain ⟨y, hy, hyy⟩ := (PointedCone.mem_map).1 (hFle hx)
        exact (PointedCone.mem_map).2 ⟨y, (hmemF' y).2 (hyy.symm ▸ hx), hyy⟩
    have hF'le : F' ≤ σ := by
      intro y hy
      obtain ⟨z, hz, hzy⟩ := (PointedCone.mem_map).1 (hFle ((hmemF' y).1 hy))
      have hzy' : z = y := hι hzy
      subst hzy'
      exact hz
    have hF'face : F'.IsFaceOf σ := by
      refine ⟨hF'le, ?_⟩
      intro x y a hx hy ha hxy
      rw [hmemF' x]
      have hιx : ι x ∈ σ.map ι := (PointedCone.mem_map).2 ⟨x, hx, rfl⟩
      have hιy : ι y ∈ σ.map ι := (PointedCone.mem_map).2 ⟨y, hy, rfl⟩
      have hsum : a • ι x + ι y ∈ F := by
        have h1 : ι (a • x + y) ∈ F := (hmemF' _).1 hxy
        rwa [map_add, map_smul] at h1
      exact ρ''.val.isFaceOf.mem_of_smul_add_mem hιx hιy ha hsum
    have hfin : Module.finrank ℝ (Submodule.span ℝ (F' : Set V)) = 1 := by
      have hgoal : (Submodule.span ℝ (F' : Set V)).map ι =
          Submodule.span ℝ ((F'.map ι : PointedCone ℝ V') : Set V') := by
        rw [Submodule.map_span]
        congr 1
      have h2 := (Submodule.equivMapOfInjective ι hι
        (Submodule.span ℝ (F' : Set V))).finrank_eq
      rw [hgoal, hmapF'] at h2
      exact h2.trans ρ''.2
    refine ⟨⟨⟨F', hF'face⟩, hfin⟩, ?_⟩
    apply ToricRay.eq_of_toPointedCone_le hsalmap
    apply le_of_eq
    rw [mapRayOfInjective_toPointedCone]
    exact hmapF'

/-- Extension by zero is injective. -/
theorem ConeComplex.faceExtend_injective {K : ConeComplex.{u}} {d c : K.Cell}
    (h : K.rays d ⊆ K.rays c) : Function.Injective (ConeComplex.faceExtend h) :=
  Function.LeftInverse.injective (fun w => ConeComplex.funLeft_faceExtend h w)

/-- Restriction after extension by zero is restriction to the smaller cell. -/
theorem ConeComplex.funLeft_faceExtend_comp {K : ConeComplex.{u}} {c₀ d c : K.Cell}
    (hcd : K.rays c₀ ⊆ K.rays c) (hdd : K.rays c₀ ⊆ K.rays d)
    (hdc : K.rays d ⊆ K.rays c) (w : K.rays d → ℝ) :
    LinearMap.funLeft ℝ ℝ (Set.inclusion hcd) (ConeComplex.faceExtend hdc w) =
      LinearMap.funLeft ℝ ℝ (Set.inclusion hdd) w := by
  funext ⟨r, hr⟩
  simp [LinearMap.funLeft_apply, ConeComplex.faceExtend_apply, hdd hr]

/-- Primitive generators transport along extension by zero. -/
theorem ConeComplex.Subdivision.primitiveGenerator_faceExtend {K : ConeComplex.{u}}
    {Δ : K.Subdivision} {d c : K.Cell} (h : K.rays d ⊆ K.rays c) (hface : K.faceLE d c)
    {δ' : PointedCone ℝ (K.rays d → ℝ)} (hδ' : δ' ∈ (Δ.fan d).cones) (ρ' : ToricRay δ') :
    (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
      ((Δ.fan c).isToricCone (Δ.map_faceExtend_mem_fan h hface hδ'))
      (mapRayOfInjective (ConeComplex.faceExtend_injective h) ρ')) =
    ConeComplex.faceExtend h ((K.cellLattice d)
      (primitiveGenerator (Δ.fan d).lattice ((Δ.fan d).isToricCone hδ') ρ')) := by
  have hinj := ConeComplex.faceExtend_injective h
  have hcast : ∀ n : K.rays d → ℤ, (K.cellLattice c) (ConeComplex.faceExtendInt h n) =
      ConeComplex.faceExtend h ((K.cellLattice d) n) := by
    intro n
    funext r
    by_cases hr : r.1 ∈ K.rays d <;>
      simp [ConeComplex.faceExtendInt_apply, ConeComplex.faceExtend_apply, hr,
        ConeComplex.cellLattice]
  have hprim : IsPrimitiveGenerator (K.cellLattice c) (mapRayOfInjective hinj ρ')
      (ConeComplex.faceExtendInt h
        (primitiveGenerator (Δ.fan d).lattice ((Δ.fan d).isToricCone hδ') ρ')) := by
    rw [isPrimitiveGenerator_iff]
    constructor
    · show (K.cellLattice c) (ConeComplex.faceExtendInt h
          (primitiveGenerator (Δ.fan d).lattice ((Δ.fan d).isToricCone hδ') ρ')) ∈
        (mapRayOfInjective hinj ρ').toPointedCone
      rw [hcast, mapRayOfInjective_toPointedCone]
      exact (PointedCone.mem_map).2 ⟨_, primitiveGenerator_mem _ _ ρ', rfl⟩
    · obtain ⟨f, hf⟩ := TauCeti.isPrimitive_def.1
        (primitiveGenerator_isPrimitive (Δ.fan d).lattice ((Δ.fan d).isToricCone hδ') ρ')
      refine TauCeti.isPrimitive_def.2 ⟨f.comp (LinearMap.funLeft ℤ ℤ (Set.inclusion h)), ?_⟩
      have hrestr : LinearMap.funLeft ℤ ℤ (Set.inclusion h)
          (ConeComplex.faceExtendInt h
            (primitiveGenerator (Δ.fan d).lattice ((Δ.fan d).isToricCone hδ') ρ')) =
          primitiveGenerator (Δ.fan d).lattice ((Δ.fan d).isToricCone hδ') ρ' := by
        funext ⟨r, hr⟩
        simp [LinearMap.funLeft_apply, ConeComplex.faceExtendInt_apply, hr]
      rw [LinearMap.comp_apply, hrestr]
      exact hf
  have heq := hprim.eq_primitiveGenerator (Δ.fan c).lattice
    ((Δ.fan c).isToricCone (Δ.map_faceExtend_mem_fan h hface hδ'))
  rw [← heq, hcast]

/-- Coefficients in a transported cone agree with coefficients in the original cone. -/
theorem ConeComplex.Subdivision.starCoeff_faceExtend {K : ConeComplex.{u}}
    {Δ : K.Subdivision} (hΔ : ∀ c, (Δ.fan c).IsRegular) {d c : K.Cell}
    (h : K.rays d ⊆ K.rays c) (hface : K.faceLE d c)
    {δ' : PointedCone ℝ (K.rays d → ℝ)} (hδ' : δ' ∈ (Δ.fan d).cones)
    [Fintype (ToricRay δ')] [Fintype (ToricRay (δ'.map (ConeComplex.faceExtend h)))]
    {v' : K.rays d → ℝ} (hv' : v' ∈ δ') (ρ' : ToricRay δ') :
    Δ.starCoeff hΔ c (δ'.map (ConeComplex.faceExtend h))
        (Δ.map_faceExtend_mem_fan h hface hδ')
        (mapRayOfInjective (ConeComplex.faceExtend_injective h) ρ')
        (ConeComplex.faceExtend h v') =
      Δ.starCoeff hΔ d δ' hδ' ρ' v' := by
  classical
  have hinj := ConeComplex.faceExtend_injective h
  have hmemc := Δ.map_faceExtend_mem_fan h hface hδ'
  have hsalδ' : ((δ' : ConvexCone ℝ (K.rays d → ℝ))).Salient :=
    ((Δ.fan d).isToricCone hδ').salient
  have hsalmap : (((δ'.map (ConeComplex.faceExtend h)) :
      ConvexCone ℝ (K.rays c → ℝ))).Salient :=
    ((Δ.fan c).isToricCone hmemc).salient
  have hinjmap := (mapRayOfInjective_bijective hinj hsalδ' hsalmap).1
  have hv'c : ConeComplex.faceExtend h v' ∈ δ'.map (ConeComplex.faceExtend h) :=
    (PointedCone.mem_map).2 ⟨v', hv', rfl⟩
  have hspecd := Δ.starCoeff_spec hΔ d δ' hδ' hv'
  have hspecc := Δ.starCoeff_spec hΔ c _ hmemc hv'c
  set coeff₁ : ToricRay (δ'.map (ConeComplex.faceExtend h)) → ℝ := fun ρ =>
    if hρ : ∃ ρ', mapRayOfInjective hinj ρ' = ρ then
      Δ.starCoeff hΔ d δ' hδ' (Classical.choose hρ) v'
    else 0 with hcoeff₁
  have hcoeff₁map : ∀ ρ', coeff₁ (mapRayOfInjective hinj ρ') =
      Δ.starCoeff hΔ d δ' hδ' ρ' v' := by
    intro ρ'
    rw [hcoeff₁]
    simp only [dif_pos (⟨ρ', rfl⟩ : ∃ ρ'', mapRayOfInjective hinj ρ'' =
      mapRayOfInjective hinj ρ')]
    rw [hinjmap (Classical.choose_spec (⟨ρ', rfl⟩ : ∃ ρ'', mapRayOfInjective hinj ρ'' =
      mapRayOfInjective hinj ρ'))]
  have hsum₁ : ∑ ρ, coeff₁ ρ • (K.cellLattice c)
        (primitiveGenerator (Δ.fan c).lattice
          ((TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) _ hmemc).toIsToricCone) ρ) =
      ConeComplex.faceExtend h v' := by
    calc ∑ ρ, coeff₁ ρ • (K.cellLattice c)
          (primitiveGenerator (Δ.fan c).lattice
            ((TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) _ hmemc).toIsToricCone) ρ)
        = ∑ ρ ∈ Finset.univ.image (mapRayOfInjective hinj), coeff₁ ρ • (K.cellLattice c)
          (primitiveGenerator (Δ.fan c).lattice
            ((TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) _ hmemc).toIsToricCone) ρ) := by
          apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          intro ρ _ hρ
          have h0 : coeff₁ ρ = 0 := by
            rw [hcoeff₁]
            apply dif_neg
            rintro ⟨ρ', hρ'⟩
            apply hρ
            exact Finset.mem_image.2 ⟨ρ', Finset.mem_univ _, hρ'⟩
          rw [h0, zero_smul]
      _ = ∑ ρ' : ToricRay δ', coeff₁ (mapRayOfInjective hinj ρ') • (K.cellLattice c)
          (primitiveGenerator (Δ.fan c).lattice
            ((TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) _ hmemc).toIsToricCone)
            (mapRayOfInjective hinj ρ')) :=
          Finset.sum_image (fun ρ' _ ρ'' _ hh => hinjmap hh)
      _ = ∑ ρ' : ToricRay δ', Δ.starCoeff hΔ d δ' hδ' ρ' v' • (K.cellLattice c)
          (primitiveGenerator (Δ.fan c).lattice
            ((TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) _ hmemc).toIsToricCone)
            (mapRayOfInjective hinj ρ')) :=
          Finset.sum_congr rfl fun ρ' _ => by rw [hcoeff₁map ρ']
      _ = ∑ ρ' : ToricRay δ', Δ.starCoeff hΔ d δ' hδ' ρ' v' •
          ConeComplex.faceExtend h ((K.cellLattice d)
            (primitiveGenerator (Δ.fan d).lattice ((Δ.fan d).isToricCone hδ') ρ')) :=
          Finset.sum_congr rfl fun ρ' _ =>
            congrArg _ (Δ.primitiveGenerator_faceExtend h hface hδ' ρ')
      _ = ConeComplex.faceExtend h (∑ ρ', Δ.starCoeff hΔ d δ' hδ' ρ' v' •
          (K.cellLattice d)
            (primitiveGenerator (Δ.fan d).lattice ((Δ.fan d).isToricCone hδ') ρ')) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun ρ' _ => (map_smul _ _ _).symm
      _ = ConeComplex.faceExtend h v' := congrArg _ hspecd.2
  have hlin := (TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) _ hmemc).linearIndependent_primitiveGenerator
    (Δ.fan c).lattice
  have heq := Fintype.linearIndependent_iffₛ.1 hlin _ _ (hspecc.2.trans hsum₁.symm)
    (mapRayOfInjective hinj ρ')
  rw [heq, hcoeff₁map ρ']

/-- A star copy transports to a larger cell by extension by zero. -/
theorem ConeComplex.Subdivision.IsStarCopy.map_faceExtend {K : ConeComplex.{u}}
    {Δ : K.Subdivision} {c₀ : K.Cell} {τ : PointedCone ℝ (K.rays c₀ → ℝ)}
    {d c : K.Cell} (h : K.rays d ⊆ K.rays c) (hface : K.faceLE d c)
    {σ' : PointedCone ℝ (K.rays d → ℝ)} (hσ' : Δ.IsStarCopy c₀ τ d σ') :
    Δ.IsStarCopy c₀ τ c (σ'.map (ConeComplex.faceExtend h)) := by
  obtain ⟨hσ'mem, hσ'supp, hh, hhmap⟩ := hσ'
  refine ⟨Δ.map_faceExtend_mem_fan h hface hσ'mem, ?_, hh.trans h, ?_⟩
  · intro x hx r hr
    obtain ⟨y, hy, rfl⟩ := (PointedCone.mem_map).1 hx
    by_cases hrd : r.1 ∈ K.rays d
    · rw [ConeComplex.faceExtend_apply, dif_pos hrd]
      exact hσ'supp y hy ⟨r.1, hrd⟩ hr
    · rw [ConeComplex.faceExtend_apply, dif_neg hrd]
  · rw [PointedCone.map_map]
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, hxy⟩ := (PointedCone.mem_map).1 hy
      have hcomp : ((LinearMap.funLeft ℝ ℝ (Set.inclusion (hh.trans h))).comp
          (ConeComplex.faceExtend h)) x =
          LinearMap.funLeft ℝ ℝ (Set.inclusion hh) x :=
        ConeComplex.funLeft_faceExtend_comp (hh.trans h) hh h x
      have hmem1 : LinearMap.funLeft ℝ ℝ (Set.inclusion hh) x ∈
          σ'.map (LinearMap.funLeft ℝ ℝ (Set.inclusion hh)) :=
        (PointedCone.mem_map).2 ⟨x, hx, rfl⟩
      rw [hhmap] at hmem1
      rw [← hxy, hcomp]
      exact hmem1
    · intro hy
      rw [← hhmap] at hy
      obtain ⟨x, hx, hxy⟩ := (PointedCone.mem_map).1 hy
      have hcomp : ((LinearMap.funLeft ℝ ℝ (Set.inclusion (hh.trans h))).comp
          (ConeComplex.faceExtend h)) x =
          LinearMap.funLeft ℝ ℝ (Set.inclusion hh) x :=
        ConeComplex.funLeft_faceExtend_comp (hh.trans h) hh h x
      exact (PointedCone.mem_map).2 ⟨x, hx, by rw [hcomp, hxy]⟩

/-- A cell is starred when it is a face successor of `c₀` and its fan contains a copy
of `τ`. -/
def ConeComplex.Subdivision.IsStarCopyCell {K : ConeComplex.{u}} (Δ : K.Subdivision)
    (c₀ : K.Cell) (τ : PointedCone ℝ (K.rays c₀ → ℝ)) (c : K.Cell) : Prop :=
  K.faceLE c₀ c ∧ ∃ σ, Δ.IsStarCopy c₀ τ c σ

/-- The copy of `τ` in a starred cell, chosen once and for all. -/
noncomputable def ConeComplex.Subdivision.starCopyCone {K : ConeComplex.{u}}
    {Δ : K.Subdivision} {c₀ : K.Cell} {τ : PointedCone ℝ (K.rays c₀ → ℝ)} {c : K.Cell}
    (h : Δ.IsStarCopyCell c₀ τ c) : PointedCone ℝ (K.rays c → ℝ) :=
  Classical.choose h.2

/-- The chosen copy is a copy. -/
theorem ConeComplex.Subdivision.starCopyCone_isStarCopy {K : ConeComplex.{u}}
    {Δ : K.Subdivision} {c₀ : K.Cell} {τ : PointedCone ℝ (K.rays c₀ → ℝ)} {c : K.Cell}
    (h : Δ.IsStarCopyCell c₀ τ c) : Δ.IsStarCopy c₀ τ c (Δ.starCopyCone h) :=
  Classical.choose_spec h.2

/-- The chosen copy lies in the cell fan. -/
theorem ConeComplex.Subdivision.starCopyCone_mem {K : ConeComplex.{u}}
    {Δ : K.Subdivision} {c₀ : K.Cell} {τ : PointedCone ℝ (K.rays c₀ → ℝ)} {c : K.Cell}
    (h : Δ.IsStarCopyCell c₀ τ c) : Δ.starCopyCone h ∈ (Δ.fan c).cones := by
  obtain ⟨hmem, -, -⟩ := Δ.starCopyCone_isStarCopy h
  exact hmem

/-- The chosen copy of a nonzero cone is nonzero. -/
theorem ConeComplex.Subdivision.starCopyCone_ne_bot {K : ConeComplex.{u}}
    {Δ : K.Subdivision} {c₀ : K.Cell} {τ : PointedCone ℝ (K.rays c₀ → ℝ)}
    (hτne : τ ≠ ⊥) {c : K.Cell} (h : Δ.IsStarCopyCell c₀ τ c) :
    Δ.starCopyCone h ≠ ⊥ := by
  obtain ⟨-, -, hh, hhmap⟩ := Δ.starCopyCone_isStarCopy h
  intro hbot
  apply hτne
  rw [← hhmap, hbot]
  exact Submodule.map_bot _

/-- Copies in face-related starred cells correspond under extension by zero. -/
theorem ConeComplex.Subdivision.starCopyCone_map_faceExtend {K : ConeComplex.{u}}
    {Δ : K.Subdivision} {c₀ : K.Cell} {τ : PointedCone ℝ (K.rays c₀ → ℝ)}
    {d c : K.Cell} (h : K.rays d ⊆ K.rays c) (hface : K.faceLE d c)
    (hd : Δ.IsStarCopyCell c₀ τ d) (hc : Δ.IsStarCopyCell c₀ τ c) :
    Δ.starCopyCone hc =
      (Δ.starCopyCone hd).map (ConeComplex.faceExtend h) :=
  (Δ.starCopyCone_isStarCopy hc).unique
    (ConeComplex.Subdivision.IsStarCopy.map_faceExtend h hface
      (Δ.starCopyCone_isStarCopy hd))

/-- The star hat function: the minimum coefficient along the starred cone, computed in
the least cone containing the point, and zero off the cones containing the star copy. -/
noncomputable def ConeComplex.Subdivision.starHat {K : ConeComplex.{u}}
    {Δ : K.Subdivision} (hΔ : ∀ c, (Δ.fan c).IsRegular)
    (c₀ : K.Cell) (τ : PointedCone ℝ (K.rays c₀ → ℝ)) (hτne : τ ≠ ⊥)
    (c : K.Cell) (v : K.rays c → ℝ) : ℝ := by
  classical
  exact if hcell : Δ.IsStarCopyCell c₀ τ c then
    if hv : v ∈ (Δ.fan c).support then
      if hle : Δ.starCopyCone hcell ≤ Δ.leastConeOf c v then
        letI : Finite (ToricRay (Δ.starCopyCone hcell)) :=
          ToricRay.finite_of_fg
            ((Δ.fan c).isToricCone (Δ.starCopyCone_isStarCopy hcell).1).fg
        letI : Fintype (ToricRay (Δ.starCopyCone hcell)) := Fintype.ofFinite _
        letI : Finite (ToricRay (Δ.leastConeOf c v)) :=
          ToricRay.finite_of_fg
            ((Δ.fan c).isToricCone (Δ.leastConeOf_spec c hv).1).fg
        letI : Fintype (ToricRay (Δ.leastConeOf c v)) := Fintype.ofFinite _
        Finset.min' (Finset.univ.image fun ρ =>
          Δ.starCoeff hΔ c (Δ.leastConeOf c v) (Δ.leastConeOf_spec c hv).1
            (ToricRay.faceEmbedding ((Δ.fan c).isFaceOf_of_le
              (Δ.leastConeOf_spec c hv).1 (Δ.starCopyCone_isStarCopy hcell).1 hle) ρ) v)
          (by
            obtain ⟨ρ₀⟩ := exists_toricRay_of_ne_bot (Δ.fan c).lattice
              ((Δ.fan c).isToricCone (Δ.starCopyCone_isStarCopy hcell).1)
              (Δ.starCopyCone_ne_bot hτne hcell)
            exact ⟨_, Finset.mem_image.2 ⟨ρ₀, Finset.mem_univ ρ₀, rfl⟩⟩)
      else 0
    else 0
  else 0

/-- The star hat function vanishes in unstarred cells. -/
theorem ConeComplex.Subdivision.starHat_of_not_isStarCopyCell {K : ConeComplex.{u}}
    {Δ : K.Subdivision} (hΔ : ∀ c, (Δ.fan c).IsRegular)
    {c₀ : K.Cell} {τ : PointedCone ℝ (K.rays c₀ → ℝ)} (hτne : τ ≠ ⊥) {c : K.Cell}
    (hnot : ¬ Δ.IsStarCopyCell c₀ τ c) (v : K.rays c → ℝ) :
    Δ.starHat hΔ c₀ τ hτne c v = 0 := by
  unfold ConeComplex.Subdivision.starHat
  rw [dif_neg hnot]

/-- The star hat function vanishes when the least cone misses the star copy. -/
theorem ConeComplex.Subdivision.starHat_of_not_le {K : ConeComplex.{u}}
    {Δ : K.Subdivision} (hΔ : ∀ c, (Δ.fan c).IsRegular)
    {c₀ : K.Cell} {τ : PointedCone ℝ (K.rays c₀ → ℝ)} (hτne : τ ≠ ⊥) {c : K.Cell}
    (hcell : Δ.IsStarCopyCell c₀ τ c) {v : K.rays c → ℝ}
    (hv : v ∈ (Δ.fan c).support)
    (hle : ¬ Δ.starCopyCone hcell ≤ Δ.leastConeOf c v) :
    Δ.starHat hΔ c₀ τ hτne c v = 0 := by
  unfold ConeComplex.Subdivision.starHat
  rw [dif_pos hcell, dif_pos hv, dif_neg hle]

/-- The star hat function is at most each coefficient along the star copy. -/
theorem ConeComplex.Subdivision.starHat_le_starCoeff {K : ConeComplex.{u}}
    {Δ : K.Subdivision} (hΔ : ∀ c, (Δ.fan c).IsRegular)
    {c₀ : K.Cell} {τ : PointedCone ℝ (K.rays c₀ → ℝ)} (hτne : τ ≠ ⊥) {c : K.Cell}
    (hcell : Δ.IsStarCopyCell c₀ τ c) {v : K.rays c → ℝ}
    (hv : v ∈ (Δ.fan c).support) (hle : Δ.starCopyCone hcell ≤ Δ.leastConeOf c v)
    (ρ : ToricRay (Δ.starCopyCone hcell)) :
    Δ.starHat hΔ c₀ τ hτne c v ≤
      @ConeComplex.Subdivision.starCoeff _ _ hΔ c (Δ.leastConeOf c v)
        (Δ.leastConeOf_spec c hv).1
        (@Fintype.ofFinite _
          (ToricRay.finite_of_fg ((Δ.fan c).isToricCone (Δ.leastConeOf_spec c hv).1).fg))
        (ToricRay.faceEmbedding ((Δ.fan c).isFaceOf_of_le
          (Δ.leastConeOf_spec c hv).1 (Δ.starCopyCone_mem hcell) hle) ρ) v := by
  classical
  unfold ConeComplex.Subdivision.starHat
  rw [dif_pos hcell, dif_pos hv, dif_pos hle]
  refine (Finset.min'_le ((@Finset.univ (ToricRay (Δ.starCopyCone hcell))
      (@Fintype.ofFinite _
        (ToricRay.finite_of_fg ((Δ.fan c).isToricCone (Δ.starCopyCone_mem hcell)).fg))).image
    (fun ρ => @ConeComplex.Subdivision.starCoeff _ _
      hΔ c (Δ.leastConeOf c v) (Δ.leastConeOf_spec c hv).1
      (@Fintype.ofFinite _
        (ToricRay.finite_of_fg ((Δ.fan c).isToricCone (Δ.leastConeOf_spec c hv).1).fg))
      (ToricRay.faceEmbedding ((Δ.fan c).isFaceOf_of_le
        (Δ.leastConeOf_spec c hv).1 (Δ.starCopyCone_mem hcell) hle) ρ) v)) _
    (Finset.mem_image.2 ⟨ρ, @Finset.mem_univ _ (@Fintype.ofFinite _
      (ToricRay.finite_of_fg ((Δ.fan c).isToricCone (Δ.starCopyCone_mem hcell)).fg)) ρ,
      rfl⟩)).trans_eq ?_
  congr 1 <;> exact Subsingleton.elim _ _

/-- The star hat function is attained at some coefficient along the star copy. -/
theorem ConeComplex.Subdivision.starHat_exists_starCoeff {K : ConeComplex.{u}}
    {Δ : K.Subdivision} (hΔ : ∀ c, (Δ.fan c).IsRegular)
    {c₀ : K.Cell} {τ : PointedCone ℝ (K.rays c₀ → ℝ)} (hτne : τ ≠ ⊥) {c : K.Cell}
    (hcell : Δ.IsStarCopyCell c₀ τ c) {v : K.rays c → ℝ}
    (hv : v ∈ (Δ.fan c).support) (hle : Δ.starCopyCone hcell ≤ Δ.leastConeOf c v) :
    ∃ ρ : ToricRay (Δ.starCopyCone hcell), Δ.starHat hΔ c₀ τ hτne c v =
      @ConeComplex.Subdivision.starCoeff _ _ hΔ c (Δ.leastConeOf c v)
        (Δ.leastConeOf_spec c hv).1
        (@Fintype.ofFinite _
          (ToricRay.finite_of_fg ((Δ.fan c).isToricCone (Δ.leastConeOf_spec c hv).1).fg))
        (ToricRay.faceEmbedding ((Δ.fan c).isFaceOf_of_le
          (Δ.leastConeOf_spec c hv).1 (Δ.starCopyCone_mem hcell) hle) ρ) v := by
  classical
  haveI : Finite (ToricRay (Δ.starCopyCone hcell)) :=
    ToricRay.finite_of_fg ((Δ.fan c).isToricCone (Δ.starCopyCone_mem hcell)).fg
  haveI : Fintype (ToricRay (Δ.starCopyCone hcell)) := Fintype.ofFinite _
  unfold ConeComplex.Subdivision.starHat
  rw [dif_pos hcell, dif_pos hv, dif_pos hle]
  have hy := Finset.min'_mem (s := Finset.univ.image
    (fun ρ => @ConeComplex.Subdivision.starCoeff _ _ hΔ c (Δ.leastConeOf c v)
      (Δ.leastConeOf_spec c hv).1
      (@Fintype.ofFinite _
        (ToricRay.finite_of_fg ((Δ.fan c).isToricCone (Δ.leastConeOf_spec c hv).1).fg))
      (ToricRay.faceEmbedding ((Δ.fan c).isFaceOf_of_le
        (Δ.leastConeOf_spec c hv).1 (Δ.starCopyCone_mem hcell) hle) ρ) v))
    (by
      obtain ⟨ρ₀⟩ := exists_toricRay_of_ne_bot (Δ.fan c).lattice
        ((Δ.fan c).isToricCone (Δ.starCopyCone_mem hcell))
        (Δ.starCopyCone_ne_bot hτne hcell)
      exact ⟨_, Finset.mem_image.2 ⟨ρ₀, Finset.mem_univ ρ₀, rfl⟩⟩)
  obtain ⟨ρ, -, hρ⟩ := Finset.mem_image.1 hy
  refine ⟨ρ, ?_⟩
  convert hρ.symm using 2 <;> ext y <;>
    simp only [Finset.mem_image, Finset.mem_univ, true_and] <;>
    constructor <;> rintro ⟨ρ', rfl⟩ <;>
    exact ⟨ρ', by congr 1 <;> exact Subsingleton.elim _ _⟩

/-- The star hat function is nonnegative on the support. -/
theorem ConeComplex.Subdivision.starHat_nonneg {K : ConeComplex.{u}}
    {Δ : K.Subdivision} (hΔ : ∀ c, (Δ.fan c).IsRegular)
    {c₀ : K.Cell} {τ : PointedCone ℝ (K.rays c₀ → ℝ)} (hτne : τ ≠ ⊥) {c : K.Cell}
    {v : K.rays c → ℝ}
    (hv : v ∈ (Δ.fan c).support) : 0 ≤ Δ.starHat hΔ c₀ τ hτne c v := by
  unfold ConeComplex.Subdivision.starHat
  by_cases hcell : Δ.IsStarCopyCell c₀ τ c
  · rw [dif_pos hcell, dif_pos hv]
    by_cases hle : Δ.starCopyCone hcell ≤ Δ.leastConeOf c v
    · rw [dif_pos hle]
      haveI : Finite (ToricRay (Δ.leastConeOf c v)) :=
        ToricRay.finite_of_fg ((Δ.fan c).isToricCone (Δ.leastConeOf_spec c hv).1).fg
      haveI : Fintype (ToricRay (Δ.leastConeOf c v)) := Fintype.ofFinite _
      apply Finset.le_min'
      intro y hy
      obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.1 hy
      exact ((Δ.starCoeff_spec hΔ c _ (Δ.leastConeOf_spec c hv).1
        (Δ.leastConeOf_spec c hv).2.1).1 _).trans_eq (by
        congr 1
        exact Subsingleton.elim _ _)
    · rw [dif_neg hle]
  · rw [dif_neg hcell]

/-- The star hat function is compatible with face restriction. -/
theorem ConeComplex.Subdivision.starHat_face {K : ConeComplex.{u}}
    {Δ : K.Subdivision} (hΔ : ∀ c, (Δ.fan c).IsRegular)
    {c₀ : K.Cell} {τ : PointedCone ℝ (K.rays c₀ → ℝ)} (hτne : τ ≠ ⊥)
    (hτpos : ∃ v ∈ τ, ∀ r, 0 < v r)
    {d c : K.Cell} (h : K.rays d ⊆ K.rays c) (hface : K.faceLE d c)
    {v : K.rays c → ℝ} (hv0 : ∀ r, 0 ≤ v r)
    (hsupp : ∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0) :
    Δ.starHat hΔ c₀ τ hτne c v =
      Δ.starHat hΔ c₀ τ hτne d (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v) := by
  classical
  obtain ⟨-, -, -, htransK, -, hmonoK, -, -⟩ := PreConeComplex.isRegular_iff.1 K.isRegular
  have hv0' : ∀ r : K.rays d, 0 ≤ (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v) r := by
    intro r
    rw [LinearMap.funLeft_apply]
    exact hv0 _
  have hvsupp : v ∈ (Δ.fan c).support := by
    rw [Δ.support_eq c]
    exact (PointedCone.mem_positive ℝ (K.rays c → ℝ)).mpr (Pi.le_def.mpr hv0)
  have hv'supp : (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v) ∈ (Δ.fan d).support := by
    rw [Δ.support_eq d]
    exact (PointedCone.mem_positive ℝ (K.rays d → ℝ)).mpr (Pi.le_def.mpr hv0')
  have hvEXT : ConeComplex.faceExtend h (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v) = v :=
    ConeComplex.faceExtend_funLeft h hsupp
  have hδeq : Δ.leastConeOf c v =
      (Δ.leastConeOf d (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v)).map
        (ConeComplex.faceExtend h) := by
    have h1 := Δ.leastConeOf_faceExtend h hface hv'supp
    rwa [hvEXT] at h1
  by_cases hc : Δ.IsStarCopyCell c₀ τ c
  · by_cases hd : Δ.IsStarCopyCell c₀ τ d
    · have hστeq : Δ.starCopyCone hc =
          (Δ.starCopyCone hd).map (ConeComplex.faceExtend h) :=
        Δ.starCopyCone_map_faceExtend h hface hd hc
      have hle_iff : Δ.starCopyCone hc ≤ Δ.leastConeOf c v ↔
          Δ.starCopyCone hd ≤ Δ.leastConeOf d (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v) := by
        rw [hστeq, hδeq]
        constructor
        · intro hle2 x hx
          obtain ⟨y, hy, hyy⟩ := (PointedCone.mem_map).1
            (hle2 ((PointedCone.mem_map).2 ⟨x, hx, rfl⟩))
          have hyx : y = x := ConeComplex.faceExtend_injective h hyy
          subst hyx
          exact hy
        · intro hle2 x hx
          obtain ⟨y, hy, rfl⟩ := (PointedCone.mem_map).1 hx
          exact (PointedCone.mem_map).2 ⟨y, hle2 hy, rfl⟩
      by_cases hle : Δ.starCopyCone hd ≤
          Δ.leastConeOf d (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v)
      · have hlec : Δ.starCopyCone hc ≤ Δ.leastConeOf c v := hle_iff.mpr hle
        have hcastTPC : ∀ {σ₁ σ₂ : PointedCone ℝ (K.rays c → ℝ)} (hh : σ₁ = σ₂)
            (x : ToricRay σ₁), (hh ▸ x).toPointedCone = x.toPointedCone := by
          intro σ₁ σ₂ hh x
          cases hh
          rfl
        have hcastCoeff : ∀ {δ₁ δ₂ : PointedCone ℝ (K.rays c → ℝ)} (hh : δ₁ = δ₂)
            (ρ : ToricRay δ₁) (hδ₁ : δ₁ ∈ (Δ.fan c).cones) (hδ₂ : δ₂ ∈ (Δ.fan c).cones)
            (z : K.rays c → ℝ),
            @ConeComplex.Subdivision.starCoeff _ _ hΔ c δ₂ hδ₂
                (@Fintype.ofFinite _
                  (ToricRay.finite_of_fg ((Δ.fan c).isToricCone hδ₂).fg)) (hh ▸ ρ) z =
              @ConeComplex.Subdivision.starCoeff _ _ hΔ c δ₁ hδ₁
                (@Fintype.ofFinite _
                  (ToricRay.finite_of_fg ((Δ.fan c).isToricCone hδ₁).fg)) ρ z := by
          intro δ₁ δ₂ hh ρ hδ₁ hδ₂ z
          cases hh
          rfl
        have hcoeff : ∀ ρd : ToricRay (Δ.starCopyCone hd),
            @ConeComplex.Subdivision.starCoeff _ _ hΔ c (Δ.leastConeOf c v) (Δ.leastConeOf_spec c hvsupp).1
                (@Fintype.ofFinite _
                  (ToricRay.finite_of_fg
                    ((Δ.fan c).isToricCone (Δ.leastConeOf_spec c hvsupp).1).fg))
                (ToricRay.faceEmbedding ((Δ.fan c).isFaceOf_of_le
                  (Δ.leastConeOf_spec c hvsupp).1 (Δ.starCopyCone_mem hc) hlec)
                  (hστeq.symm ▸ mapRayOfInjective (ConeComplex.faceExtend_injective h) ρd)) v =
              @ConeComplex.Subdivision.starCoeff _ _ hΔ d
                (Δ.leastConeOf d (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v))
                (Δ.leastConeOf_spec d hv'supp).1
                (@Fintype.ofFinite _
                  (ToricRay.finite_of_fg
                    ((Δ.fan d).isToricCone (Δ.leastConeOf_spec d hv'supp).1).fg))
                (ToricRay.faceEmbedding ((Δ.fan d).isFaceOf_of_le
                  (Δ.leastConeOf_spec d hv'supp).1 (Δ.starCopyCone_mem hd) hle) ρd)
                (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v) := by
          intro ρd
          have hray : ToricRay.faceEmbedding ((Δ.fan c).isFaceOf_of_le
                (Δ.leastConeOf_spec c hvsupp).1 (Δ.starCopyCone_mem hc) hlec)
                (hστeq.symm ▸ mapRayOfInjective (ConeComplex.faceExtend_injective h) ρd) =
              hδeq.symm ▸ mapRayOfInjective (ConeComplex.faceExtend_injective h)
                (ToricRay.faceEmbedding ((Δ.fan d).isFaceOf_of_le
                  (Δ.leastConeOf_spec d hv'supp).1 (Δ.starCopyCone_mem hd) hle) ρd) := by
            apply toricRay_eq_of_toPointedCone_eq
              ((Δ.fan c).isToricCone (Δ.leastConeOf_spec c hvsupp).1)
            rw [ToricRay.toPointedCone_faceEmbedding, hcastTPC,
              mapRayOfInjective_toPointedCone, hcastTPC,
              mapRayOfInjective_toPointedCone, ToricRay.toPointedCone_faceEmbedding]
          rw [hray, hcastCoeff hδeq.symm _
            (Δ.map_faceExtend_mem_fan h hface (Δ.leastConeOf_spec d hv'supp).1) _ v]
          have htrans := @ConeComplex.Subdivision.starCoeff_faceExtend _ _ hΔ _ _ h hface _
            (Δ.leastConeOf_spec d hv'supp).1
            (@Fintype.ofFinite _
              (ToricRay.finite_of_fg
                ((Δ.fan d).isToricCone (Δ.leastConeOf_spec d hv'supp).1).fg))
            (@Fintype.ofFinite _
              (ToricRay.finite_of_fg
                ((Δ.fan c).isToricCone
                  (Δ.map_faceExtend_mem_fan h hface (Δ.leastConeOf_spec d hv'supp).1)).fg))
            _ (Δ.leastConeOf_spec d hv'supp).2.1
            (ToricRay.faceEmbedding ((Δ.fan d).isFaceOf_of_le
              (Δ.leastConeOf_spec d hv'supp).1 (Δ.starCopyCone_mem hd) hle) ρd)
          rw [hvEXT] at htrans
          exact htrans
        have hcastid : ∀ {σ₁ σ₂ : PointedCone ℝ (K.rays c → ℝ)} (hh : σ₁ = σ₂)
            (x : ToricRay σ₁), hh.symm ▸ (hh ▸ x) = x := by
          intro σ₁ σ₂ hh x
          cases hh
          rfl
        apply le_antisymm
        · obtain ⟨ρd, hρd⟩ := Δ.starHat_exists_starCoeff hΔ hτne hd hv'supp hle
          rw [hρd, ← hcoeff ρd]
          exact Δ.starHat_le_starCoeff hΔ hτne hc hvsupp hlec _
        · obtain ⟨ρc, hρc⟩ := Δ.starHat_exists_starCoeff hΔ hτne hc hvsupp hlec
          have hsalτd : ((Δ.starCopyCone hd : PointedCone ℝ (K.rays d → ℝ)) :
              ConvexCone ℝ (K.rays d → ℝ)).Salient :=
            ((Δ.fan d).isToricCone (Δ.starCopyCone_mem hd)).salient
          have hsalmap : (((Δ.starCopyCone hd).map (ConeComplex.faceExtend h) :
              PointedCone ℝ (K.rays c → ℝ)) : ConvexCone ℝ (K.rays c → ℝ)).Salient :=
            hστeq ▸ ((Δ.fan c).isToricCone (Δ.starCopyCone_mem hc)).salient
          obtain ⟨ρd, hρdmap⟩ := (mapRayOfInjective_bijective
            (ConeComplex.faceExtend_injective h) hsalτd hsalmap).2 (hστeq ▸ ρc)
          refine (Δ.starHat_le_starCoeff hΔ hτne hd hv'supp hle ρd).trans ?_
          rw [← hcoeff ρd, hρdmap, hcastid hστeq ρc]
          exact le_of_eq hρc.symm
      · rw [Δ.starHat_of_not_le hΔ hτne hc hvsupp (fun hlc => hle (hle_iff.mp hlc)),
          Δ.starHat_of_not_le hΔ hτne hd hv'supp hle]
    · rw [Δ.starHat_of_not_isStarCopyCell hΔ hτne hd]
      apply Δ.starHat_of_not_le hΔ hτne hc hvsupp
      intro hle
      apply hd
      obtain ⟨w, hwτ, hwpos⟩ := hτpos
      obtain ⟨-, -, hh', hh'map⟩ := Δ.starCopyCone_isStarCopy hc
      obtain ⟨x, hxστ, hwx⟩ := (PointedCone.mem_map).1 (hh'map.symm ▸ hwτ)
      have hinc : K.rays c₀ ⊆ K.rays c := hmonoK _ _ hc.1
      have hsub : K.rays c₀ ⊆ K.rays d := by
        intro r₀ hr₀
        by_contra hrd
        have hxδ : x ∈ Δ.leastConeOf c v := hle hxστ
        have hcoord0 : x ⟨r₀, hinc hr₀⟩ = 0 := by
          rw [hδeq] at hxδ
          obtain ⟨y, -, hyx⟩ := (PointedCone.mem_map).1 hxδ
          rw [← hyx, ConeComplex.faceExtend_apply, dif_neg hrd]
        have hcoordpos : 0 < x ⟨r₀, hinc hr₀⟩ := by
          have h1 := congrFun hwx ⟨r₀, hr₀⟩
          rw [LinearMap.funLeft_apply] at h1
          have h2 : x ⟨r₀, hinc hr₀⟩ = w ⟨r₀, hr₀⟩ := h1
          rw [h2]
          exact hwpos _
        exact (ne_of_gt hcoordpos) hcoord0
      have hστdmem : (Δ.starCopyCone hc).map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) ∈
          (Δ.fan d).cones := by
        rw [Δ.face_compat c d h hface]
        apply Set.mem_image_of_mem
        refine ⟨Δ.starCopyCone_mem hc, ?_⟩
        intro y hy r hr
        have hyδ : y ∈ Δ.leastConeOf c v := hle hy
        rw [hδeq] at hyδ
        obtain ⟨z, -, hzy⟩ := (PointedCone.mem_map).1 hyδ
        rw [← hzy, ConeComplex.faceExtend_apply, dif_neg hr]
      have hστdcopy : Δ.IsStarCopy c₀ τ d
          ((Δ.starCopyCone hc).map (LinearMap.funLeft ℝ ℝ (Set.inclusion h))) := by
        refine ⟨hστdmem, ?_, hsub, ?_⟩
        · intro y hy r hr
          obtain ⟨x, hx, rfl⟩ := (PointedCone.mem_map).1 hy
          obtain ⟨-, hsupp, -, -⟩ := Δ.starCopyCone_isStarCopy hc
          rw [LinearMap.funLeft_apply]
          exact hsupp x hx ⟨r.1, h r.2⟩ hr
        · rw [PointedCone.map_map]
          have hcomp : (Set.inclusion h) ∘ (Set.inclusion hsub) =
              Set.inclusion (hsub.trans h) := by
            funext ⟨r₀, hr₀⟩
            rfl
          rw [← LinearMap.funLeft_comp, hcomp]
          have hincl : Set.inclusion (hsub.trans h) = Set.inclusion hh' := by
            funext ⟨r₀, hr₀⟩
            rfl
          rw [hincl]
          exact hh'map
      exact ⟨PreConeComplex.faceLE_of_common hc.1 hface hsub, _, hστdcopy⟩
  · have hnotd : ¬ Δ.IsStarCopyCell c₀ τ d := by
      intro hd
      apply hc
      refine ⟨htransK _ _ _ hd.1 hface,
        (Δ.starCopyCone hd).map (ConeComplex.faceExtend h), ?_⟩
      exact ConeComplex.Subdivision.IsStarCopy.map_faceExtend h hface
        (Δ.starCopyCone_isStarCopy hd)
    rw [Δ.starHat_of_not_isStarCopyCell hΔ hτne hc,
      Δ.starHat_of_not_isStarCopyCell hΔ hτne hnotd]

/-- A real basis of a cell orthant from a given integral basis extending the
primitive generators of a regular cone, obtained by base change from that basis. -/
noncomputable def ConeComplex.Subdivision.coeffFormBasis {K : ConeComplex.{u}}
    {Δ : K.Subdivision} {c : K.Cell} {σ : PointedCone ℝ (K.rays c → ℝ)} {l : ℕ}
    (b : Module.Basis (ToricRay σ ⊕ Fin l) ℤ (K.rays c → ℤ)) :
    Module.Basis (ToricRay σ ⊕ Fin l) ℝ (K.rays c → ℝ) :=
  (Δ.fan c).lattice.isBaseChange.basis b

/-- The coefficient functional of a primitive ray generator in a regular cone,
extended to a linear form on the whole cell orthant using a given integral basis. -/
noncomputable def ConeComplex.Subdivision.coeffForm {K : ConeComplex.{u}}
    {Δ : K.Subdivision} {c : K.Cell} {σ : PointedCone ℝ (K.rays c → ℝ)} {l : ℕ}
    (b : Module.Basis (ToricRay σ ⊕ Fin l) ℤ (K.rays c → ℤ)) (t : ToricRay σ) :
    (K.rays c → ℝ) →ₗ[ℝ] ℝ :=
  (Δ.coeffFormBasis b).coord (Sum.inl t)

/-- Basis vectors of `coeffFormBasis` at ray indices are the primitive generators,
given an integral basis whose ray vectors are the primitive generators. -/
theorem ConeComplex.Subdivision.coeffFormBasis_inl {K : ConeComplex.{u}}
    {Δ : K.Subdivision} (hΔ : ∀ c, (Δ.fan c).IsRegular) {c : K.Cell}
    {σ : PointedCone ℝ (K.rays c → ℝ)} (hσ : σ ∈ (Δ.fan c).cones) {l : ℕ}
    (b : Module.Basis (ToricRay σ ⊕ Fin l) ℤ (K.rays c → ℤ))
    (hb : ∀ ρ : ToricRay σ, IsPrimitiveGenerator (K.cellLattice c) ρ (b (Sum.inl ρ)))
    (t : ToricRay σ) :
    Δ.coeffFormBasis b (Sum.inl t) = (K.cellLattice c)
      (primitiveGenerator (Δ.fan c).lattice
        ((TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) σ hσ).toIsToricCone) t) := by
  simp only [ConeComplex.Subdivision.coeffFormBasis, IsBaseChange.basis_apply]
  exact congrArg _ ((hb t).eq_primitiveGenerator _ _)

/-- Coefficient functionals extract coefficients of primitive generators. -/
theorem ConeComplex.Subdivision.coeffForm_gen {K : ConeComplex.{u}}
    {Δ : K.Subdivision} (hΔ : ∀ c, (Δ.fan c).IsRegular) {c : K.Cell}
    {σ : PointedCone ℝ (K.rays c → ℝ)} (hσ : σ ∈ (Δ.fan c).cones) {l : ℕ}
    (b : Module.Basis (ToricRay σ ⊕ Fin l) ℤ (K.rays c → ℤ))
    (hb : ∀ ρ : ToricRay σ, IsPrimitiveGenerator (K.cellLattice c) ρ (b (Sum.inl ρ)))
    (t t' : ToricRay σ) :
    Δ.coeffForm b t ((K.cellLattice c)
      (primitiveGenerator (Δ.fan c).lattice
        ((TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) σ hσ).toIsToricCone) t')) =
      @ite ℝ (t' = t) (Classical.propDecidable _) 1 0 := by
  by_cases h : t' = t
  · subst h
    simp [ConeComplex.Subdivision.coeffForm, Module.Basis.coord_apply,
      ← ConeComplex.Subdivision.coeffFormBasis_inl hΔ hσ b hb t', Module.Basis.repr_self]
  · simp [ConeComplex.Subdivision.coeffForm, Module.Basis.coord_apply,
      ← ConeComplex.Subdivision.coeffFormBasis_inl hΔ hσ b hb t', Module.Basis.repr_self, h]

/-- Coefficient functionals agree with the chosen star coefficients on the cone. -/
theorem ConeComplex.Subdivision.coeffForm_of_mem {K : ConeComplex.{u}}
    {Δ : K.Subdivision} (hΔ : ∀ c, (Δ.fan c).IsRegular) {c : K.Cell}
    {σ : PointedCone ℝ (K.rays c → ℝ)} (hσ : σ ∈ (Δ.fan c).cones) {l : ℕ}
    (b : Module.Basis (ToricRay σ ⊕ Fin l) ℤ (K.rays c → ℤ))
    (hb : ∀ ρ : ToricRay σ, IsPrimitiveGenerator (K.cellLattice c) ρ (b (Sum.inl ρ)))
    [Fintype (ToricRay σ)] (t : ToricRay σ) {v : K.rays c → ℝ} (hv : v ∈ σ) :
    Δ.coeffForm b t v = Δ.starCoeff hΔ c σ hσ t v := by
  classical
  have hspec := Δ.starCoeff_spec hΔ c σ hσ hv
  have h1 : Δ.coeffForm b t v =
      Δ.coeffForm b t (∑ t', Δ.starCoeff hΔ c σ hσ t' v • (K.cellLattice c)
        (primitiveGenerator (Δ.fan c).lattice
          ((TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) σ hσ).toIsToricCone) t')) :=
    congrArg _ hspec.2.symm
  rw [h1, map_sum]
  have h2 : (∑ t', (if t' = t then Δ.starCoeff hΔ c σ hσ t' v else 0)) =
      Δ.starCoeff hΔ c σ hσ t v := by simp
  rw [← h2]
  apply Finset.sum_congr rfl
  intro t' _
  by_cases h : t' = t
  · subst h
    simp [Δ.coeffForm_gen hΔ hσ b hb t' t']
  · simp [h, Δ.coeffForm_gen hΔ hσ b hb t t']

/-- Coefficient functionals are integral on lattice points. -/
theorem ConeComplex.Subdivision.coeffForm_int {K : ConeComplex.{u}}
    {Δ : K.Subdivision} {c : K.Cell}
    {σ : PointedCone ℝ (K.rays c → ℝ)} {l : ℕ}
    (b : Module.Basis (ToricRay σ ⊕ Fin l) ℤ (K.rays c → ℤ))
    (t : ToricRay σ) (n : K.rays c → ℤ) :
    ∃ k : ℤ, Δ.coeffForm b t ((K.cellLattice c) n) = (k : ℝ) := by
  refine ⟨b.repr n (Sum.inl t), ?_⟩
  simp only [ConeComplex.Subdivision.coeffForm, ConeComplex.Subdivision.coeffFormBasis,
    Module.Basis.coord_apply]
  exact (IsBaseChange.basis_repr_comp_apply _ _ n (Sum.inl t)).trans (by simp)

/-- Face embeddings compose. -/
theorem toricRay_faceEmbedding_trans {V : Type*} [AddCommGroup V] [Module ℝ V]
    {N : Type*} [AddCommGroup N] {i : N →+ V} {σ₁ σ₂ σ₃ : PointedCone ℝ V}
    (h₁₂ : σ₁.IsFaceOf σ₂) (h₂₃ : σ₂.IsFaceOf σ₃) (h₁₃ : σ₁.IsFaceOf σ₃)
    (hσ₃ : TauCeti.Toric.IsToricCone i σ₃) (ρ : ToricRay σ₁) :
    ToricRay.faceEmbedding h₂₃ (ToricRay.faceEmbedding h₁₂ ρ) =
      ToricRay.faceEmbedding h₁₃ ρ :=
  toricRay_eq_of_toPointedCone_eq hσ₃ (by
    simp [ToricRay.toPointedCone_faceEmbedding])

/-- Coefficient functionals on a star subdivision cone expand over the star
generators with a single none-coefficient. -/
theorem ConeComplex.Subdivision.coeffForm_starSubdivisionCone {K : ConeComplex.{u}}
    {Δ : K.Subdivision} (hΔ : ∀ c, (Δ.fan c).IsRegular) {c : K.Cell}
    {σ₀ : PointedCone ℝ (K.rays c → ℝ)} (hσ₀ : σ₀ ∈ (Δ.fan c).cones) {l : ℕ}
    (b : Module.Basis (ToricRay σ₀ ⊕ Fin l) ℤ (K.rays c → ℤ))
    (hb : ∀ ρ : ToricRay σ₀, IsPrimitiveGenerator (K.cellLattice c) ρ (b (Sum.inl ρ)))
    {A : Finset (ToricRay σ₀)} {S : Set (Option (ToricRay σ₀))}
    [Fintype (ToricRay σ₀)] {x : K.rays c → ℝ}
    (hx : x ∈ starSubdivisionCone (Δ.fan c).lattice A
      ((TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀).toIsToricCone) S) :
    ∃ copt : Option (ToricRay σ₀) → ℝ, (∀ k ∉ S, copt k = 0) ∧ (∀ k, 0 ≤ copt k) ∧
      ∀ s : ToricRay σ₀, Δ.coeffForm b s x =
        copt none * (@ite ℝ (s ∈ A) (Classical.propDecidable _) 1 0) + copt (some s) := by
  classical
  obtain ⟨copt, hcopt0, hcoptnn, hcoptsum⟩ := (mem_starSubdivisionCone_iff _ _ _).1 hx
  refine ⟨copt, hcopt0, hcoptnn, ?_⟩
  intro s
  have hnone : Δ.coeffForm b s ((K.cellLattice c)
        (starSubdivisionGenerator (Δ.fan c).lattice A
          ((TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀).toIsToricCone) none)) =
      @ite ℝ (s ∈ A) (Classical.propDecidable _) 1 0 := by
    simp only [starSubdivisionGenerator_none, map_sum]
    by_cases hs : s ∈ A
    · rw [Finset.sum_eq_single s]
      · simp [hs, Δ.coeffForm_gen hΔ hσ₀ b hb s s]
      · intro a _ ha
        rw [Δ.coeffForm_gen hΔ hσ₀ b hb s a]
        exact ite_eq_right ha
      · intro hnotin
        exact absurd hs hnotin
    · rw [Finset.sum_eq_zero (fun a haA => by
        rw [Δ.coeffForm_gen hΔ hσ₀ b hb s a]
        exact ite_eq_right (fun h : a = s => hs (h ▸ haA)))]
      exact (ite_eq_right hs).symm
  calc Δ.coeffForm b s x
      = ∑ k, copt k * Δ.coeffForm b s ((K.cellLattice c)
          (starSubdivisionGenerator (Δ.fan c).lattice A
            ((TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀).toIsToricCone) k)) := by
        rw [← hcoptsum, map_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [map_smul, smul_eq_mul]
    _ = copt none * Δ.coeffForm b s ((K.cellLattice c)
          (starSubdivisionGenerator (Δ.fan c).lattice A
            ((TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀).toIsToricCone) none)) +
        ∑ a : ToricRay σ₀, copt (some a) * Δ.coeffForm b s ((K.cellLattice c)
          (starSubdivisionGenerator (Δ.fan c).lattice A
            ((TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀).toIsToricCone) (some a))) :=
        Fintype.sum_option _
    _ = copt none * (@ite ℝ (s ∈ A) (Classical.propDecidable _) 1 0) + copt (some s) := by
        rw [hnone]
        congr 1
        simp [starSubdivisionGenerator_some, Δ.coeffForm_gen hΔ hσ₀ b hb s,
          Finset.sum_ite_eq']

/-- Barrier support function at an old cone containing the star copy when the star
copy is a ray: the coefficient functional of that ray. -/
theorem ConeComplex.Subdivision.barrier_ray {K : ConeComplex.{u}} {Δ Δ' : K.Subdivision}
    (hΔ : ∀ c, (Δ.fan c).IsRegular)
    {c₀ : K.Cell} {τ : PointedCone ℝ (K.rays c₀ → ℝ)} (hτmem : τ ∈ (Δ.fan c₀).cones)
    (hτne : τ ≠ ⊥) (hτpos : ∃ v ∈ τ, ∀ r, 0 < v r)
    (hAt : Δ'.IsSmoothStarSubdivisionAt Δ hΔ c₀ τ hτmem hτne hτpos)
    {M : ℕ} (hM : ∀ d : ℕ, 0 < d → d ≤ Nat.card (ToricRay τ) → d ∣ M)
    {c : K.Cell} (hcell : Δ.IsStarCopyCell c₀ τ c) (σ' : (Δ'.fan c).cones)
    (hσ'Δ : σ'.val ∈ (Δ.fan c).cones) (hστle : Δ.starCopyCone hcell ≤ σ'.val)
    (hsub : ∀ ρ₁ ρ₂ : ToricRay (Δ.starCopyCone hcell), ρ₁ = ρ₂)
    (ρ₀ : ToricRay (Δ.starCopyCone hcell)) :
    ∃ (σ : PointedCone ℝ (K.rays c → ℝ)) (l : (K.rays c → ℝ) →ₗ[ℝ] ℝ),
      σ ∈ (Δ.fan c).cones ∧ σ'.val ≤ σ ∧
      (∀ v ∈ σ, Δ.starHat hΔ c₀ τ hτne c v ≤ l v) ∧
      (∀ v ∈ σ'.val, Δ.starHat hΔ c₀ τ hτne c v = l v) ∧
      (∀ v ∈ σ, Δ.starHat hΔ c₀ τ hτne c v = l v → v ∈ σ'.val) ∧
      (∀ n : K.rays c → ℤ, ∃ k : ℤ, (M : ℝ) * (l ((K.cellLattice c) n)) = (k : ℝ)) := by
  classical
  obtain ⟨lb, bb, hbb⟩ := TauCeti.Toric.IsRegularCone.exists_basis_sum
    (TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) σ'.val hσ'Δ)
  haveI : Finite (ToricRay (Δ.starCopyCone hcell)) :=
    ToricRay.finite_of_fg ((Δ.fan c).isToricCone (Δ.starCopyCone_mem hcell)).fg
  haveI : Fintype (ToricRay (Δ.starCopyCone hcell)) := Fintype.ofFinite _
  haveI : Finite (ToricRay σ'.val) :=
    ToricRay.finite_of_fg ((Δ.fan c).isToricCone hσ'Δ).fg
  haveI : Fintype (ToricRay σ'.val) := Fintype.ofFinite _
  have hχl : ∀ v ∈ σ'.val, Δ.starHat hΔ c₀ τ hτne c v =
      Δ.coeffForm bb (ToricRay.faceEmbedding
        ((Δ.fan c).isFaceOf_of_le hσ'Δ (Δ.starCopyCone_mem hcell) hστle) ρ₀) v := by
    intro v hv
    haveI : Finite (ToricRay (Δ.leastConeOf c v)) :=
      ToricRay.finite_of_fg
        ((Δ.fan c).isToricCone
          (Δ.leastConeOf_spec c ((Δ.fan c).mem_support.2 ⟨σ'.val, hσ'Δ, hv⟩)).1).fg
    haveI : Fintype (ToricRay (Δ.leastConeOf c v)) := Fintype.ofFinite _
    have hvsupp : v ∈ (Δ.fan c).support := (Δ.fan c).mem_support.2 ⟨σ'.val, hσ'Δ, hv⟩
    by_cases hle : Δ.starCopyCone hcell ≤ Δ.leastConeOf c v
    · obtain ⟨ρ, hρ⟩ := Δ.starHat_exists_starCoeff hΔ hτne hcell hvsupp hle
      rw [hsub ρ ρ₀] at hρ
      rw [hρ, Δ.coeffForm_of_mem hΔ hσ'Δ bb hbb _ hv]
      have hδle : Δ.leastConeOf c v ≤ σ'.val :=
        (Δ.leastConeOf_spec c hvsupp).2.2 _ hσ'Δ hv
      have h2 := (Δ.starCoeff_eq_of_isFaceOf hΔ hσ'Δ (Δ.leastConeOf_spec c hvsupp).1
        ((Δ.fan c).isFaceOf_of_le hσ'Δ (Δ.leastConeOf_spec c hvsupp).1 hδle)
        (Δ.leastConeOf_spec c hvsupp).2.1
        (ToricRay.faceEmbedding ((Δ.fan c).isFaceOf_of_le
          (Δ.leastConeOf_spec c hvsupp).1 (Δ.starCopyCone_mem hcell) hle) ρ₀)).1
      rw [toricRay_faceEmbedding_trans ((Δ.fan c).isFaceOf_of_le
          (Δ.leastConeOf_spec c hvsupp).1 (Δ.starCopyCone_mem hcell) hle)
        ((Δ.fan c).isFaceOf_of_le hσ'Δ (Δ.leastConeOf_spec c hvsupp).1 hδle)
        ((Δ.fan c).isFaceOf_of_le hσ'Δ (Δ.starCopyCone_mem hcell) hστle)
        ((Δ.fan c).isToricCone hσ'Δ) ρ₀] at h2
      exact (by congr 1 <;> exact Subsingleton.elim _ _ :
        @ConeComplex.Subdivision.starCoeff _ _ hΔ c (Δ.leastConeOf c v)
            (Δ.leastConeOf_spec c hvsupp).1
            (@Fintype.ofFinite _
              (ToricRay.finite_of_fg
                ((Δ.fan c).isToricCone (Δ.leastConeOf_spec c hvsupp).1).fg))
            (ToricRay.faceEmbedding ((Δ.fan c).isFaceOf_of_le
              (Δ.leastConeOf_spec c hvsupp).1 (Δ.starCopyCone_mem hcell) hle) ρ₀) v =
          Δ.starCoeff hΔ c (Δ.leastConeOf c v) (Δ.leastConeOf_spec c hvsupp).1
            (ToricRay.faceEmbedding ((Δ.fan c).isFaceOf_of_le
              (Δ.leastConeOf_spec c hvsupp).1 (Δ.starCopyCone_mem hcell) hle) ρ₀) v).trans
        h2.symm
    · rw [Δ.starHat_of_not_le hΔ hτne hcell hvsupp hle,
        Δ.coeffForm_of_mem hΔ hσ'Δ bb hbb _ hv]
      have hδle : Δ.leastConeOf c v ≤ σ'.val :=
        (Δ.leastConeOf_spec c hvsupp).2.2 _ hσ'Δ hv
      have hnotrange : ToricRay.faceEmbedding
            ((Δ.fan c).isFaceOf_of_le hσ'Δ (Δ.starCopyCone_mem hcell) hστle) ρ₀ ∉
          Set.range (ToricRay.faceEmbedding
            ((Δ.fan c).isFaceOf_of_le hσ'Δ (Δ.leastConeOf_spec c hvsupp).1 hδle)) := by
        intro hrange
        apply hle
        have hgenmem : (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
            ((Δ.fan c).isToricCone (Δ.starCopyCone_mem hcell)) ρ₀) ∈
            Δ.leastConeOf c v := by
          obtain ⟨ρ', hρ'⟩ := hrange
          have e1 : (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                ((Δ.fan c).isToricCone (Δ.starCopyCone_mem hcell)) ρ₀) =
              (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                ((Δ.fan c).isToricCone hσ'Δ)
                (ToricRay.faceEmbedding
                  ((Δ.fan c).isFaceOf_of_le hσ'Δ (Δ.starCopyCone_mem hcell) hστle) ρ₀)) :=
            congrArg _ (primitiveGenerator_faceEmbedding _ _ _ ρ₀).symm
          rw [e1, ← hρ']
          have e2 : (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                ((Δ.fan c).isToricCone hσ'Δ)
                (ToricRay.faceEmbedding
                  ((Δ.fan c).isFaceOf_of_le hσ'Δ (Δ.leastConeOf_spec c hvsupp).1 hδle) ρ')) =
              (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                (((Δ.fan c).isToricCone hσ'Δ).of_isFaceOf
                  ((Δ.fan c).isFaceOf_of_le hσ'Δ (Δ.leastConeOf_spec c hvsupp).1 hδle)) ρ') :=
            congrArg _ (primitiveGenerator_faceEmbedding _ _ _ ρ')
          rw [e2]
          exact ρ'.val.toPointedCone_le (primitiveGenerator_mem _ _ ρ')
        intro x hx
        have hx2 : x ∈ PointedCone.hull ℝ
            ((⇑(K.cellLattice c) ∘ primitiveGenerator (Δ.fan c).lattice
              ((Δ.fan c).isToricCone (Δ.starCopyCone_mem hcell))) '' Set.univ) := by
          have h1 : x ∈ PointedCone.hull ℝ ((K.cellLattice c) ''
              Set.range (primitiveGenerator (Δ.fan c).lattice
                ((Δ.fan c).isToricCone (Δ.starCopyCone_mem hcell)))) := by
            rwa [((Δ.fan c).isToricCone (Δ.starCopyCone_mem hcell)).hull_primitiveGenerator
              (Δ.fan c).lattice]
          have heq : (⇑(K.cellLattice c) ∘ primitiveGenerator (Δ.fan c).lattice
                ((Δ.fan c).isToricCone (Δ.starCopyCone_mem hcell))) '' Set.univ =
              (K.cellLattice c) '' Set.range (primitiveGenerator (Δ.fan c).lattice
                ((Δ.fan c).isToricCone (Δ.starCopyCone_mem hcell))) := by
            ext y
            constructor
            · rintro ⟨ρ, -, rfl⟩
              exact ⟨primitiveGenerator (Δ.fan c).lattice
                ((Δ.fan c).isToricCone (Δ.starCopyCone_mem hcell)) ρ, ⟨ρ, rfl⟩, rfl⟩
            · rintro ⟨n, ⟨ρ, rfl⟩, rfl⟩
              exact ⟨ρ, Set.mem_univ ρ, rfl⟩
          rwa [heq]
        obtain ⟨cf, -, hcnn, hcf⟩ := (PointedCone.mem_hull_image_iff_sum).1 hx2
        rw [← hcf]
        apply sum_mem
        intro ρ _
        have hρρ₀ : ρ = ρ₀ := hsub ρ ρ₀
        subst hρρ₀
        exact (Δ.leastConeOf c v).smul_mem (hcnn _) hgenmem
      by_cases hv0 : v = 0
      · subst hv0
        rw [← Δ.coeffForm_of_mem hΔ hσ'Δ bb hbb _ (zero_mem _)]
        exact (map_zero _).symm
      · have hleastne : Δ.leastConeOf c v ≠ ⊥ := by
          intro hb
          apply hv0
          have h1 := (Δ.leastConeOf_spec c hvsupp).2.1
          rw [hb] at h1
          simpa using h1
        obtain ⟨ρτ⟩ := exists_toricRay_of_ne_bot (Δ.fan c).lattice
          ((Δ.fan c).isToricCone (Δ.leastConeOf_spec c hvsupp).1) hleastne
        exact ((Δ.starCoeff_eq_of_isFaceOf hΔ hσ'Δ (Δ.leastConeOf_spec c hvsupp).1
          ((Δ.fan c).isFaceOf_of_le hσ'Δ (Δ.leastConeOf_spec c hvsupp).1 hδle)
          (Δ.leastConeOf_spec c hvsupp).2.1 ρτ).2
          _ hnotrange).symm
  refine ⟨σ'.val, Δ.coeffForm bb (ToricRay.faceEmbedding
      ((Δ.fan c).isFaceOf_of_le hσ'Δ (Δ.starCopyCone_mem hcell) hστle) ρ₀),
    hσ'Δ, le_refl _, ?_, hχl, ?_, ?_⟩
  · intro v hv
    rw [hχl v hv]
  · intro v hv _
    exact hv
  · intro n
    obtain ⟨k, hk⟩ := Δ.coeffForm_int bb _ n
    exact ⟨(M : ℤ) * k, by rw [hk]; push_cast; ring⟩

/-- Barrier support function at a star-subdivided cone: a weighted average of
coefficient functionals along the star copy. -/
theorem ConeComplex.Subdivision.barrier_star {K : ConeComplex.{u}} {Δ Δ' : K.Subdivision}
    (hΔ : ∀ c, (Δ.fan c).IsRegular)
    {c₀ : K.Cell} {τ : PointedCone ℝ (K.rays c₀ → ℝ)} (hτmem : τ ∈ (Δ.fan c₀).cones)
    (hτne : τ ≠ ⊥) (hτpos : ∃ v ∈ τ, ∀ r, 0 < v r)
    (hAt : Δ'.IsSmoothStarSubdivisionAt Δ hΔ c₀ τ hτmem hτne hτpos)
    {M : ℕ} (_hMpos : 0 < M) (hM : ∀ d : ℕ, 0 < d → d ≤ Nat.card (ToricRay τ) → d ∣ M)
    {c : K.Cell} (hcell : Δ.IsStarCopyCell c₀ τ c) (σ' : (Δ'.fan c).cones)
    (hσ'Δ : σ'.val ∉ (Δ.fan c).cones) :
    ∃ (σ : PointedCone ℝ (K.rays c → ℝ)) (l : (K.rays c → ℝ) →ₗ[ℝ] ℝ),
      σ ∈ (Δ.fan c).cones ∧ σ'.val ≤ σ ∧
      (∀ v ∈ σ, Δ.starHat hΔ c₀ τ hτne c v ≤ l v) ∧
      (∀ v ∈ σ'.val, Δ.starHat hΔ c₀ τ hτne c v = l v) ∧
      (∀ v ∈ σ, Δ.starHat hΔ c₀ τ hτne c v = l v → v ∈ σ'.val) ∧
      (∀ n : K.rays c → ℤ, ∃ k : ℤ, (M : ℝ) * (l ((K.cellLattice c) n)) = (k : ℝ)) := by
  classical
  obtain ⟨σ'v, hσ'vΔ'⟩ := σ'
  obtain ⟨-, -, hreflK, -, -, hmonoK, -, -⟩ := PreConeComplex.isRegular_iff.1 K.isRegular
  have hAt' := (ConeComplex.Subdivision.isSmoothStarSubdivisionAt_iff hΔ c₀ τ hτmem hτne
    hτpos).1 hAt
  have hστmem : Δ.starCopyCone hcell ∈ (Δ.fan c).cones := Δ.starCopyCone_mem hcell
  obtain ⟨-, hστsupp, hhστ, hhmap⟩ := Δ.starCopyCone_isStarCopy hcell
  have hinc : K.rays c₀ ⊆ K.rays c := hmonoK _ _ hcell.1
  have hfanSTR : Δ'.fan c = (Δ.fan c).starSubdivisionAlong (hΔ c) hστmem := by
    refine (hAt' c).1 hinc hcell.1 _ hστmem hστsupp ?_
    have hincl : Set.inclusion hinc = Set.inclusion hhστ := by
      funext ⟨x, hx⟩
      rfl
    rw [hincl]
    exact hhmap
  have hσ'memSTR : σ'v ∈ ((Δ.fan c).starSubdivisionAlong (hΔ c) hστmem).cones := by
    have h2 := hσ'vΔ'
    rwa [hfanSTR] at h2
  obtain ⟨σ₀, hσ₀mem, hστσ₀, hσ'piece⟩ : ∃ σ₀, ∃ hσ₀mem : σ₀ ∈ (Δ.fan c).cones,
      ∃ hστσ₀ : Δ.starCopyCone hcell ≤ σ₀,
      σ'v ∈ (Fan.starSubdivision (Δ.fan c).lattice
        (ToricRay.faceFinset ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)
          ((Δ.fan c).isToricCone hστmem).fg)
        (Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem)).cones := by
    rcases (Fan.mem_starSubdivisionAlong_cones (Δ.fan c) (hΔ c) hστmem).1 hσ'memSTR with
      ⟨h1, -⟩ | h3
    · exact absurd h1 hσ'Δ
    · exact h3
  obtain ⟨l₀, b₀, hb₀⟩ := TauCeti.Toric.IsRegularCone.exists_basis_sum
    (TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem)
  obtain ⟨S, ⟨ρ₀A, hρ₀A, hρ₀S⟩, hSeq⟩ := (Fan.mem_starSubdivision_cones _ _ _).1 hσ'piece
  have hnoneS : none ∈ S := by
    by_contra hnone
    apply hσ'Δ
    have hface : σ'v.IsFaceOf σ₀ := by
      rw [← hSeq]
      exact isFaceOf_starSubdivisionCone (Δ.fan c).lattice _
        (Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem) hnone
    exact (Δ.fan c).mem_of_isFaceOf hσ₀mem hface
  have hsubdiv := Fan.starSubdivisionAlong_isSubdivision (Δ.fan c) (hΔ c) hστmem
    (Δ.starCopyCone_ne_bot hτne hcell)
  set σ := hsubdiv.toFanHom.leastCone hσ'memSTR with hσdef
  have hσmem : σ ∈ (Δ.fan c).cones := FanHom.leastCone_mem _ _
  obtain ⟨lσ, bσ, hbσ⟩ := TauCeti.Toric.IsRegularCone.exists_basis_sum
    (TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) σ hσmem)
  have hσ'le : σ'v ≤ σ := hsubdiv.le_leastCone hσ'memSTR
  have hστσ : Δ.starCopyCone hcell ≤ σ := by
    by_contra hle
    exact hσ'Δ ((Fan.not_le_leastCone_starSubdivisionAlong_iff (Δ.fan c) (hΔ c) hστmem
      (Δ.starCopyCone_ne_bot hτne hcell) hσ'memSTR).1 hle).1
  have hσleσ₀ : σ ≤ σ₀ := by
    apply FanHom.leastCone_le hsubdiv.toFanHom hσ'memSTR hσ₀mem
    rw [Fan.IsSubdivision.toFanHom_realMap]
    have hmapid : σ'v.map LinearMap.id = σ'v := Submodule.map_id _
    rw [hmapid]
    exact Fan.le_of_mem_starSubdivision_cones _ _ _ hσ'piece
  haveI : Finite (ToricRay σ) := ToricRay.finite_of_fg ((Δ.fan c).isToricCone hσmem).fg
  haveI : Fintype (ToricRay σ) := Fintype.ofFinite _
  haveI : Finite (ToricRay σ₀) := ToricRay.finite_of_fg ((Δ.fan c).isToricCone hσ₀mem).fg
  haveI : Fintype (ToricRay σ₀) := Fintype.ofFinite _
  haveI : Finite (ToricRay (Δ.starCopyCone hcell)) :=
    ToricRay.finite_of_fg ((Δ.fan c).isToricCone hστmem).fg
  haveI : Fintype (ToricRay (Δ.starCopyCone hcell)) := Fintype.ofFinite _
  set emb := ToricRay.faceEmbedding ((Δ.fan c).isFaceOf_of_le hσmem hστmem hστσ) with hemb
  set Tset : Finset (ToricRay σ) := Finset.univ.filter (fun t =>
    (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
      ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t) ∈ σ'v) with hTdef
  set Rset : Finset (ToricRay σ) := Finset.univ.filter
    (fun t => t ∈ Set.range emb ∧ t ∉ Tset) with hRdef
  set d : ℕ := Rset.card with hddef
  have hdpos : 0 < d := by
    rw [hddef, Finset.card_pos]
    by_contra hcon
    have hallT : ∀ ρ : ToricRay (Δ.starCopyCone hcell), emb ρ ∈ Tset := by
      intro ρ
      by_contra hT
      exact hcon ⟨emb ρ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨ρ, rfl⟩, hT⟩⟩
    have hAσ' : ∀ a ∈ ToricRay.faceFinset ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)
          ((Δ.fan c).isToricCone hστmem).fg,
        (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
          ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone) a) ∈ σ'v := by
      intro a haA
      have hle : a.toPointedCone ≤ Δ.starCopyCone hcell :=
        (ToricRay.mem_faceFinset _ _).1 haA
      have hmem : a ∈ Set.range (ToricRay.faceEmbedding
          ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)) :=
        (congrArg (fun s : Set (ToricRay σ₀) => a ∈ s)
          (ToricRay.range_faceEmbedding _)).mpr hle
      obtain ⟨ρ, hρ⟩ := hmem
      have e1 : (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
            ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone) a) =
          (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
            ((Δ.fan c).isToricCone hστmem) ρ) := by
        rw [← hρ]
        exact congrArg _ (primitiveGenerator_faceEmbedding _ _ _ ρ)
      have e2 : (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
            ((Δ.fan c).isToricCone hστmem) ρ) =
          (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
            ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) (emb ρ)) :=
        congrArg _ (primitiveGenerator_faceEmbedding _ _ _ ρ).symm
      rw [e1, e2]
      exact (Finset.mem_filter.1 (hallT ρ)).2
    have hσ'eq : σ'v = PointedCone.hull ℝ ((K.cellLattice c) ''
        (primitiveGenerator (Δ.fan c).lattice
          ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone) ''
          {s | (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
            ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone) s) ∈ σ'v})) := by
      apply le_antisymm
      · intro x hx
        rw [← hSeq, starSubdivisionCone_def] at hx
        rw [Set.image_image] at hx
        obtain ⟨cf, hc0, hcnn, hcf⟩ := (PointedCone.mem_hull_image_iff_sum).1 hx
        rw [← hcf]
        apply sum_mem
        intro k _
        by_cases hkS : k ∈ S
        · have hgenhull : (K.cellLattice c)
              (starSubdivisionGenerator (Δ.fan c).lattice
                (ToricRay.faceFinset ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)
                  ((Δ.fan c).isToricCone hστmem).fg)
                ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone) k) ∈
              PointedCone.hull ℝ ((K.cellLattice c) ''
                (primitiveGenerator (Δ.fan c).lattice
                  ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone) ''
                  {s | (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                    ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone) s) ∈ σ'v})) := by
            cases k with
            | none =>
              rw [starSubdivisionGenerator_none, map_sum]
              apply sum_mem
              intro a haA
              exact PointedCone.subset_hull ⟨primitiveGenerator (Δ.fan c).lattice
                ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone) a,
                ⟨a, hAσ' a haA, rfl⟩, rfl⟩
            | some a =>
              have hmemσ' : (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                  ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone) a) ∈ σ'v := by
                have h1 : (K.cellLattice c) (starSubdivisionGenerator (Δ.fan c).lattice
                    (ToricRay.faceFinset ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)
                      ((Δ.fan c).isToricCone hστmem).fg)
                    ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone) (some a)) ∈
                    σ'v := by
                  rw [← hSeq, starSubdivisionCone_def]
                  exact PointedCone.subset_hull ⟨starSubdivisionGenerator (Δ.fan c).lattice
                    (ToricRay.faceFinset ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)
                      ((Δ.fan c).isToricCone hστmem).fg)
                    ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone) (some a),
                    ⟨some a, hkS, rfl⟩, rfl⟩
                rwa [starSubdivisionGenerator_some] at h1
              rw [starSubdivisionGenerator_some]
              exact PointedCone.subset_hull ⟨primitiveGenerator (Δ.fan c).lattice
                ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone) a,
                ⟨a, hmemσ', rfl⟩, rfl⟩
          exact (PointedCone.hull ℝ _).smul_mem (hcnn k) hgenhull
        · rw [hc0 k hkS, zero_smul]
          exact zero_mem _
      · intro x hx
        rw [Set.image_image] at hx
        obtain ⟨cf, hc0, hcnn, hcf⟩ := (PointedCone.mem_hull_image_iff_sum).1 hx
        rw [← hcf]
        apply sum_mem
        intro s _
        by_cases hs : s ∈ {s | (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
            ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone) s) ∈ σ'v}
        · exact σ'v.smul_mem (hcnn s) hs
        · rw [hc0 s hs, zero_smul]
          exact zero_mem _
    have hσ₀reg := Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem
    set F := (hσ₀reg.faceOrderIso (Δ.fan c).lattice).symm
      {s | (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
        hσ₀reg.toIsToricCone s) ∈ σ'v} with hFdef
    have hFeq : (F.toSubmodule : PointedCone ℝ (K.rays c → ℝ)) =
        PointedCone.hull ℝ ((K.cellLattice c) ''
        (primitiveGenerator (Δ.fan c).lattice hσ₀reg.toIsToricCone ''
          {s | (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
            hσ₀reg.toIsToricCone s) ∈ σ'v})) := by
      have hFR : (hσ₀reg.faceOrderIso (Δ.fan c).lattice) F =
          {s | (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
            hσ₀reg.toIsToricCone s) ∈ σ'v} := by
        simp [hFdef]
      have hrange : Set.range (primitiveGenerator (Δ.fan c).lattice
            (hσ₀reg.toIsToricCone.of_isFaceOf F.isFaceOf)) =
          primitiveGenerator (Δ.fan c).lattice hσ₀reg.toIsToricCone ''
            {s | (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
              hσ₀reg.toIsToricCone s) ∈ σ'v} := by
        rw [show primitiveGenerator (Δ.fan c).lattice
              (hσ₀reg.toIsToricCone.of_isFaceOf F.isFaceOf) =
            primitiveGenerator (Δ.fan c).lattice hσ₀reg.toIsToricCone ∘
              ToricRay.faceEmbedding F.isFaceOf from
          funext fun ρ => (primitiveGenerator_faceEmbedding _ _ _ ρ).symm]
        rw [Set.range_comp,
          ← TauCeti.Toric.IsRegularCone.faceOrderIso_apply (Δ.fan c).lattice hσ₀reg F, hFR]
      rw [← (hσ₀reg.toIsToricCone.of_isFaceOf F.isFaceOf).hull_primitiveGenerator
        (Δ.fan c).lattice, hrange]
    have hmemΔ : σ'v ∈ (Δ.fan c).cones := by
      rw [hσ'eq, ← hFeq]
      exact (Δ.fan c).mem_of_isFaceOf hσ₀mem F.isFaceOf
    exact hσ'Δ hmemΔ
  have hdvd : d ∣ M := by
    apply hM d hdpos
    have hcell₀ : Δ.IsStarCopyCell c₀ τ c₀ := by
      refine ⟨hreflK c₀, τ, hτmem, ?_, le_refl _, ?_⟩
      · intro v hv r hr
        exact absurd r.2 hr
      · have hid : LinearMap.funLeft ℝ ℝ (Set.inclusion (le_refl (K.rays c₀))) =
            LinearMap.id := by
          ext w ⟨x, hx⟩
          rfl
        rw [hid]
        exact Submodule.map_id _
    have hcopyτ : Δ.IsStarCopy c₀ τ c₀ τ :=
      ⟨hτmem, fun v hv r hr => absurd r.2 hr, le_refl _, by
        have hid : LinearMap.funLeft ℝ ℝ (Set.inclusion (le_refl (K.rays c₀))) =
            LinearMap.id := by
          ext w ⟨x, hx⟩
          rfl
        rw [hid]
        exact Submodule.map_id _⟩
    have hστc₀ : Δ.starCopyCone hcell₀ = τ :=
      (Δ.starCopyCone_isStarCopy hcell₀).unique hcopyτ
    have hστeq : Δ.starCopyCone hcell = τ.map (ConeComplex.faceExtend hinc) := by
      have h1 := Δ.starCopyCone_map_faceExtend hinc hcell.1 hcell₀ hcell
      rwa [hστc₀] at h1
    have hcardστ : Nat.card (ToricRay (Δ.starCopyCone hcell)) = Nat.card (ToricRay τ) := by
      rw [hστeq]
      exact (Nat.card_congr (Equiv.ofBijective
        (mapRayOfInjective (ConeComplex.faceExtend_injective hinc))
        (mapRayOfInjective_bijective (ConeComplex.faceExtend_injective hinc)
          ((Δ.fan c₀).isToricCone hτmem).salient
          (hστeq ▸ ((Δ.fan c).isToricCone hστmem).salient)))).symm
    calc d = Rset.card := rfl
      _ ≤ (Finset.univ.filter (· ∈ Set.range emb)).card :=
          Finset.card_le_card (by
            intro t ht
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ht).2.1⟩)
      _ = Fintype.card (ToricRay (Δ.starCopyCone hcell)) := by
          rw [show Finset.univ.filter (· ∈ Set.range emb) = Finset.univ.image emb from by
            ext t
            simp [Set.mem_range]]
          rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ]
      _ = Nat.card (ToricRay (Δ.starCopyCone hcell)) := Nat.card_eq_fintype_card.symm
      _ = Nat.card (ToricRay τ) := hcardστ
  have hχ : ∀ v ∈ σ, (Δ.starCopyCone hcell ≤ Δ.leastConeOf c v →
      (∀ t ∈ Set.range emb, Δ.starHat hΔ c₀ τ hτne c v ≤
        Δ.starCoeff hΔ c σ hσmem t v) ∧
      (∃ t ∈ Set.range emb, Δ.starHat hΔ c₀ τ hτne c v =
        Δ.starCoeff hΔ c σ hσmem t v)) ∧
      (¬ Δ.starCopyCone hcell ≤ Δ.leastConeOf c v →
        Δ.starHat hΔ c₀ τ hτne c v = 0) := by
    intro v hv
    haveI : Finite (ToricRay (Δ.leastConeOf c v)) :=
      ToricRay.finite_of_fg ((Δ.fan c).isToricCone
        (Δ.leastConeOf_spec c ((Δ.fan c).mem_support.2 ⟨σ, hσmem, hv⟩)).1).fg
    haveI : Fintype (ToricRay (Δ.leastConeOf c v)) := Fintype.ofFinite _
    have hvsupp : v ∈ (Δ.fan c).support := (Δ.fan c).mem_support.2 ⟨σ, hσmem, hv⟩
    have hδleσ : Δ.leastConeOf c v ≤ σ := (Δ.leastConeOf_spec c hvsupp).2.2 σ hσmem hv
    have hδcanon : ∀ ρ' : ToricRay (Δ.leastConeOf c v),
        @ConeComplex.Subdivision.starCoeff _ _ hΔ c (Δ.leastConeOf c v)
            (Δ.leastConeOf_spec c hvsupp).1
            (@Fintype.ofFinite _
              (ToricRay.finite_of_fg ((Δ.fan c).isToricCone
                (Δ.leastConeOf_spec c hvsupp).1).fg)) ρ' v =
          Δ.starCoeff hΔ c (Δ.leastConeOf c v) (Δ.leastConeOf_spec c hvsupp).1 ρ' v := by
      intro ρ'
      congr 1 <;> exact Subsingleton.elim _ _
    constructor
    · intro hle
      have hcoeffeq : ∀ ρ : ToricRay (Δ.starCopyCone hcell),
          @ConeComplex.Subdivision.starCoeff _ _ hΔ c (Δ.leastConeOf c v)
              (Δ.leastConeOf_spec c hvsupp).1
              (@Fintype.ofFinite _
                (ToricRay.finite_of_fg ((Δ.fan c).isToricCone
                  (Δ.leastConeOf_spec c hvsupp).1).fg))
              (ToricRay.faceEmbedding ((Δ.fan c).isFaceOf_of_le
                (Δ.leastConeOf_spec c hvsupp).1 (Δ.starCopyCone_mem hcell) hle) ρ) v =
            Δ.starCoeff hΔ c σ hσmem (emb ρ) v := by
        intro ρ
        have h1 := (Δ.starCoeff_eq_of_isFaceOf hΔ hσmem (Δ.leastConeOf_spec c hvsupp).1
          ((Δ.fan c).isFaceOf_of_le hσmem (Δ.leastConeOf_spec c hvsupp).1 hδleσ)
          (Δ.leastConeOf_spec c hvsupp).2.1
          (ToricRay.faceEmbedding ((Δ.fan c).isFaceOf_of_le
            (Δ.leastConeOf_spec c hvsupp).1 (Δ.starCopyCone_mem hcell) hle) ρ)).1
        rw [toricRay_faceEmbedding_trans ((Δ.fan c).isFaceOf_of_le
            (Δ.leastConeOf_spec c hvsupp).1 (Δ.starCopyCone_mem hcell) hle)
          ((Δ.fan c).isFaceOf_of_le hσmem (Δ.leastConeOf_spec c hvsupp).1 hδleσ)
          ((Δ.fan c).isFaceOf_of_le hσmem (Δ.starCopyCone_mem hcell) hστσ)
          ((Δ.fan c).isToricCone hσmem) ρ] at h1
        exact (hδcanon _).trans h1.symm
      constructor
      · intro t ht
        obtain ⟨ρ, rfl⟩ := ht
        have h2 := Δ.starHat_le_starCoeff hΔ hτne hcell hvsupp hle ρ
        rwa [hcoeffeq ρ] at h2
      · obtain ⟨ρ, hρ⟩ := Δ.starHat_exists_starCoeff hΔ hτne hcell hvsupp hle
        rw [hcoeffeq ρ] at hρ
        exact ⟨emb ρ, ⟨ρ, rfl⟩, hρ⟩
    · intro hnotle
      exact Δ.starHat_of_not_le hΔ hτne hcell hvsupp hnotle
  have hcoeffσ₀ : ∀ (v : K.rays c → ℝ) (hv : v ∈ σ'v) (t : ToricRay σ),
      Δ.starCoeff hΔ c σ hσmem t v =
        Δ.coeffForm b₀ (ToricRay.faceEmbedding
          ((Δ.fan c).isFaceOf_of_le hσ₀mem hσmem hσleσ₀) t) v := by
    intro v hv t
    rw [Δ.coeffForm_of_mem hΔ hσ₀mem b₀ hb₀ _ (hσleσ₀ (hσ'le hv))]
    exact ((Δ.starCoeff_eq_of_isFaceOf hΔ hσ₀mem hσmem
      ((Δ.fan c).isFaceOf_of_le hσ₀mem hσmem hσleσ₀) (hσ'le hv) t).1).symm
  have htrans : ∀ ρ : ToricRay (Δ.starCopyCone hcell),
      ToricRay.faceEmbedding ((Δ.fan c).isFaceOf_of_le hσ₀mem hσmem hσleσ₀) (emb ρ) =
        ToricRay.faceEmbedding ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀) ρ :=
    fun ρ => toricRay_faceEmbedding_trans
      ((Δ.fan c).isFaceOf_of_le hσmem hστmem hστσ)
      ((Δ.fan c).isFaceOf_of_le hσ₀mem hσmem hσleσ₀)
      ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)
      ((Δ.fan c).isToricCone hσ₀mem) ρ
  have hpattern : ∀ v ∈ σ'v, ∃ m : ℝ, 0 ≤ m ∧
      (∀ t ∈ Set.range emb, t ∉ Tset → Δ.starCoeff hΔ c σ hσmem t v = m) ∧
      (∀ t ∈ Set.range emb, t ∈ Tset → m ≤ Δ.starCoeff hΔ c σ hσmem t v) ∧
      (∀ t, t ∉ Tset → t ∉ Set.range emb →
        Δ.starCoeff hΔ c σ hσmem t v = 0) := by
    intro v hv
    have hvcone : v ∈ starSubdivisionCone (Δ.fan c).lattice
        (ToricRay.faceFinset ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)
          ((Δ.fan c).isToricCone hστmem).fg)
        ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone) S := by
      rwa [hSeq]
    obtain ⟨copt, hcopt0, hcoptnn, hcopt⟩ :=
      Δ.coeffForm_starSubdivisionCone hΔ hσ₀mem b₀ hb₀ hvcone
    have hmemA : ∀ ρ : ToricRay (Δ.starCopyCone hcell),
        ToricRay.faceEmbedding ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀) ρ ∈
          ToricRay.faceFinset ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)
            ((Δ.fan c).isToricCone hστmem).fg :=
      fun ρ => ToricRay.faceEmbedding_mem_faceFinset _ _ _
    have hnotS_of : ∀ ρ : ToricRay (Δ.starCopyCone hcell), emb ρ ∉ Tset →
        some (ToricRay.faceEmbedding ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀) ρ) ∉ S := by
      intro ρ hρT hS
      apply hρT
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have h1 : (K.cellLattice c) (starSubdivisionGenerator (Δ.fan c).lattice
          (ToricRay.faceFinset ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)
            ((Δ.fan c).isToricCone hστmem).fg)
          ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone)
          (some (ToricRay.faceEmbedding
            ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀) ρ))) ∈ σ'v := by
        rw [← hSeq, starSubdivisionCone_def]
        exact PointedCone.subset_hull ⟨starSubdivisionGenerator (Δ.fan c).lattice
          (ToricRay.faceFinset ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)
            ((Δ.fan c).isToricCone hστmem).fg)
          ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone)
          (some (ToricRay.faceEmbedding
            ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀) ρ)),
          ⟨some _, hS, rfl⟩, rfl⟩
      rw [starSubdivisionGenerator_some] at h1
      have e1 : (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
            ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone)
            (ToricRay.faceEmbedding ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀) ρ)) =
          (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
            ((Δ.fan c).isToricCone hστmem) ρ) :=
        congrArg _ (primitiveGenerator_faceEmbedding _ _ _ ρ)
      have e2 : (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
            ((Δ.fan c).isToricCone hστmem) ρ) =
          (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
            ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) (emb ρ)) :=
        congrArg _ (primitiveGenerator_faceEmbedding _ _ _ ρ).symm
      rwa [e1, e2] at h1
    refine ⟨copt none, hcoptnn none, ?_, ?_, ?_⟩
    · intro t ht htT
      obtain ⟨ρ, rfl⟩ := ht
      rw [hcoeffσ₀ v hv (emb ρ), hcopt _, htrans ρ]
      simp [hmemA ρ, hcopt0 _ (hnotS_of ρ htT)]
    · intro t ht htT
      obtain ⟨ρ, rfl⟩ := ht
      rw [hcoeffσ₀ v hv (emb ρ), hcopt _, htrans ρ]
      simp only [hmemA ρ, if_true, mul_one]
      have hnn := hcoptnn (some (ToricRay.faceEmbedding
        ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀) ρ))
      linarith
    · intro t htT htrange
      have hsA : ToricRay.faceEmbedding ((Δ.fan c).isFaceOf_of_le hσ₀mem hσmem hσleσ₀) t ∉
          ToricRay.faceFinset ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)
            ((Δ.fan c).isToricCone hστmem).fg := by
        intro hmemA
        apply htrange
        have hle : (ToricRay.faceEmbedding
            ((Δ.fan c).isFaceOf_of_le hσ₀mem hσmem hσleσ₀) t).toPointedCone ≤
            Δ.starCopyCone hcell := (ToricRay.mem_faceFinset _ _).1 hmemA
        have hmem2 : ToricRay.faceEmbedding
            ((Δ.fan c).isFaceOf_of_le hσ₀mem hσmem hσleσ₀) t ∈
            Set.range (ToricRay.faceEmbedding
              ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)) :=
          (congrArg (fun s : Set (ToricRay σ₀) => _ ∈ s)
            (ToricRay.range_faceEmbedding _)).mpr hle
        obtain ⟨ρ, hρ⟩ := hmem2
        refine ⟨ρ, ?_⟩
        apply (ToricRay.faceEmbedding
          ((Δ.fan c).isFaceOf_of_le hσ₀mem hσmem hσleσ₀)).injective
        rw [htrans ρ]
        exact hρ
      have hsS : some (ToricRay.faceEmbedding
          ((Δ.fan c).isFaceOf_of_le hσ₀mem hσmem hσleσ₀) t) ∉ S := by
        intro hS
        apply htT
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have h1 : (K.cellLattice c) (starSubdivisionGenerator (Δ.fan c).lattice
            (ToricRay.faceFinset ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)
              ((Δ.fan c).isToricCone hστmem).fg)
            ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone)
            (some (ToricRay.faceEmbedding
              ((Δ.fan c).isFaceOf_of_le hσ₀mem hσmem hσleσ₀) t))) ∈ σ'v := by
          rw [← hSeq, starSubdivisionCone_def]
          exact PointedCone.subset_hull ⟨starSubdivisionGenerator (Δ.fan c).lattice
            (ToricRay.faceFinset ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)
              ((Δ.fan c).isToricCone hστmem).fg)
            ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone)
            (some (ToricRay.faceEmbedding
              ((Δ.fan c).isFaceOf_of_le hσ₀mem hσmem hσleσ₀) t)),
            ⟨some _, hS, rfl⟩, rfl⟩
        rw [starSubdivisionGenerator_some] at h1
        have e1 : (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
              ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone)
              (ToricRay.faceEmbedding
                ((Δ.fan c).isFaceOf_of_le hσ₀mem hσmem hσleσ₀) t)) =
            (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
              ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t) :=
          congrArg _ (primitiveGenerator_faceEmbedding _ _ _ t)
        rwa [e1] at h1
      rw [hcoeffσ₀ v hv t, hcopt _, ite_eq_right hsA, hcopt0 _ hsS]
      simp
  have hmem_of_pattern : ∀ (v : K.rays c → ℝ), v ∈ σ → ∀ m : ℝ,
      (∀ t, t ∉ Tset → t ∉ Set.range emb → Δ.starCoeff hΔ c σ hσmem t v = 0) →
      (∀ t ∈ Set.range emb, t ∉ Tset → Δ.starCoeff hΔ c σ hσmem t v = m) →
      (∀ t ∈ Set.range emb, t ∈ Tset → m ≤ Δ.starCoeff hΔ c σ hσmem t v) →
      v ∈ σ'v := by
    intro v hv m hmout hmR hmRT
    have hm0 : 0 ≤ m := by
      obtain ⟨t1, ht1⟩ := Finset.card_pos.mp hdpos
      rw [← hmR t1 (Finset.mem_filter.1 ht1).2.1 (Finset.mem_filter.1 ht1).2.2]
      exact (Δ.starCoeff_spec hΔ c σ hσmem hv).1 t1
    have huτ : (∑ ρ : ToricRay (Δ.starCopyCone hcell), (K.cellLattice c)
        (primitiveGenerator (Δ.fan c).lattice ((Δ.fan c).isToricCone hστmem) ρ)) ∈ σ'v := by
      have hgennone : (K.cellLattice c) (starSubdivisionGenerator (Δ.fan c).lattice
          (ToricRay.faceFinset ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)
            ((Δ.fan c).isToricCone hστmem).fg)
          ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone) none) ∈ σ'v := by
        rw [← hSeq, starSubdivisionCone_def]
        exact PointedCone.subset_hull ⟨starSubdivisionGenerator (Δ.fan c).lattice
          (ToricRay.faceFinset ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)
            ((Δ.fan c).isToricCone hστmem).fg)
          ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone) none,
          ⟨none, hnoneS, rfl⟩, rfl⟩
      have heq : (∑ ρ : ToricRay (Δ.starCopyCone hcell), (K.cellLattice c)
            (primitiveGenerator (Δ.fan c).lattice ((Δ.fan c).isToricCone hστmem) ρ)) =
          ∑ a ∈ ToricRay.faceFinset ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)
            ((Δ.fan c).isToricCone hστmem).fg, (K.cellLattice c)
            (primitiveGenerator (Δ.fan c).lattice
              ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone) a) := by
        have hAeq : ToricRay.faceFinset ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)
            ((Δ.fan c).isToricCone hστmem).fg =
            Finset.univ.image (ToricRay.faceEmbedding
              ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)) := by
          ext a
          simp only [ToricRay.mem_faceFinset, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · intro hle
            obtain ⟨ρ, hρ⟩ := (congrArg (fun s : Set (ToricRay σ₀) => a ∈ s)
              (ToricRay.range_faceEmbedding _)).mpr hle
            exact ⟨ρ, hρ⟩
          · rintro ⟨ρ, rfl⟩
            exact (congrArg (fun s : Set (ToricRay σ₀) => _ ∈ s)
              (ToricRay.range_faceEmbedding _)).mp ⟨ρ, rfl⟩
        rw [hAeq, Finset.sum_image (fun ρ _ ρ' _ hh =>
          (ToricRay.faceEmbedding ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)).injective hh)]
        apply Finset.sum_congr rfl
        intro ρ _
        exact congrArg _ (primitiveGenerator_faceEmbedding _ _ _ ρ).symm
      rw [heq, ← map_sum, ← starSubdivisionGenerator_none]
      exact hgennone
    have huτeq : (∑ ρ : ToricRay (Δ.starCopyCone hcell), (K.cellLattice c)
        (primitiveGenerator (Δ.fan c).lattice ((Δ.fan c).isToricCone hστmem) ρ)) =
        ∑ t ∈ Finset.univ.filter (· ∈ Set.range emb), (K.cellLattice c)
          (primitiveGenerator (Δ.fan c).lattice
            ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t) := by
      have hfilter : Finset.univ.filter (· ∈ Set.range emb) = Finset.univ.image emb := by
        ext t
        simp [Set.mem_range]
      rw [hfilter, Finset.sum_image (fun ρ _ ρ' _ hh => emb.injective hh)]
      apply Finset.sum_congr rfl
      intro ρ _
      exact congrArg _ (primitiveGenerator_faceEmbedding _ _ _ ρ).symm
    have hspec := Δ.starCoeff_spec hΔ c σ hσmem hv
    have hveq : v = m • (∑ ρ : ToricRay (Δ.starCopyCone hcell), (K.cellLattice c)
          (primitiveGenerator (Δ.fan c).lattice ((Δ.fan c).isToricCone hστmem) ρ)) +
        ∑ t ∈ Finset.univ.filter (· ∈ Tset),
          (Δ.starCoeff hΔ c σ hσmem t v - (if t ∈ Set.range emb then m else 0)) •
            (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
              ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t) := by
      have hsplit1 : (∑ t, Δ.starCoeff hΔ c σ hσmem t v • (K.cellLattice c)
            (primitiveGenerator (Δ.fan c).lattice
              ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t)) =
          (∑ t ∈ Finset.univ.filter (· ∈ Tset), Δ.starCoeff hΔ c σ hσmem t v •
            (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
              ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t)) +
          (∑ t ∈ Finset.univ.filter (fun t => t ∉ Tset), Δ.starCoeff hΔ c σ hσmem t v •
            (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
              ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t)) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Tset) _).symm
      have hsplit2 : (∑ t ∈ Finset.univ.filter (fun t => t ∉ Tset),
            Δ.starCoeff hΔ c σ hσmem t v • (K.cellLattice c)
              (primitiveGenerator (Δ.fan c).lattice
                ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t)) =
          m • (∑ t ∈ Finset.univ.filter (fun t => t ∈ Set.range emb ∧ t ∉ Tset),
            (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
              ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t)) := by
        calc (∑ t ∈ Finset.univ.filter (fun t => t ∉ Tset),
              Δ.starCoeff hΔ c σ hσmem t v • (K.cellLattice c)
                (primitiveGenerator (Δ.fan c).lattice
                  ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t))
            = ∑ t ∈ Finset.univ.filter (fun t => t ∉ Tset),
              (if t ∈ Set.range emb then m else 0) • (K.cellLattice c)
                (primitiveGenerator (Δ.fan c).lattice
                  ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t) := by
              apply Finset.sum_congr rfl
              intro t ht
              have htT : t ∉ Tset := (Finset.mem_filter.1 ht).2
              by_cases htr : t ∈ Set.range emb
              · rw [ite_eq_left htr, hmR t htr htT]
              · rw [ite_eq_right htr, hmout t htT htr]
          _ = ∑ t ∈ Finset.univ.filter (fun t => t ∉ Tset),
              (if t ∈ Set.range emb then m • (K.cellLattice c)
                (primitiveGenerator (Δ.fan c).lattice
                  ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t) else 0) := by
              apply Finset.sum_congr rfl
              intro t _
              by_cases htr : t ∈ Set.range emb <;> simp [htr]
          _ = ∑ t ∈ Finset.univ.filter (fun t => t ∈ Set.range emb ∧ t ∉ Tset),
              m • (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t) := by
              rw [← Finset.sum_filter, Finset.filter_filter]
              refine Finset.sum_congr (s₂ := Finset.univ.filter
                (fun t => t ∈ Set.range emb ∧ t ∉ Tset)) ?_ (fun t _ => rfl)
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact and_comm
          _ = m • (∑ t ∈ Finset.univ.filter (fun t => t ∈ Set.range emb ∧ t ∉ Tset),
              (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t)) :=
              (Finset.smul_sum ..).symm
      have hrangeT : (∑ t ∈ Finset.univ.filter (· ∈ Set.range emb),
            (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
              ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t)) =
          (∑ t ∈ Finset.univ.filter (fun t => t ∈ Set.range emb ∧ t ∈ Tset),
            (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
              ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t)) +
          (∑ t ∈ Finset.univ.filter (fun t => t ∈ Set.range emb ∧ t ∉ Tset),
            (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
              ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t)) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· ∈ Set.range emb))
          (· ∈ Tset) _]
        simp only [Finset.filter_filter]
      have hTif : (∑ t ∈ Finset.univ.filter (· ∈ Tset),
            (if t ∈ Set.range emb then m else 0) • (K.cellLattice c)
              (primitiveGenerator (Δ.fan c).lattice
                ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t)) =
          m • (∑ t ∈ Finset.univ.filter (fun t => t ∈ Set.range emb ∧ t ∈ Tset),
            (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
              ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t)) := by
        calc (∑ t ∈ Finset.univ.filter (· ∈ Tset),
              (if t ∈ Set.range emb then m else 0) • (K.cellLattice c)
                (primitiveGenerator (Δ.fan c).lattice
                  ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t))
            = ∑ t ∈ Finset.univ.filter (· ∈ Tset),
              (if t ∈ Set.range emb then m • (K.cellLattice c)
                (primitiveGenerator (Δ.fan c).lattice
                  ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t) else 0) := by
              apply Finset.sum_congr rfl
              intro t _
              by_cases htr : t ∈ Set.range emb <;> simp [htr]
          _ = ∑ t ∈ Finset.univ.filter (fun t => t ∈ Set.range emb ∧ t ∈ Tset),
              m • (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t) := by
              rw [← Finset.sum_filter, Finset.filter_filter]
              refine Finset.sum_congr (s₂ := Finset.univ.filter
                (fun t => t ∈ Set.range emb ∧ t ∈ Tset)) ?_ (fun t _ => rfl)
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact and_comm
          _ = m • (∑ t ∈ Finset.univ.filter (fun t => t ∈ Set.range emb ∧ t ∈ Tset),
              (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t)) :=
              (Finset.smul_sum ..).symm
      calc v = ∑ t, Δ.starCoeff hΔ c σ hσmem t v • (K.cellLattice c)
              (primitiveGenerator (Δ.fan c).lattice
                ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t) := hspec.2.symm
        _ = (∑ t ∈ Finset.univ.filter (· ∈ Tset), Δ.starCoeff hΔ c σ hσmem t v •
              (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t)) +
            m • (∑ t ∈ Finset.univ.filter (fun t => t ∈ Set.range emb ∧ t ∉ Tset),
              (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t)) := by
            rw [hsplit1, hsplit2]
        _ = m • (∑ ρ : ToricRay (Δ.starCopyCone hcell), (K.cellLattice c)
              (primitiveGenerator (Δ.fan c).lattice ((Δ.fan c).isToricCone hστmem) ρ)) +
            ∑ t ∈ Finset.univ.filter (· ∈ Tset),
              (Δ.starCoeff hΔ c σ hσmem t v - (if t ∈ Set.range emb then m else 0)) •
                (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                  ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t) := by
            rw [huτeq, hrangeT, smul_add]
            have hsub_eq : (∑ t ∈ Finset.univ.filter (· ∈ Tset),
                  (Δ.starCoeff hΔ c σ hσmem t v - (if t ∈ Set.range emb then m else 0)) •
                    (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                      ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t)) =
                (∑ t ∈ Finset.univ.filter (· ∈ Tset), Δ.starCoeff hΔ c σ hσmem t v •
                    (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                      ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t)) -
                  (∑ t ∈ Finset.univ.filter (· ∈ Tset),
                    (if t ∈ Set.range emb then m else 0) • (K.cellLattice c)
                      (primitiveGenerator (Δ.fan c).lattice
                        ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) t)) := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro t _
              exact sub_smul _ _ _
            rw [hsub_eq, hTif]
            abel
    rw [hveq]
    apply add_mem
    · exact σ'v.smul_mem hm0 huτ
    · apply sum_mem
      intro t ht
      have htT : t ∈ Tset := (Finset.mem_filter.1 ht).2
      refine σ'v.smul_mem ?_ ((Finset.mem_filter.1 (Finset.mem_filter.1 ht).2).2)
      by_cases htr : t ∈ Set.range emb
      · rw [ite_eq_left htr]
        exact sub_nonneg.mpr (hmRT t htr htT)
      · rw [ite_eq_right htr, sub_zero]
        exact (Δ.starCoeff_spec hΔ c σ hσmem hv).1 t
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  set l : (K.rays c → ℝ) →ₗ[ℝ] ℝ := ∑ t : ToricRay σ,
    (if t ∈ Tset then (0 : ℝ) else if t ∈ Set.range emb then (1 / (d : ℝ)) else 1) •
      Δ.coeffForm bσ t with hldef
  have hl_apply : ∀ v : K.rays c → ℝ, l v =
      ∑ t : ToricRay σ, (if t ∈ Tset then (0 : ℝ)
        else if t ∈ Set.range emb then (1 / (d : ℝ)) else 1) *
        Δ.coeffForm bσ t v := by
    intro v
    rw [hldef, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro t _
    rw [LinearMap.smul_apply, smul_eq_mul]
  have hw_nonneg : ∀ t : ToricRay σ, 0 ≤
      (if t ∈ Tset then (0 : ℝ) else if t ∈ Set.range emb then (1 / (d : ℝ)) else 1) := by
    intro t
    split_ifs <;> positivity
  have hl_split : ∀ v ∈ σ, l v =
      (1 / (d : ℝ)) * (∑ t ∈ Rset, Δ.starCoeff hΔ c σ hσmem t v) +
        ∑ t ∈ Finset.univ.filter (fun t => t ∉ Tset ∧ t ∉ Set.range emb),
          Δ.starCoeff hΔ c σ hσmem t v := by
    intro v hv
    have hcf : ∀ t : ToricRay σ, Δ.coeffForm bσ t v =
        Δ.starCoeff hΔ c σ hσmem t v :=
      fun t => Δ.coeffForm_of_mem hΔ hσmem bσ hbσ t hv
    calc l v = ∑ t : ToricRay σ, (if t ∈ Tset then (0 : ℝ)
            else if t ∈ Set.range emb then (1 / (d : ℝ)) else 1) *
            Δ.starCoeff hΔ c σ hσmem t v := by
          rw [hl_apply]
          apply Finset.sum_congr rfl
          intro t _
          rw [hcf t]
      _ = (∑ t ∈ Finset.univ.filter (· ∈ Tset), (if t ∈ Tset then (0 : ℝ)
            else if t ∈ Set.range emb then (1 / (d : ℝ)) else 1) *
            Δ.starCoeff hΔ c σ hσmem t v) +
          (∑ t ∈ Finset.univ.filter (fun t => t ∉ Tset),
            (if t ∈ Tset then (0 : ℝ) else if t ∈ Set.range emb then (1 / (d : ℝ)) else 1) *
            Δ.starCoeff hΔ c σ hσmem t v) :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Tset) _).symm
      _ = (1 / (d : ℝ)) * (∑ t ∈ Rset, Δ.starCoeff hΔ c σ hσmem t v) +
          ∑ t ∈ Finset.univ.filter (fun t => t ∉ Tset ∧ t ∉ Set.range emb),
            Δ.starCoeff hΔ c σ hσmem t v := by
          have hT0 : (∑ t ∈ Finset.univ.filter (· ∈ Tset),
              (if t ∈ Tset then (0 : ℝ) else if t ∈ Set.range emb then (1 / (d : ℝ)) else 1) *
              Δ.starCoeff hΔ c σ hσmem t v) = 0 := by
            apply Finset.sum_eq_zero
            intro t ht
            have htT : t ∈ Tset := (Finset.mem_filter.1 ht).2
            simp [htT]
          rw [hT0, zero_add]
          calc (∑ t ∈ Finset.univ.filter (fun t => t ∉ Tset),
                (if t ∈ Tset then (0 : ℝ) else if t ∈ Set.range emb then (1 / (d : ℝ)) else 1) *
                Δ.starCoeff hΔ c σ hσmem t v)
              = ∑ t ∈ Finset.univ.filter (fun t => t ∉ Tset),
                (if t ∈ Set.range emb then (1 / (d : ℝ)) else 1) *
                Δ.starCoeff hΔ c σ hσmem t v := by
                apply Finset.sum_congr rfl
                intro t ht
                have htT : t ∉ Tset := (Finset.mem_filter.1 ht).2
                simp [htT]
            _ = (∑ t ∈ Finset.univ.filter (fun t => t ∈ Set.range emb ∧ t ∉ Tset),
                  (1 / (d : ℝ)) * Δ.starCoeff hΔ c σ hσmem t v) +
                (∑ t ∈ Finset.univ.filter (fun t => t ∉ Tset ∧ t ∉ Set.range emb),
                  Δ.starCoeff hΔ c σ hσmem t v) := by
                rw [← Finset.sum_filter_add_sum_filter_not
                  (Finset.univ.filter (fun t => t ∉ Tset)) (· ∈ Set.range emb)
                  (fun t => (if t ∈ Set.range emb then (1 / (d : ℝ)) else 1) *
                    Δ.starCoeff hΔ c σ hσmem t v)]
                congr 1
                · rw [Finset.filter_filter]
                  refine Finset.sum_congr (s₂ := Finset.univ.filter
                    (fun t => t ∈ Set.range emb ∧ t ∉ Tset)) ?_ (fun t ht => ?_)
                  · ext t
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    exact and_comm
                  · have htr : t ∈ Set.range emb := (Finset.mem_filter.1 ht).2.1
                    simp [htr]
                · rw [Finset.filter_filter]
                  apply Finset.sum_congr rfl
                  intro t ht
                  have htr : t ∉ Set.range emb := (Finset.mem_filter.1 ht).2.2
                  simp [htr]
            _ = (1 / (d : ℝ)) * (∑ t ∈ Rset, Δ.starCoeff hΔ c σ hσmem t v) +
                (∑ t ∈ Finset.univ.filter (fun t => t ∉ Tset ∧ t ∉ Set.range emb),
                  Δ.starCoeff hΔ c σ hσmem t v) := by
                rw [← hRdef, Finset.mul_sum]
  have havg : ∀ v ∈ σ, Δ.starCopyCone hcell ≤ Δ.leastConeOf c v →
      Δ.starHat hΔ c₀ τ hτne c v ≤
        (1 / (d : ℝ)) * (∑ t ∈ Rset, Δ.starCoeff hΔ c σ hσmem t v) := by
    intro v hv hle
    have hχle := ((hχ v hv).1 hle).1
    have hcard : (d : ℝ) * Δ.starHat hΔ c₀ τ hτne c v ≤
        ∑ t ∈ Rset, Δ.starCoeff hΔ c σ hσmem t v := by
      have h1 := Finset.card_nsmul_le_sum Rset (fun t => Δ.starCoeff hΔ c σ hσmem t v)
        (Δ.starHat hΔ c₀ τ hτne c v)
        (fun t ht => hχle t (Finset.mem_filter.1 ht).2.1)
      rwa [← hddef, nsmul_eq_mul] at h1
    calc Δ.starHat hΔ c₀ τ hτne c v
        = (1 / (d : ℝ)) * ((d : ℝ) * Δ.starHat hΔ c₀ τ hτne c v) := by
          rw [one_div, ← mul_assoc, inv_mul_cancel₀ hdne, one_mul]
      _ ≤ (1 / (d : ℝ)) * (∑ t ∈ Rset, Δ.starCoeff hΔ c σ hσmem t v) :=
          mul_le_mul_of_nonneg_left hcard (by positivity)
  refine ⟨σ, l, hσmem, hσ'le, ?_, ?_, ?_, ?_⟩
  · intro v hv
    by_cases hle : Δ.starCopyCone hcell ≤ Δ.leastConeOf c v
    · rw [hl_split v hv]
      have hout : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t => t ∉ Tset ∧ t ∉ Set.range emb),
          Δ.starCoeff hΔ c σ hσmem t v :=
        Finset.sum_nonneg fun t _ => (Δ.starCoeff_spec hΔ c σ hσmem hv).1 t
      have havgv := havg v hv hle
      linarith
    · rw [(hχ v hv).2 hle, hl_split v hv]
      have hout : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t => t ∉ Tset ∧ t ∉ Set.range emb),
          Δ.starCoeff hΔ c σ hσmem t v :=
        Finset.sum_nonneg fun t _ => (Δ.starCoeff_spec hΔ c σ hσmem hv).1 t
      have havg0 : 0 ≤ (1 / (d : ℝ)) * (∑ t ∈ Rset, Δ.starCoeff hΔ c σ hσmem t v) :=
        mul_nonneg (by positivity)
          (Finset.sum_nonneg fun t _ => (Δ.starCoeff_spec hΔ c σ hσmem hv).1 t)
      linarith
  · intro v hv
    obtain ⟨m, hm0, hmR, hmRT, hmout⟩ := hpattern v hv
    have hlm : l v = m := by
      rw [hl_split v (hσ'le hv)]
      have hsumR : (∑ t ∈ Rset, Δ.starCoeff hΔ c σ hσmem t v) = (d : ℝ) * m := by
        rw [Finset.sum_eq_card_nsmul (fun t ht =>
          hmR t (Finset.mem_filter.1 ht).2.1 (Finset.mem_filter.1 ht).2.2), nsmul_eq_mul,
          ← hddef]
      have hsumout : (∑ t ∈ Finset.univ.filter (fun t => t ∉ Tset ∧ t ∉ Set.range emb),
          Δ.starCoeff hΔ c σ hσmem t v) = 0 :=
        Finset.sum_eq_zero fun t ht =>
          hmout t (Finset.mem_filter.1 ht).2.1 (Finset.mem_filter.1 ht).2.2
      rw [hsumR, hsumout, add_zero, one_div, ← mul_assoc, inv_mul_cancel₀ hdne, one_mul]
    have hχm : Δ.starHat hΔ c₀ τ hτne c v = m := by
      by_cases hle : Δ.starCopyCone hcell ≤ Δ.leastConeOf c v
      · obtain ⟨t0, ht0range, hχt0⟩ := ((hχ v (hσ'le hv)).1 hle).2
        obtain ⟨t1, ht1⟩ := Finset.card_pos.mp hdpos
        have ht1range : t1 ∈ Set.range emb := (Finset.mem_filter.1 ht1).2.1
        have ht1T : t1 ∉ Tset := (Finset.mem_filter.1 ht1).2.2
        have hχle1 := ((hχ v (hσ'le hv)).1 hle).1 t1 ht1range
        rw [hmR t1 ht1range ht1T] at hχle1
        by_cases ht0T : t0 ∈ Tset
        · have h2 := hmRT t0 ht0range ht0T
          linarith
        · rw [hmR t0 ht0range ht0T] at hχt0
          exact hχt0
      · rw [(hχ v (hσ'le hv)).2 hle]
        by_contra hne
        have hmpos : 0 < m := lt_of_le_of_ne hm0 hne
        have hvsupp' : v ∈ (Δ.fan c).support :=
          (Δ.fan c).mem_support.2 ⟨σ, hσmem, hσ'le hv⟩
        have hδleσ' : Δ.leastConeOf c v ≤ σ :=
          (Δ.leastConeOf_spec c hvsupp').2.2 σ hσmem (hσ'le hv)
        have hgenδ : ∀ ρ : ToricRay (Δ.starCopyCone hcell),
            (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
              ((Δ.fan c).isToricCone hστmem) ρ) ∈ Δ.leastConeOf c v := by
          intro ρ
          have hcoeffpos : 0 < Δ.starCoeff hΔ c σ hσmem (emb ρ) v := by
            by_cases hT : emb ρ ∈ Tset
            · exact lt_of_lt_of_le hmpos (hmRT (emb ρ) ⟨ρ, rfl⟩ hT)
            · rw [hmR (emb ρ) ⟨ρ, rfl⟩ hT]
              exact hmpos
          by_cases hv0 : v = 0
          · subst hv0
            rw [← Δ.coeffForm_of_mem hΔ hσmem bσ hbσ (emb ρ) (zero_mem σ)] at hcoeffpos
            simp at hcoeffpos
          · have hleastne : Δ.leastConeOf c v ≠ ⊥ := by
              intro hb
              apply hv0
              have h1 := (Δ.leastConeOf_spec c hvsupp').2.1
              rw [hb] at h1
              simpa using h1
            obtain ⟨ρτ⟩ := exists_toricRay_of_ne_bot (Δ.fan c).lattice
              ((Δ.fan c).isToricCone (Δ.leastConeOf_spec c hvsupp').1) hleastne
            haveI : Finite (ToricRay (Δ.leastConeOf c v)) :=
              ToricRay.finite_of_fg ((Δ.fan c).isToricCone
                (Δ.leastConeOf_spec c hvsupp').1).fg
            haveI : Fintype (ToricRay (Δ.leastConeOf c v)) := Fintype.ofFinite _
            have hmemrange : emb ρ ∈ Set.range (ToricRay.faceEmbedding
                ((Δ.fan c).isFaceOf_of_le hσmem (Δ.leastConeOf_spec c hvsupp').1 hδleσ')) := by
              by_contra hrange
              have h0 := (Δ.starCoeff_eq_of_isFaceOf hΔ hσmem
                (Δ.leastConeOf_spec c hvsupp').1
                ((Δ.fan c).isFaceOf_of_le hσmem (Δ.leastConeOf_spec c hvsupp').1 hδleσ')
                (Δ.leastConeOf_spec c hvsupp').2.1 ρτ).2 (emb ρ) hrange
              exact (ne_of_gt hcoeffpos) h0
            obtain ⟨ρ', hρ'⟩ := hmemrange
            have e1 : (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                  ((Δ.fan c).isToricCone hστmem) ρ) =
                (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                  ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone) (emb ρ)) :=
              congrArg _ (primitiveGenerator_faceEmbedding _ _ _ ρ).symm
            rw [e1, ← hρ']
            have e2 : (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                  ((Fan.isRegular_iff.1 (hΔ c) σ hσmem).toIsToricCone)
                  (ToricRay.faceEmbedding
                    ((Δ.fan c).isFaceOf_of_le hσmem (Δ.leastConeOf_spec c hvsupp').1 hδleσ') ρ')) =
                (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                  (((Δ.fan c).isToricCone hσmem).of_isFaceOf
                    ((Δ.fan c).isFaceOf_of_le hσmem (Δ.leastConeOf_spec c hvsupp').1 hδleσ')) ρ') :=
              congrArg _ (primitiveGenerator_faceEmbedding _ _ _ ρ')
            rw [e2]
            exact ρ'.val.toPointedCone_le (primitiveGenerator_mem _ _ ρ')
        apply hle
        intro x hx
        rw [← ((Δ.fan c).isToricCone hστmem).hull_primitiveGenerator
          (Δ.fan c).lattice] at hx
        rw [← Set.image_univ, Set.image_image] at hx
        obtain ⟨cf, -, hcnn, hcf⟩ := (PointedCone.mem_hull_image_iff_sum).1 hx
        rw [← hcf]
        apply sum_mem
        intro ρ _
        exact (Δ.leastConeOf c v).smul_mem (hcnn ρ) (hgenδ ρ)
    rw [hχm, hlm]
  · intro v hv hχl
    by_cases hle : Δ.starCopyCone hcell ≤ Δ.leastConeOf c v
    · obtain ⟨hχle, hχex⟩ := (hχ v hv).1 hle
      obtain ⟨t0, ht0range, hχt0⟩ := hχex
      have hsplit := hl_split v hv
      rw [← hχl] at hsplit
      have havgv := havg v hv hle
      have houtnn : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t => t ∉ Tset ∧ t ∉ Set.range emb),
          Δ.starCoeff hΔ c σ hσmem t v :=
        Finset.sum_nonneg fun t _ => (Δ.starCoeff_spec hΔ c σ hσmem hv).1 t
      have hout0 : (∑ t ∈ Finset.univ.filter (fun t => t ∉ Tset ∧ t ∉ Set.range emb),
          Δ.starCoeff hΔ c σ hσmem t v) = 0 := by linarith
      have havg_eq : (1 / (d : ℝ)) * (∑ t ∈ Rset, Δ.starCoeff hΔ c σ hσmem t v) =
          Δ.starHat hΔ c₀ τ hτne c v := by linarith
      have hcoeffR : ∀ t ∈ Rset, Δ.starCoeff hΔ c σ hσmem t v =
          Δ.starHat hΔ c₀ τ hτne c v := by
        have hSum : (∑ t ∈ Rset, Δ.starCoeff hΔ c σ hσmem t v) =
            (d : ℝ) * Δ.starHat hΔ c₀ τ hτne c v := by
          have h2 := congrArg (fun y : ℝ => (d : ℝ) * y) havg_eq
          simp only [one_div, ← mul_assoc, mul_inv_cancel₀ hdne, one_mul] at h2
          exact h2
        have hsum0 : (∑ t ∈ Rset, (Δ.starCoeff hΔ c σ hσmem t v -
            Δ.starHat hΔ c₀ τ hτne c v)) = 0 := by
          rw [Finset.sum_sub_distrib, hSum, Finset.sum_const, ← hddef, nsmul_eq_mul, sub_self]
        intro t ht
        have hnn : ∀ x ∈ Rset, 0 ≤ Δ.starCoeff hΔ c σ hσmem x v -
            Δ.starHat hΔ c₀ τ hτne c v :=
          fun x hx => sub_nonneg.mpr (hχle x (Finset.mem_filter.1 hx).2.1)
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum0 t ht
        linarith
      apply hmem_of_pattern v hv (Δ.starHat hΔ c₀ τ hτne c v)
      · intro t htT htrange
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (fun x _ => (Δ.starCoeff_spec hΔ c σ hσmem hv).1 x)).1 hout0 t
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, htT, htrange⟩)
      · intro t htrange htT
        exact hcoeffR t (Finset.mem_filter.2 ⟨Finset.mem_univ _, htrange, htT⟩)
      · intro t htrange _
        exact hχle t htrange
    · rw [(hχ v hv).2 hle] at hχl
      have hcoeff0_of_l0 : ∀ t, t ∉ Tset → Δ.starCoeff hΔ c σ hσmem t v = 0 := by
        intro t htT
        have hsum0 : (∑ t : ToricRay σ, (if t ∈ Tset then (0 : ℝ)
            else if t ∈ Set.range emb then (1 / (d : ℝ)) else 1) *
            Δ.starCoeff hΔ c σ hσmem t v) = 0 := by
          calc (∑ t : ToricRay σ, (if t ∈ Tset then (0 : ℝ)
                else if t ∈ Set.range emb then (1 / (d : ℝ)) else 1) *
                Δ.starCoeff hΔ c σ hσmem t v)
              = l v := by
                rw [hl_apply]
                apply Finset.sum_congr rfl
                intro t _
                rw [Δ.coeffForm_of_mem hΔ hσmem bσ hbσ t hv]
            _ = 0 := hχl.symm
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (fun t _ => mul_nonneg (hw_nonneg t)
            ((Δ.starCoeff_spec hΔ c σ hσmem hv).1 t))).1 hsum0 t (Finset.mem_univ t)
        by_cases htr : t ∈ Set.range emb
        · simp only [htT, htr, if_false, if_true] at hterm
          exact (mul_eq_zero.mp hterm).resolve_left (one_div_ne_zero hdne)
        · simpa [htT, htr] using hterm
      apply hmem_of_pattern v hv 0
      · intro t htT _
        exact hcoeff0_of_l0 t htT
      · intro t _ htT
        exact hcoeff0_of_l0 t htT
      · intro t _ _
        exact (Δ.starCoeff_spec hΔ c σ hσmem hv).1 t
  · intro n
    have hkOf : ∀ t : ToricRay σ, ∃ k : ℤ, Δ.coeffForm bσ t
        ((K.cellLattice c) n) = (k : ℝ) :=
      fun t => Δ.coeffForm_int bσ t n
    choose kOf hkOf using hkOf
    refine ⟨∑ t, ((if t ∈ Tset then (0 : ℤ)
      else if t ∈ Set.range emb then ((M / d : ℕ) : ℤ) else (M : ℤ)) * kOf t), ?_⟩
    rw [hl_apply, Finset.mul_sum, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [hkOf t]
    by_cases htT : t ∈ Tset
    · simp [htT]
    · by_cases htr : t ∈ Set.range emb
      · simp only [htT, htr, if_false, if_true, Int.cast_natCast, Int.cast_mul,
          Nat.cast_div hdvd hdne]
        ring
      · simp only [htT, htr, if_false]
        push_cast
        ring

/-- Barrier support function at any cone of a smooth star subdivision. -/
theorem ConeComplex.Subdivision.barrier {K : ConeComplex.{u}} {Δ Δ' : K.Subdivision}
    (hΔ : ∀ c, (Δ.fan c).IsRegular)
    {c₀ : K.Cell} {τ : PointedCone ℝ (K.rays c₀ → ℝ)} (hτmem : τ ∈ (Δ.fan c₀).cones)
    (hτne : τ ≠ ⊥) (hτpos : ∃ v ∈ τ, ∀ r, 0 < v r)
    (hAt : Δ'.IsSmoothStarSubdivisionAt Δ hΔ c₀ τ hτmem hτne hτpos)
    {M : ℕ} (hMpos : 0 < M) (hM : ∀ d : ℕ, 0 < d → d ≤ Nat.card (ToricRay τ) → d ∣ M)
    (c : K.Cell) (σ' : (Δ'.fan c).cones) :
    ∃ (σ : PointedCone ℝ (K.rays c → ℝ)) (l : (K.rays c → ℝ) →ₗ[ℝ] ℝ),
      σ ∈ (Δ.fan c).cones ∧ σ'.val ≤ σ ∧
      (∀ v ∈ σ, Δ.starHat hΔ c₀ τ hτne c v ≤ l v) ∧
      (∀ v ∈ σ'.val, Δ.starHat hΔ c₀ τ hτne c v = l v) ∧
      (∀ v ∈ σ, Δ.starHat hΔ c₀ τ hτne c v = l v → v ∈ σ'.val) ∧
      (∀ n : K.rays c → ℤ, ∃ k : ℤ, (M : ℝ) * (l ((K.cellLattice c) n)) = (k : ℝ)) := by
  classical
  obtain ⟨σ'v, hσ'vΔ'⟩ := σ'
  obtain ⟨-, -, -, -, -, hmonoK, -, -⟩ := PreConeComplex.isRegular_iff.1 K.isRegular
  have hAt' := (ConeComplex.Subdivision.isSmoothStarSubdivisionAt_iff hΔ c₀ τ hτmem hτne
    hτpos).1 hAt
  by_cases hcell : Δ.IsStarCopyCell c₀ τ c
  · have hστmem : Δ.starCopyCone hcell ∈ (Δ.fan c).cones := Δ.starCopyCone_mem hcell
    obtain ⟨-, hστsupp, hhστ, hhmap⟩ := Δ.starCopyCone_isStarCopy hcell
    have hinc : K.rays c₀ ⊆ K.rays c := hmonoK _ _ hcell.1
    have hfanSTR : Δ'.fan c = (Δ.fan c).starSubdivisionAlong (hΔ c) hστmem := by
      refine (hAt' c).1 hinc hcell.1 _ hστmem hστsupp ?_
      have hincl : Set.inclusion hinc = Set.inclusion hhστ := by
        funext ⟨x, hx⟩
        rfl
      rw [hincl]
      exact hhmap
    have hσ'memSTR : σ'v ∈ ((Δ.fan c).starSubdivisionAlong (hΔ c) hστmem).cones := by
      have h2 := hσ'vΔ'
      rwa [hfanSTR] at h2
    by_cases hσ'Δ : σ'v ∈ (Δ.fan c).cones
    · by_cases hστle : Δ.starCopyCone hcell ≤ σ'v
      · rcases (Fan.mem_starSubdivisionAlong_cones (Δ.fan c) (hΔ c) hστmem).1 hσ'memSTR with
          ⟨h1, h2⟩ | ⟨σ₀, hσ₀mem, hστσ₀, hσ'piece⟩
        · exact absurd hστle h2
        · obtain ⟨S, ⟨ρ₀A, hρ₀A, hρ₀S⟩, hSeq⟩ := (Fan.mem_starSubdivision_cones _ _ _).1 hσ'piece
          haveI : Finite (ToricRay σ₀) :=
            ToricRay.finite_of_fg ((Δ.fan c).isToricCone hσ₀mem).fg
          haveI : Fintype (ToricRay σ₀) := Fintype.ofFinite _
          haveI : Finite (ToricRay (Δ.starCopyCone hcell)) :=
            ToricRay.finite_of_fg ((Δ.fan c).isToricCone hστmem).fg
          haveI : Fintype (ToricRay (Δ.starCopyCone hcell)) := Fintype.ofFinite _
          obtain ⟨l₀, b₀, hb₀⟩ := TauCeti.Toric.IsRegularCone.exists_basis_sum
            (TauCeti.Toric.Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem)
          obtain ⟨ρ₀τ, hρ₀τ⟩ : ∃ ρτ : ToricRay (Δ.starCopyCone hcell),
              ToricRay.faceEmbedding ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀) ρτ = ρ₀A := by
            have hle : ρ₀A.toPointedCone ≤ Δ.starCopyCone hcell :=
              (ToricRay.mem_faceFinset _ _).1 hρ₀A
            have hmem : ρ₀A ∈ Set.range (ToricRay.faceEmbedding
                ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)) :=
              (congrArg (fun s : Set (ToricRay σ₀) => ρ₀A ∈ s)
                (ToricRay.range_faceEmbedding _)).mpr hle
            obtain ⟨ρτ, hρτ⟩ := hmem
            exact ⟨ρτ, hρτ⟩
          have hsub : ∀ ρ₁ ρ₂ : ToricRay (Δ.starCopyCone hcell), ρ₁ = ρ₂ := by
            intro ρ₁ ρ₂
            have key : ∀ ρ : ToricRay (Δ.starCopyCone hcell), ρ = ρ₀τ := by
              intro ρ
              by_contra hne
              have hv0σ' : (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                  ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone)
                  (ToricRay.faceEmbedding
                    ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀) ρ₀τ)) ∈ σ'v := by
                have e1 : (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                    ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone)
                    (ToricRay.faceEmbedding
                      ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀) ρ₀τ)) =
                  (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                    ((Δ.fan c).isToricCone hστmem) ρ₀τ) :=
                  congrArg _ (primitiveGenerator_faceEmbedding _ _ _ ρ₀τ)
                rw [e1]
                exact hστle (ρ₀τ.val.toPointedCone_le (primitiveGenerator_mem _ _ ρ₀τ))
              have hv0cone : (K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                  ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone)
                  (ToricRay.faceEmbedding
                    ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀) ρ₀τ)) ∈
                  starSubdivisionCone (Δ.fan c).lattice
                    (ToricRay.faceFinset ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)
                      ((Δ.fan c).isToricCone hστmem).fg)
                    ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone) S := by
                rwa [hSeq]
              obtain ⟨copt, hcopt0, hcoptnn, hcopt⟩ :=
                Δ.coeffForm_starSubdivisionCone hΔ hσ₀mem b₀ hb₀ hv0cone
              have hmemA : ∀ ρ' : ToricRay (Δ.starCopyCone hcell),
                  ToricRay.faceEmbedding
                      ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀) ρ' ∈
                    ToricRay.faceFinset ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)
                      ((Δ.fan c).isToricCone hστmem).fg :=
                fun ρ' => ToricRay.faceEmbedding_mem_faceFinset _ _ _
              have hcf1 : Δ.coeffForm b₀
                  (ToricRay.faceEmbedding
                    ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀) ρ₀τ)
                  ((K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                    ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone)
                    (ToricRay.faceEmbedding
                      ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀) ρ₀τ))) = 1 := by
                simp only [Δ.coeffForm_gen hΔ hσ₀mem b₀ hb₀, eq_self_iff_true, ite_true]
              have hs0 : copt (some (ToricRay.faceEmbedding
                  ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀) ρ₀τ)) = 0 := by
                apply hcopt0
                rw [hρ₀τ]
                exact hρ₀S
              have hcn : copt none = 1 := by
                have h1 := hcopt (ToricRay.faceEmbedding
                  ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀) ρ₀τ)
                rw [hcf1, hs0] at h1
                simpa [hmemA ρ₀τ] using h1.symm
              have hcf0 : Δ.coeffForm b₀
                  (ToricRay.faceEmbedding
                    ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀) ρ)
                  ((K.cellLattice c) (primitiveGenerator (Δ.fan c).lattice
                    ((Fan.isRegular_iff.1 (hΔ c) σ₀ hσ₀mem).toIsToricCone)
                    (ToricRay.faceEmbedding
                      ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀) ρ₀τ))) = 0 := by
                rw [Δ.coeffForm_gen hΔ hσ₀mem b₀ hb₀]
                exact ite_eq_right (fun hh => hne
                  ((ToricRay.faceEmbedding
                    ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀)).injective hh).symm)
              have h2 := hcopt (ToricRay.faceEmbedding
                ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀) ρ)
              rw [hcf0, hcn] at h2
              simp only [hmemA ρ, if_true, mul_one] at h2
              have hnn := hcoptnn (some (ToricRay.faceEmbedding
                ((Δ.fan c).isFaceOf_of_le hσ₀mem hστmem hστσ₀) ρ))
              linarith
            exact (key ρ₁).trans (key ρ₂).symm
          obtain ⟨ρ₀star⟩ := exists_toricRay_of_ne_bot (Δ.fan c).lattice
            ((Δ.fan c).isToricCone hστmem) (Δ.starCopyCone_ne_bot hτne hcell)
          exact Δ.barrier_ray hΔ hτmem hτne hτpos hAt hM hcell ⟨σ'v, hσ'vΔ'⟩ hσ'Δ hστle hsub
            ρ₀star
      · refine ⟨σ'v, 0, hσ'Δ, le_refl _, ?_, ?_, ?_, ?_⟩
        · intro v hv
          have hvsupp : v ∈ (Δ.fan c).support := (Δ.fan c).mem_support.2 ⟨σ'v, hσ'Δ, hv⟩
          have hχ0 : Δ.starHat hΔ c₀ τ hτne c v = 0 := by
            apply Δ.starHat_of_not_le hΔ hτne hcell hvsupp
            intro hle
            exact hστle (le_trans hle ((Δ.leastConeOf_spec c hvsupp).2.2 _ hσ'Δ hv))
          rw [hχ0]
          simp
        · intro v hv
          have hvsupp : v ∈ (Δ.fan c).support := (Δ.fan c).mem_support.2 ⟨σ'v, hσ'Δ, hv⟩
          have hχ0 : Δ.starHat hΔ c₀ τ hτne c v = 0 := by
            apply Δ.starHat_of_not_le hΔ hτne hcell hvsupp
            intro hle
            exact hστle (le_trans hle ((Δ.leastConeOf_spec c hvsupp).2.2 _ hσ'Δ hv))
          rw [hχ0]
          simp
        · intro v hv _
          exact hv
        · intro n
          exact ⟨0, by simp⟩
    · exact Δ.barrier_star hΔ hτmem hτne hτpos hAt hMpos hM hcell ⟨σ'v, hσ'vΔ'⟩ hσ'Δ
  · have hfanΔ : Δ'.fan c = Δ.fan c := by
      apply (hAt' c).2
      rintro ⟨h, hface, σ, hσmem, hsupp, hmap⟩
      exact hcell ⟨hface, σ, hσmem, hsupp, h, hmap⟩
    refine ⟨σ'v, 0, ?_, le_refl _, ?_, ?_, ?_, ?_⟩
    · have h2 := hσ'vΔ'
      rwa [hfanΔ] at h2
    · intro v hv
      rw [Δ.starHat_of_not_isStarCopyCell hΔ hτne hcell]
      simp
    · intro v hv
      rw [Δ.starHat_of_not_isStarCopyCell hΔ hτne hcell]
      simp
    · intro v hv _
      exact hv
    · intro n
      exact ⟨0, by simp⟩

/-- A smooth star subdivision of a projective subdivision is projective. -/
theorem ConeComplex.Subdivision.IsProjective.of_isSmoothStarSubdivision
    {K : ConeComplex.{u}} {Δ Δ' : K.Subdivision}
    (hΔ : ∀ c, (Δ.fan c).IsRegular) (hproj : Δ.IsProjective)
    (hstar : Δ'.IsSmoothStarSubdivision Δ hΔ) : Δ'.IsProjective := by
  classical
  obtain ⟨c₀, τ, hτmem, hτne, hτpos, hAt⟩ :=
    (ConeComplex.Subdivision.isSmoothStarSubdivision_iff hΔ).1 hstar
  obtain ⟨ψ, hψcompat, hψspec⟩ := (ConeComplex.Subdivision.isProjective_iff Δ).1 hproj
  choose mOf hmOf_int hmOf_spec using hψspec
  have hAt' := (ConeComplex.Subdivision.isSmoothStarSubdivisionAt_iff hΔ c₀ τ hτmem hτne
    hτpos).1 hAt
  obtain ⟨hfinC, hfinR, -, -, -, hmonoK, -, -⟩ := PreConeComplex.isRegular_iff.1 K.isRegular
  have hΔ' : ∀ c, (Δ'.fan c).IsRegular := by
    intro c
    by_cases hc : Δ.IsStarCopyCell c₀ τ c
    · have hστmem : Δ.starCopyCone hc ∈ (Δ.fan c).cones := Δ.starCopyCone_mem hc
      obtain ⟨-, hστsupp, hhστ, hhmap⟩ := Δ.starCopyCone_isStarCopy hc
      have hinc : K.rays c₀ ⊆ K.rays c := hmonoK _ _ hc.1
      have hfanSTR : Δ'.fan c = (Δ.fan c).starSubdivisionAlong (hΔ c) hστmem := by
        refine (hAt' c).1 hinc hc.1 _ hστmem hστsupp ?_
        have hincl : Set.inclusion hinc = Set.inclusion hhστ := by
          funext ⟨x, hx⟩
          rfl
        rw [hincl]
        exact hhmap
      rw [hfanSTR]
      exact Fan.isRegular_starSubdivisionAlong (Δ.fan c) (hΔ c) hστmem
    · have hfanΔ : Δ'.fan c = Δ.fan c := by
        apply (hAt' c).2
        rintro ⟨h, hface, σ, hσmem, hsupp, hmap⟩
        exact hc ⟨hface, σ, hσmem, hsupp, h, hmap⟩
      rw [hfanΔ]
      exact hΔ c
  set M : ℕ := (Nat.card (ToricRay τ)).factorial with hMdef
  have hMne : (M : ℝ) ≠ 0 := by
    rw [hMdef]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hbar : ∀ (c : K.Cell) (σ' : (Δ'.fan c).cones),
      ∃ (σ : PointedCone ℝ (K.rays c → ℝ)) (l : (K.rays c → ℝ) →ₗ[ℝ] ℝ),
        σ ∈ (Δ.fan c).cones ∧ σ'.val ≤ σ ∧
        (∀ v ∈ σ, Δ.starHat hΔ c₀ τ hτne c v ≤ l v) ∧
        (∀ v ∈ σ'.val, Δ.starHat hΔ c₀ τ hτne c v = l v) ∧
        (∀ v ∈ σ, Δ.starHat hΔ c₀ τ hτne c v = l v → v ∈ σ'.val) ∧
        (∀ n : K.rays c → ℤ, ∃ k : ℤ, (M : ℝ) * (l ((K.cellLattice c) n)) = (k : ℝ)) :=
    fun c σ' => Δ.barrier hΔ hτmem hτne hτpos hAt (M := M)
      (by rw [hMdef]; exact Nat.factorial_pos _)
      (fun d hd0 hdle => by rw [hMdef]; exact Nat.dvd_factorial hd0 hdle) c σ'
  choose σOf lOf hσOfmem hσ'le hbar_le hbar_eq hbar_eqimp hbar_int using hbar
  haveI : Finite K.Cell := hfinC
  haveI : Finite K.Ray := hfinR
  haveI : ∀ c : K.Cell, Finite (Δ'.fan c).cones := fun c => (Δ'.fan c).finite_cones
  haveI : ∀ c : K.Cell, Fintype (Δ'.fan c).cones := fun c => Fintype.ofFinite _
  haveI : ∀ (c : K.Cell) (ρ : (Δ'.fan c).cones), Finite (ToricRay ρ.val) :=
    fun c ρ => ToricRay.finite_of_fg ((Δ'.fan c).isToricCone ρ.2).fg
  haveI : ∀ (c : K.Cell) (ρ : (Δ'.fan c).cones), Fintype (ToricRay ρ.val) :=
    fun c ρ => Fintype.ofFinite _
  haveI : Fintype (Σ (c : K.Cell) (σ' : (Δ'.fan c).cones) (ρ : (Δ'.fan c).cones),
      ToricRay ρ.val) := by
    haveI : Finite (Σ (c : K.Cell) (σ' : (Δ'.fan c).cones) (ρ : (Δ'.fan c).cones),
        ToricRay ρ.val) := inferInstance
    exact Fintype.ofFinite _
  set genPoint : (i : (Σ (c : K.Cell) (σ' : (Δ'.fan c).cones) (ρ : (Δ'.fan c).cones),
      ToricRay ρ.val)) → (K.rays i.1 → ℝ) := fun i =>
    (K.cellLattice i.1) (primitiveGenerator (Δ'.fan i.1).lattice
      ((Δ'.fan i.1).isToricCone i.2.2.1.2) i.2.2.2) with hgenPointdef
  have hgen_mem : ∀ i, genPoint i ∈ i.2.2.1.val := by
    intro i
    exact i.2.2.2.val.toPointedCone_le (primitiveGenerator_mem _ _ _)
  have hgen0 : ∀ i, 0 ≤ genPoint i := by
    intro i
    have hmem : genPoint i ∈ (Δ'.fan i.1).support :=
      (Δ'.fan i.1).mem_support.2 ⟨i.2.2.1.val, i.2.2.1.2, hgen_mem i⟩
    rw [Δ'.support_eq i.1] at hmem
    exact (PointedCone.mem_positive ℝ (K.rays i.1 → ℝ)).mp hmem
  have hdenom : ∀ i, genPoint i ∉ σOf i.1 i.2.1 →
      0 < ψ i.1 (genPoint i) - mOf i.1 (σOf i.1 i.2.1) (hσOfmem i.1 i.2.1) (genPoint i) := by
    intro i hi
    have hspec := hmOf_spec i.1 (σOf i.1 i.2.1) (hσOfmem i.1 i.2.1) (genPoint i) (hgen0 i)
    exact sub_pos.mpr (lt_of_le_of_ne hspec.1 (fun hh => hi (hspec.2.mp hh)))
  set B : ℝ := ∑ i, (if genPoint i ∉ σOf i.1 i.2.1 then
      (M : ℝ) * |Δ.starHat hΔ c₀ τ hτne i.1 (genPoint i) - lOf i.1 i.2.1 (genPoint i)| /
        (ψ i.1 (genPoint i) - mOf i.1 (σOf i.1 i.2.1) (hσOfmem i.1 i.2.1) (genPoint i))
      else 0) with hBdef
  have hterm_nonneg : ∀ i, 0 ≤ (if genPoint i ∉ σOf i.1 i.2.1 then
      (M : ℝ) * |Δ.starHat hΔ c₀ τ hτne i.1 (genPoint i) - lOf i.1 i.2.1 (genPoint i)| /
        (ψ i.1 (genPoint i) - mOf i.1 (σOf i.1 i.2.1) (hσOfmem i.1 i.2.1) (genPoint i))
      else 0) := by
    intro i
    by_cases hi : genPoint i ∉ σOf i.1 i.2.1
    · rw [if_pos hi]
      exact div_nonneg (mul_nonneg (by exact_mod_cast Nat.zero_le M) (abs_nonneg _))
        (le_of_lt (hdenom i hi))
    · rw [if_neg hi]
  obtain ⟨N, hN⟩ := exists_nat_gt B
  refine (ConeComplex.Subdivision.isProjective_iff Δ').2
    ⟨fun c v => (N : ℝ) * ψ c v - (M : ℝ) * Δ.starHat hΔ c₀ τ hτne c v, ?_, ?_⟩
  · intro c d h hface v hv0 hsupp
    dsimp only
    rw [hψcompat c d h hface v hv0 hsupp,
      Δ.starHat_face hΔ hτne hτpos h hface (Pi.le_def.mp hv0) hsupp]
  · intro c σ' hσ'
    refine ⟨(N : ℝ) • mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) -
        (M : ℝ) • lOf c ⟨σ', hσ'⟩, ?_, ?_⟩
    · intro n
      obtain ⟨k₁, hk₁⟩ := hmOf_int c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) n
      obtain ⟨k₂, hk₂⟩ := hbar_int c ⟨σ', hσ'⟩ n
      refine ⟨(N : ℤ) * k₁ - k₂, ?_⟩
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hk₁, hk₂]
      push_cast
      ring
    · intro v hv0
      have hgen : ∀ (ρ : (Δ'.fan c).cones) (r : ToricRay ρ.val),
          0 ≤ (N : ℝ) * (ψ c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) - mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r))) -
            (M : ℝ) * (Δ.starHat hΔ c₀ τ hτne c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) - lOf c ⟨σ', hσ'⟩ ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r))) ∧
          ((N : ℝ) * (ψ c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) - mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r))) -
            (M : ℝ) * (Δ.starHat hΔ c₀ τ hτne c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) - lOf c ⟨σ', hσ'⟩ ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r))) = 0 →
            ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) ∈ σ') := by
        intro ρ r
        have hgen_eq : genPoint ⟨c, ⟨σ', hσ'⟩, ρ, r⟩ = ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) := rfl
        have hgen0r : 0 ≤ ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) := by
          rw [← hgen_eq]
          exact hgen0 ⟨c, ⟨σ', hσ'⟩, ρ, r⟩
        by_cases huσ : ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) ∈ σOf c ⟨σ', hσ'⟩
        · have hψm : ψ c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) = mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) :=
            ((hmOf_spec c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) hgen0r).2.mpr huσ).symm
          have hle := hbar_le c ⟨σ', hσ'⟩ ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) huσ
          constructor
          · rw [hψm]
            have hnn : (0 : ℝ) ≤ (M : ℝ) * (lOf c ⟨σ', hσ'⟩ ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) -
                Δ.starHat hΔ c₀ τ hτne c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r))) :=
              mul_nonneg (by exact_mod_cast Nat.zero_le M) (sub_nonneg.mpr hle)
            simp only [sub_self, mul_zero, zero_sub]
            linarith
          · intro hF
            rw [hψm] at hF
            simp only [sub_self, mul_zero, zero_sub] at hF
            have h1 : (M : ℝ) * (Δ.starHat hΔ c₀ τ hτne c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) -
                lOf c ⟨σ', hσ'⟩ ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r))) = 0 := neg_eq_zero.mp hF
            exact hbar_eqimp c ⟨σ', hσ'⟩ ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) huσ
              (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hMne))
        · have hdenom' : 0 < ψ c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) -
              mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) := by
            rw [← hgen_eq]
            exact hdenom ⟨c, ⟨σ', hσ'⟩, ρ, r⟩ huσ
          have hterm_lt : (M : ℝ) * |Δ.starHat hΔ c₀ τ hτne c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) -
                lOf c ⟨σ', hσ'⟩ ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r))| /
              (ψ c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) - mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r))) < (N : ℝ) := by
            have h1 := Finset.single_le_sum (s := Finset.univ)
              (f := fun i => if genPoint i ∉ σOf i.1 i.2.1 then
                (M : ℝ) * |Δ.starHat hΔ c₀ τ hτne i.1 (genPoint i) -
                  lOf i.1 i.2.1 (genPoint i)| /
                  (ψ i.1 (genPoint i) - mOf i.1 (σOf i.1 i.2.1) (hσOfmem i.1 i.2.1) (genPoint i))
                else 0)
              (fun i _ => hterm_nonneg i) (Finset.mem_univ ⟨c, ⟨σ', hσ'⟩, ρ, r⟩)
            rw [hgen_eq, if_pos huσ] at h1
            exact lt_of_le_of_lt h1 hN
          have hbound : (M : ℝ) * |Δ.starHat hΔ c₀ τ hτne c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) -
                lOf c ⟨σ', hσ'⟩ ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r))| <
              (N : ℝ) * (ψ c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) - mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r))) :=
            (div_lt_iff₀ hdenom').mp hterm_lt
          have hFpos : (N : ℝ) * (ψ c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) -
                mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r))) -
              (M : ℝ) * (Δ.starHat hΔ c₀ τ hτne c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) - lOf c ⟨σ', hσ'⟩ ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r))) > 0 := by
            have habs : Δ.starHat hΔ c₀ τ hτne c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) - lOf c ⟨σ', hσ'⟩ ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) ≤
                |Δ.starHat hΔ c₀ τ hτne c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r)) - lOf c ⟨σ', hσ'⟩ ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone ρ.2) r))| := le_abs_self _
            have hmul := mul_le_mul_of_nonneg_left habs
              (show (0 : ℝ) ≤ (M : ℝ) by exact_mod_cast Nat.zero_le M)
            linarith
          exact ⟨le_of_lt hFpos, fun hF => absurd hF (ne_of_gt hFpos)⟩
      have hvsupp' : v ∈ (Δ'.fan c).support := by
        rw [Δ'.support_eq c]
        exact (PointedCone.mem_positive ℝ (K.rays c → ℝ)).mpr hv0
      have hδv := Δ'.leastConeOf_spec c hvsupp'
      haveI : Finite (ToricRay (Δ'.leastConeOf c v)) :=
        ToricRay.finite_of_fg ((Δ'.fan c).isToricCone hδv.1).fg
      haveI : Fintype (ToricRay (Δ'.leastConeOf c v)) := Fintype.ofFinite _
      have hspecΔ' := Δ'.starCoeff_spec hΔ' c (Δ'.leastConeOf c v) hδv.1 hδv.2.1
      have hL : ∀ x ∈ Δ'.leastConeOf c v,
          (N : ℝ) * (ψ c x - mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) x) -
            (M : ℝ) * (Δ.starHat hΔ c₀ τ hτne c x - lOf c ⟨σ', hσ'⟩ x) =
          ((N : ℝ) • (mOf c (σOf c ⟨Δ'.leastConeOf c v, hδv.1⟩)
              (hσOfmem c ⟨Δ'.leastConeOf c v, hδv.1⟩) -
            mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩)) -
            (M : ℝ) • (lOf c ⟨Δ'.leastConeOf c v, hδv.1⟩ - lOf c ⟨σ', hσ'⟩)) x := by
        intro x hx
        have hx0 : 0 ≤ x := by
          have hmem : x ∈ (Δ'.fan c).support :=
            (Δ'.fan c).mem_support.2 ⟨Δ'.leastConeOf c v, hδv.1, hx⟩
          rw [Δ'.support_eq c] at hmem
          exact (PointedCone.mem_positive ℝ (K.rays c → ℝ)).mp hmem
        have hψx : ψ c x = mOf c (σOf c ⟨Δ'.leastConeOf c v, hδv.1⟩)
            (hσOfmem c ⟨Δ'.leastConeOf c v, hδv.1⟩) x :=
          ((hmOf_spec c (σOf c ⟨Δ'.leastConeOf c v, hδv.1⟩)
            (hσOfmem c ⟨Δ'.leastConeOf c v, hδv.1⟩) x hx0).2.mpr
            (hσ'le c ⟨Δ'.leastConeOf c v, hδv.1⟩ hx)).symm
        have hχx : Δ.starHat hΔ c₀ τ hτne c x =
            lOf c ⟨Δ'.leastConeOf c v, hδv.1⟩ x :=
          hbar_eq c ⟨Δ'.leastConeOf c v, hδv.1⟩ x hx
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [hψx, hχx]
      have hFv : (fun c v => (N : ℝ) * ψ c v - (M : ℝ) * Δ.starHat hΔ c₀ τ hτne c v) c v -
            ((N : ℝ) • mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) -
              (M : ℝ) • lOf c ⟨σ', hσ'⟩) v =
          ∑ r : ToricRay (Δ'.leastConeOf c v),
            Δ'.starCoeff hΔ' c (Δ'.leastConeOf c v) hδv.1 r v *
              ((N : ℝ) * (ψ c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone hδv.1) r)) - mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone hδv.1) r))) -
                (M : ℝ) * (Δ.starHat hΔ c₀ τ hτne c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone hδv.1) r)) - lOf c ⟨σ', hσ'⟩ ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone hδv.1) r)))) := by
        calc (fun c v => (N : ℝ) * ψ c v - (M : ℝ) * Δ.starHat hΔ c₀ τ hτne c v) c v -
              ((N : ℝ) • mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) -
                (M : ℝ) • lOf c ⟨σ', hσ'⟩) v
            = (N : ℝ) * (ψ c v - mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) v) -
              (M : ℝ) * (Δ.starHat hΔ c₀ τ hτne c v - lOf c ⟨σ', hσ'⟩ v) := by
              simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
              ring
          _ = ((N : ℝ) • (mOf c (σOf c ⟨Δ'.leastConeOf c v, hδv.1⟩)
                  (hσOfmem c ⟨Δ'.leastConeOf c v, hδv.1⟩) -
                mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩)) -
                (M : ℝ) • (lOf c ⟨Δ'.leastConeOf c v, hδv.1⟩ - lOf c ⟨σ', hσ'⟩)) v :=
              hL v hδv.2.1
          _ = ∑ r : ToricRay (Δ'.leastConeOf c v),
              Δ'.starCoeff hΔ' c (Δ'.leastConeOf c v) hδv.1 r v *
                (((N : ℝ) • (mOf c (σOf c ⟨Δ'.leastConeOf c v, hδv.1⟩)
                      (hσOfmem c ⟨Δ'.leastConeOf c v, hδv.1⟩) -
                    mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩)) -
                    (M : ℝ) • (lOf c ⟨Δ'.leastConeOf c v, hδv.1⟩ -
                      lOf c ⟨σ', hσ'⟩)) ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone hδv.1) r))) := by
              have key : ∀ L : (K.rays c → ℝ) →ₗ[ℝ] ℝ, L v =
                  ∑ r : ToricRay (Δ'.leastConeOf c v),
                    Δ'.starCoeff hΔ' c (Δ'.leastConeOf c v) hδv.1 r v * L ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone hδv.1) r)) := by
                intro L
                conv_lhs => rw [← hspecΔ'.2]
                rw [map_sum]
                apply Finset.sum_congr rfl
                intro r _
                rw [map_smul, smul_eq_mul]
              exact key _
          _ = ∑ r : ToricRay (Δ'.leastConeOf c v),
              Δ'.starCoeff hΔ' c (Δ'.leastConeOf c v) hδv.1 r v *
                ((N : ℝ) * (ψ c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone hδv.1) r)) - mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone hδv.1) r))) -
                  (M : ℝ) * (Δ.starHat hΔ c₀ τ hτne c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone hδv.1) r)) - lOf c ⟨σ', hσ'⟩ ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone hδv.1) r)))) := by
              apply Finset.sum_congr rfl
              intro r _
              congr 1
              exact (hL _ (r.val.toPointedCone_le (primitiveGenerator_mem _ _ r))).symm
      constructor
      · rw [← sub_nonneg]
        show 0 ≤ (fun c v => (N : ℝ) * ψ c v - (M : ℝ) * Δ.starHat hΔ c₀ τ hτne c v) c v -
          ((N : ℝ) • mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) -
            (M : ℝ) • lOf c ⟨σ', hσ'⟩) v
        rw [hFv]
        exact Finset.sum_nonneg fun r _ =>
          mul_nonneg (hspecΔ'.1 r) (hgen ⟨Δ'.leastConeOf c v, hδv.1⟩ r).1
      · constructor
        · intro hmψ
          have hF0 : (fun c v => (N : ℝ) * ψ c v - (M : ℝ) * Δ.starHat hΔ c₀ τ hτne c v) c v -
              ((N : ℝ) • mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) -
                (M : ℝ) • lOf c ⟨σ', hσ'⟩) v = 0 :=
            sub_eq_zero.mpr hmψ.symm
          rw [hFv] at hF0
          have hterm0 : ∀ r : ToricRay (Δ'.leastConeOf c v),
              Δ'.starCoeff hΔ' c (Δ'.leastConeOf c v) hδv.1 r v *
                ((N : ℝ) * (ψ c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone hδv.1) r)) - mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone hδv.1) r))) -
                  (M : ℝ) * (Δ.starHat hΔ c₀ τ hτne c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone hδv.1) r)) - lOf c ⟨σ', hσ'⟩ ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone hδv.1) r)))) = 0 :=
            fun r => (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
              mul_nonneg (hspecΔ'.1 r) (hgen ⟨Δ'.leastConeOf c v, hδv.1⟩ r).1)).1 hF0 r
                (Finset.mem_univ r)
          rw [← hspecΔ'.2]
          apply sum_mem
          intro r _
          by_cases hcr : Δ'.starCoeff hΔ' c (Δ'.leastConeOf c v) hδv.1 r v = 0
          · rw [hcr, zero_smul]
            exact zero_mem _
          · have hFr : (N : ℝ) * (ψ c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone hδv.1) r)) -
                  mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone hδv.1) r))) -
                (M : ℝ) * (Δ.starHat hΔ c₀ τ hτne c ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone hδv.1) r)) - lOf c ⟨σ', hσ'⟩ ((K.cellLattice c) (primitiveGenerator (Δ'.fan c).lattice ((Δ'.fan c).isToricCone hδv.1) r))) = 0 :=
              (mul_eq_zero.mp (hterm0 r)).resolve_left hcr
            exact σ'.smul_mem (hspecΔ'.1 r) ((hgen ⟨Δ'.leastConeOf c v, hδv.1⟩ r).2 hFr)
        · intro hvσ'
          have hF0 : (fun c v => (N : ℝ) * ψ c v - (M : ℝ) * Δ.starHat hΔ c₀ τ hτne c v) c v -
              ((N : ℝ) • mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) -
                (M : ℝ) • lOf c ⟨σ', hσ'⟩) v = 0 := by
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
            have hψv : ψ c v = mOf c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) v :=
              ((hmOf_spec c (σOf c ⟨σ', hσ'⟩) (hσOfmem c ⟨σ', hσ'⟩) v hv0).2.mpr
                (hσ'le c ⟨σ', hσ'⟩ hvσ')).symm
            have hχv : Δ.starHat hΔ c₀ τ hτne c v = lOf c ⟨σ', hσ'⟩ v :=
              hbar_eq c ⟨σ', hσ'⟩ v hvσ'
            rw [hψv, hχv, sub_self]
          exact (sub_eq_zero.mp hF0).symm

end HodgeAtoms
