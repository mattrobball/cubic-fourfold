module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.chart_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_source_chart.dense_torus_iff
import TauCeti.Geometry.Toric.Algebraic.FaceLocalization

/-!
# Coordinates of the points of an orbit
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.Toric

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

variable {K : ConeComplex.{0}} (Δ : K.Subdivision) (c : K.Cell) [Fintype (K.rays c)]

/-- The points of the chart of `σ` at which the coordinate `r` does not vanish lie in the chart of
the face of `σ` on which the coordinate `r` is zero. -/
theorem exists_face_of_coord_ne_zero (σ : (Δ.fan c).cones) (r : K.rays c)
    {y : (Δ.fan c).algebraicRealization} (hy : y ∈ Set.range ((Δ.fan c).affineToricChartι σ))
    (hr : (Δ.toricMap c).left y ∉
      (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) :
    ∃ ρ : (Δ.fan c).cones, ρ.1.IsFaceOf σ.1 ∧ (∀ v ∈ ρ.1, v r = 0) ∧
      y ∈ Set.range ((Δ.fan c).affineToricChartι ρ) := by
  obtain ⟨y₀, rfl⟩ := hy
  let hi := (Δ.fan c).lattice
  let m : dualSemigroup hi σ.val :=
    ⟨((Pi.basisFun ℤ (K.rays c)).coord r).toAddMonoidHom, coord_mem_dualSemigroup Δ c σ r⟩
  have hproj : hi.realCharacter ((Pi.basisFun ℤ (K.rays c)).coord r).toAddMonoidHom =
      LinearMap.proj r := by
    symm
    apply hi.eq_realCharacter
    intro n
    simp [Pi.basisFun]
  have hface := PointedCone.isFaceOf_inf_ker ((mem_dualSemigroup hi _).1 m.property)
  let ρ : (Δ.fan c).cones := ⟨_, (Δ.fan c).mem_of_isFaceOf σ.property hface⟩
  refine ⟨ρ, hface, fun v hv => ?_, ?_⟩
  · have h1 : hi.realCharacter ((Pi.basisFun ℤ (K.rays c)).coord r).toAddMonoidHom v = 0 := hv.2
    rwa [hproj] at h1
  · have h2 : (Δ.toricMap c).left ((Δ.fan c).affineToricChartι σ y₀) ∈
        (𝔸(K.rays c; 𝐒)).basicOpen (AffineSpace.coord 𝐒 r) := by
      rw [Scheme.zeroLocus_singleton] at hr
      exact not_not.1 hr
    have h3 : y₀ ∈ Set.range (faceAffineToricSchemeMap hi hface) := by
      have h4 := range_faceAffineToricSchemeMap hi ((Δ.fan c).isToricCone σ.property).fg m
      refine (congrArg (y₀ ∈ ·) h4).mpr ?_
      exact (toricMap_affineToricChartι_mem_basicOpen_iff Δ c σ r _ y₀).1 h2
    obtain ⟨z, hz⟩ := h3
    refine ⟨z, ?_⟩
    have h5 := Fan.faceAffineToricSchemeMap_comp_affineToricChartι (Φ := Δ.fan c) (τ := ρ) (σ := σ)
      hface
    rw [← h5, Scheme.Hom.comp_apply]
    exact congrArg _ hz

/-- A coordinate which is zero on `σ` does not vanish on the chart of `σ`. -/
theorem coord_ne_zero_of_mem_range (σ : (Δ.fan c).cones) (r : K.rays c)
    (h : ∀ v ∈ σ.1, v r = 0) {y : (Δ.fan c).algebraicRealization}
    (hy : y ∈ Set.range ((Δ.fan c).affineToricChartι σ)) :
    (Δ.toricMap c).left y ∉ (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} := by
  obtain ⟨y₀, rfl⟩ := hy
  let hi := (Δ.fan c).lattice
  let m : dualSemigroup hi σ.val :=
    ⟨((Pi.basisFun ℤ (K.rays c)).coord r).toAddMonoidHom, coord_mem_dualSemigroup Δ c σ r⟩
  have hproj : hi.realCharacter ((Pi.basisFun ℤ (K.rays c)).coord r).toAddMonoidHom =
      LinearMap.proj r := by
    symm
    apply hi.eq_realCharacter
    intro n
    simp [Pi.basisFun]
  have hneg : -((Pi.basisFun ℤ (K.rays c)).coord r).toAddMonoidHom ∈ dualSemigroup hi σ.val := by
    rw [mem_dualSemigroup]
    intro v hv
    rw [map_neg, hproj]
    show 0 ≤ -(v r)
    rw [h v hv, neg_zero]
  have hunit : IsUnit (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ) :
      affineCoordinateRing hi σ.val) := by
    refine IsUnit.of_mul_eq_one
      (MonoidAlgebra.single (Multiplicative.ofAdd (⟨_, hneg⟩ : dualSemigroup hi σ.val)) (1 : ℂ)) ?_
    rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, mul_one]
    have h0 : m + ⟨_, hneg⟩ = 0 := Subtype.ext (add_neg_cancel _)
    rw [h0]
    rfl
  rw [Scheme.zeroLocus_singleton]
  refine not_not.2 ((toricMap_affineToricChartι_mem_basicOpen_iff Δ c σ r
    (coord_mem_dualSemigroup Δ c σ r) y₀).2 fun hmem => ?_)
  exact y₀.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hunit)

/-- At a point of the orbit of `σ`, the coordinate `r` vanishes exactly when it is positive at some
vector of `σ`. The orbit is the chart of `σ` without the charts of its proper faces. -/
theorem coord_eq_zero_iff_of_mem_orbit (σ : (Δ.fan c).cones) (r : K.rays c)
    {y : (Δ.fan c).algebraicRealization}
    (hy : y ∈ Set.range ((Δ.fan c).affineToricChartι σ) \
      ⋃ (ρ : (Δ.fan c).cones) (_ : ρ.1.IsFaceOf σ.1 ∧ ρ ≠ σ),
        Set.range ((Δ.fan c).affineToricChartι ρ)) :
    (Δ.toricMap c).left y ∈ (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
      ∃ v ∈ σ.1, v r ≠ 0 := by
  constructor
  · intro h0
    by_contra hne
    push Not at hne
    exact coord_ne_zero_of_mem_range Δ c σ r hne hy.1 h0
  · rintro ⟨v, hv, hvr⟩
    by_contra h0
    obtain ⟨ρ, hρ, hρr, hyρ⟩ := exists_face_of_coord_ne_zero Δ c σ r hy.1 h0
    refine hy.2 (Set.mem_iUnion₂.2 ⟨ρ, ⟨hρ, ?_⟩, hyρ⟩)
    rintro rfl
    exact hvr (hρr v hv)

end HodgeAtoms
