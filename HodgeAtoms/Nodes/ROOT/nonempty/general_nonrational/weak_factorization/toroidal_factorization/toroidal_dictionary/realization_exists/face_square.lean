module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.regular_projective_refinement.face_rays
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.regular_projective_refinement.trivial_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at.exists_smooth_star
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.fan_piece_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.fan_product_square
import TauCeti.Geometry.Convex.Cone.Basis

/-!
# The toric morphism of a subdivision at a face of a cell

Let `d` be a face of a cell `c`. Extension by zero gives morphisms of fans from the fan of a
subdivision over `d` to its fan over `c` and from the orthant of `d` to the orthant of `c`. The
square of toric schemes is cartesian: the toric morphism at `d` is the restriction of the toric
morphism at `c` to the locus where the coordinates outside `d` are `1`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.Toric

namespace HodgeAtoms

variable {K : ConeComplex.{0}}

/-- The rays of `c` outside `d`. -/
private abbrev OuterRay (d c : K.Cell) : Type := {r : K.rays c // r.1 ∉ K.rays d}

open Classical in
/-- Functions on the rays of a face `d` of `c` and functions on the other rays of `c` give the
functions on the rays of `c`. -/
private noncomputable def glueRays (R : Type) [Ring R] {d c : K.Cell} (h : K.rays d ⊆ K.rays c) :
    ((K.rays d → R) × (OuterRay d c → R)) ≃ₗ[R] (K.rays c → R) where
  toFun w r := if hr : r.1 ∈ K.rays d then w.1 ⟨r.1, hr⟩ else w.2 ⟨r, hr⟩
  map_add' x y := by
    funext r
    by_cases hr : r.1 ∈ K.rays d <;> simp [hr]
  map_smul' a x := by
    funext r
    by_cases hr : r.1 ∈ K.rays d <;> simp [hr]
  invFun v := (fun r => v ⟨r.1, h r.2⟩, fun r => v r.1)
  left_inv w := by
    refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
    · exact dite_eq_left r.2
    · exact dite_eq_right r.2
  right_inv v := by
    funext r
    by_cases hr : r.1 ∈ K.rays d <;> simp [hr]

private lemma glueRays_zero {d c : K.Cell} (h : K.rays d ⊆ K.rays c) (w : K.rays d → ℝ) :
    glueRays ℝ h (w, 0) = ConeComplex.faceExtend h w := by
  funext r
  rw [ConeComplex.faceExtend_apply]
  rfl

private lemma glueRays_int_zero {d c : K.Cell} (h : K.rays d ⊆ K.rays c) (w : K.rays d → ℤ) :
    glueRays ℤ h (w, 0) = ConeComplex.faceExtendInt h w := by
  funext r
  rw [ConeComplex.faceExtendInt_apply]
  rfl

private lemma glueRays_lattice {d c : K.Cell} (h : K.rays d ⊆ K.rays c)
    (w : (K.rays d → ℤ) × (OuterRay d c → ℤ)) :
    glueRays ℝ h ((K.cellLattice d).prodMap ((Int.castAddHom ℝ).compLeft (OuterRay d c)) w) =
      K.cellLattice c (glueRays ℤ h w) := by
  funext r
  by_cases hr : r.1 ∈ K.rays d <;> simp [glueRays, hr, ConeComplex.cellLattice]

/-- The fan of the zero cone on the rays of `c` outside `d`. -/
private noncomputable abbrev outerFan (d c : K.Cell) [Finite (K.rays c)] :=
  TauCeti.Toric.Fan.ofCone (TauCeti.Toric.isIntegralLattice_intCast_compLeft (OuterRay d c))
    (TauCeti.Toric.isToricCone_bot _)

private lemma mem_prod_outerFan {d c : K.Cell} [Finite (K.rays c)]
    {Φ : TauCeti.Toric.Fan (K.cellLattice d)}
    {σ : PointedCone ℝ ((K.rays d → ℝ) × (OuterRay d c → ℝ))} :
    σ ∈ (Φ.prod (outerFan d c)).cones ↔ ∃ τ ∈ Φ.cones, σ = Submodule.prod τ ⊥ := by
  rw [TauCeti.Toric.Fan.mem_prod_cones]
  constructor
  · rintro ⟨τ, hτ, υ, hυ, rfl⟩
    have hb : υ = ⊥ := le_bot_iff.1 ((TauCeti.Toric.Fan.mem_ofCone_cones _ _).1 hυ).le
    exact ⟨τ, hτ, by rw [hb]⟩
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ, hτ, ⊥, (TauCeti.Toric.Fan.mem_ofCone_cones _ _).2 (.refl _), rfl⟩

private lemma map_glueRays {d c : K.Cell} (h : K.rays d ⊆ K.rays c)
    (τ : PointedCone ℝ (K.rays d → ℝ)) :
    PointedCone.map (glueRays ℝ h).toLinearMap
        (Submodule.prod τ (⊥ : PointedCone ℝ (OuterRay d c → ℝ))) =
      τ.map (ConeComplex.faceExtend h) := by
  ext v
  constructor
  · rintro ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
    obtain rfl : z = 0 := hz
    exact ⟨w, hw, (glueRays_zero h w).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(w, 0), ⟨hw, rfl⟩, glueRays_zero h w⟩

/-- The morphism of fans given by gluing functions on the rays, for two fans over `d` and `c`
such that extension by zero carries cones to cones. -/
private noncomputable def glueFanHom {d c : K.Cell} [Finite (K.rays c)] (h : K.rays d ⊆ K.rays c)
    (Φ : TauCeti.Toric.Fan (K.cellLattice d)) (Ψ : TauCeti.Toric.Fan (K.cellLattice c))
    (hΦ : ∀ σ ∈ Φ.cones, σ.map (ConeComplex.faceExtend h) ∈ Ψ.cones) :
    FanHom (Φ.prod (outerFan d c)) Ψ where
  latticeMap := (glueRays ℤ h).toLinearMap.toAddMonoidHom
  realMap := (glueRays ℝ h).toLinearMap
  map_lattice := glueRays_lattice h
  map_cone σ hσ := by
    obtain ⟨τ, hτ, rfl⟩ := mem_prod_outerFan.1 hσ
    exact ⟨_, hΦ τ hτ, (map_glueRays h τ).le⟩

/-- The inclusion `w ↦ (w, 0)` of a fan over `d` in its product with the fan of the zero cone. -/
private noncomputable def zeroSection {d c : K.Cell} [Finite (K.rays c)]
    (Φ : TauCeti.Toric.Fan (K.cellLattice d)) : FanHom Φ (Φ.prod (outerFan d c)) :=
  (FanHom.id Φ).prod
    { latticeMap := 0
      realMap := 0
      map_lattice := fun _ => (map_zero _).symm
      map_cone := fun σ _ => ⟨⊥, (TauCeti.Toric.Fan.mem_ofCone_cones _ _).2 (.refl _), by
        rintro _ ⟨v, -, rfl⟩
        exact Submodule.zero_mem _⟩ }

private lemma zeroSection_latticeMap {d c : K.Cell} [Finite (K.rays c)]
    (Φ : TauCeti.Toric.Fan (K.cellLattice d)) :
    (zeroSection (c := c) Φ).latticeMap = (AddMonoidHom.id _).prod 0 := by
  rw [zeroSection, FanHom.prod_latticeMap, FanHom.id_latticeMap]

/-- The cone spanned by the coordinate vectors of the lattice is the positive orthant. -/
private lemma hull_basis (c : K.Cell) [Fintype (K.rays c)] :
    PointedCone.hull ℝ (Set.range fun j => K.cellLattice c (Pi.basisFun ℤ (K.rays c) j)) =
      PointedCone.positive ℝ (K.rays c → ℝ) := by
  classical
  have hb : (fun j => K.cellLattice c (Pi.basisFun ℤ (K.rays c) j)) =
      Pi.basisFun ℝ (K.rays c) := by
    funext j k
    by_cases h : j = k <;> simp [ConeComplex.cellLattice, h]
  rw [hb]
  ext v
  rw [Module.Basis.mem_pointedCone_hull_range_iff, PointedCone.mem_positive, Pi.le_def]
  simp

/-- Extension by zero carries the faces of the orthant of a face `d` of `c` to faces of the orthant
of `c`. -/
private lemma map_faceExtend_affineSpace (Δ : K.Subdivision) {d c : K.Cell} [Fintype (K.rays d)]
    [Fintype (K.rays c)] (h : K.rays d ⊆ K.rays c) (hface : K.faceLE d c)
    (hd : IsIntegralLattice (K.cellLattice d)) (hc : IsIntegralLattice (K.cellLattice c))
    (σ : PointedCone ℝ (K.rays d → ℝ))
    (hσ : σ ∈ (Fan.affineSpace (Pi.basisFun ℤ (K.rays d)) hd).cones) :
    σ.map (ConeComplex.faceExtend h) ∈ (Fan.affineSpace (Pi.basisFun ℤ (K.rays c)) hc).cones := by
  obtain ⟨Δ₀, -, -, h₀⟩ := ConeComplex.Subdivision.exists_trivial_cones Δ
  rw [Fan.mem_affineSpace_cones, hull_basis] at hσ ⊢
  have h1 : σ ∈ (Δ₀.fan d).cones := (h₀ d).symm ▸ hσ
  have h2 := (Δ₀.map_faceExtend_mem_iff h hface).2 h1
  rw [h₀ c] at h2
  exact h2

/-- Let `d` be a face of a cell `c` and `Δ` a subdivision. There are morphisms of fans `j` from the
fan of `Δ` over `d` to its fan over `c`, and `j₀` from the orthant of `d` to the orthant of
`c`, both given by extension by zero, for which the square of toric schemes is cartesian. -/
theorem exists_isPullback_face_square (Δ : K.Subdivision) {c d : K.Cell} (h : K.rays d ⊆ K.rays c)
    (hface : K.faceLE d c) [Fintype (K.rays c)] [Fintype (K.rays d)] :
    ∃ (j : FanHom (Δ.fan d) (Δ.fan c))
      (j₀ : FanHom (Fan.affineSpace (Pi.basisFun ℤ (K.rays d)) (Δ.fan d).lattice)
        (Fan.affineSpace (Pi.basisFun ℤ (K.rays c)) (Δ.fan c).lattice)),
      (∀ w, j₀.latticeMap w = ConeComplex.faceExtendInt h w) ∧
      (∀ v, j.realMap v = ConeComplex.faceExtend h v) ∧
      IsPullback j.algebraicMap (Δ.isSubdivision_affineSpace d).toFanHom.algebraicMap
        (Δ.isSubdivision_affineSpace c).toFanHom.algebraicMap j₀.algebraicMap := by
  let hd := (Δ.fan d).lattice
  let hc := (Δ.fan c).lattice
  let E := glueFanHom h (Δ.fan d) (Δ.fan c) fun σ hσ => (Δ.map_faceExtend_mem_iff h hface).2 hσ
  let E₀ := glueFanHom h (Fan.affineSpace (Pi.basisFun ℤ (K.rays d)) hd)
    (Fan.affineSpace (Pi.basisFun ℤ (K.rays c)) hc) (map_faceExtend_affineSpace Δ h hface hd hc)
  have h1 := isPullback_prod_section (Δ.isSubdivision_affineSpace d).toFanHom (outerFan d c)
    (zeroSection _) (zeroSection _) (zeroSection_latticeMap _) (zeroSection_latticeMap _)
  have h2 : IsPullback E.algebraicMap
      ((Δ.isSubdivision_affineSpace d).toFanHom.prodMap (FanHom.id (outerFan d c))).algebraicMap
      (Δ.isSubdivision_affineSpace c).toFanHom.algebraicMap E₀.algebraicMap := by
    refine isPullback_fan_piece _ _ E E₀ (FanHom.ext ?_) (glueRays ℤ h).toAddEquiv (glueRays ℝ h)
      (fun _ => rfl) (fun _ => rfl) (glueRays ℤ h).toAddEquiv (glueRays ℝ h)
      (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_
    · rw [FanHom.comp_latticeMap, FanHom.comp_latticeMap, FanHom.prodMap_latticeMap,
        TauCeti.Toric.Fan.IsSubdivision.toFanHom_latticeMap,
        TauCeti.Toric.Fan.IsSubdivision.toFanHom_latticeMap, FanHom.id_latticeMap]
      ext x; rfl
    · intro σ hσ
      obtain ⟨τ, hτ, rfl⟩ := mem_prod_outerFan.1 hσ
      exact (map_glueRays h τ).symm ▸ (Δ.map_faceExtend_mem_iff h hface).2 hτ
    · intro σ hσ
      obtain ⟨τ, hτ, rfl⟩ := mem_prod_outerFan.1 hσ
      exact (map_glueRays h τ).symm ▸ map_faceExtend_affineSpace Δ h hface hd hc τ hτ
    · intro σ hσ τ hτ hle
      obtain ⟨υ, hυ, rfl⟩ := mem_prod_outerFan.1 hτ
      have hsupp : ∀ v ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0 := by
        intro v hv r hr
        have h3 : v ∈ PointedCone.map (glueRays ℝ h).toLinearMap
            (Submodule.prod υ (⊥ : PointedCone ℝ (OuterRay d c → ℝ))) := hle ⟨v, hv, by
          rw [TauCeti.Toric.Fan.IsSubdivision.toFanHom_realMap]; rfl⟩
        rw [map_glueRays] at h3
        obtain ⟨w, -, rfl⟩ := h3
        exact ConeComplex.faceExtend_apply_eq_zero h w hr
      have hσd : σ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) ∈ (Δ.fan d).cones := by
        rw [Δ.face_compat c d h hface]
        exact ⟨σ, ⟨hσ, hsupp⟩, rfl⟩
      refine ⟨_, mem_prod_outerFan.2 ⟨_, hσd, rfl⟩, (map_glueRays h _).trans ?_⟩
      ext v
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact (ConeComplex.faceExtend_funLeft h (hsupp w hw)).symm ▸ hw
      · intro hv
        exact ⟨_, ⟨v, hv, rfl⟩, ConeComplex.faceExtend_funLeft h (hsupp v hv)⟩
  refine ⟨E.comp (zeroSection _), E₀.comp (zeroSection _), fun w => ?_, fun v => ?_, ?_⟩
  · rw [FanHom.comp_latticeMap, zeroSection_latticeMap]
    exact glueRays_int_zero h w
  · rw [FanHom.comp_realMap, zeroSection, FanHom.prod_realMap, FanHom.id_realMap]
    exact glueRays_zero h v
  · rw [FanHom.algebraicMap_comp, FanHom.algebraicMap_comp]
    exact h1.paste_horiz h2

end HodgeAtoms
