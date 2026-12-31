module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_stratum.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_stratum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at.exists_smooth_star
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.chart_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_dense_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.source_chart_fields
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.chart_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.good_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.orbit_coordinate

/-!
# The stratum of a realized subdivision in a coordinate chart

Over an open set with a coordinate map for a cell `c` meeting only faces of `c`, the stratum of a
cone `τ` over a face `c₀` of `c` is the preimage of the orbit of the extension of `τ` to `c`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

variable {K : ConeComplex.{0}}

/-- Extending from a cell to itself changes nothing. -/
private theorem faceExtend_self {c : K.Cell} (h : K.rays c ⊆ K.rays c) (v : K.rays c → ℝ) :
    ConeComplex.faceExtend h v = v := by
  funext r
  rw [ConeComplex.faceExtend_apply, dite_eq_left r.2]

/-- Extending a cone from a cell to itself changes nothing. -/
theorem ConeComplex.map_faceExtend_self {c : K.Cell} (h : K.rays c ⊆ K.rays c)
    (τ : PointedCone ℝ (K.rays c → ℝ)) : τ.map (ConeComplex.faceExtend h) = τ := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (faceExtend_self h w).symm ▸ hw
  · intro hv
    exact ⟨v, hv, faceExtend_self h v⟩

/-- Let `σ` be the extension to `c` of a cone `τ` over a face `c₀` of `c`. If two points of the
toric schemes at `c` and `c₀` lie in corresponding charts, for all extended cones, then the first
lies in the orbit of `σ` exactly when the second lies in the orbit of `τ`. -/
private theorem mem_orbit_iff (Δ : K.Subdivision) {c c₀ : K.Cell} (hle : K.faceLE c₀ c)
    (hr : K.rays c₀ ⊆ K.rays c) {τ : (Δ.fan c₀).cones} {σ : (Δ.fan c).cones}
    (hσ : σ.1 = τ.1.map (ConeComplex.faceExtend hr)) {y : (Δ.fan c).algebraicRealization}
    {y₀ : (Δ.fan c₀).algebraicRealization}
    (h : ∀ (ρ : (Δ.fan c₀).cones) (ρ₁ : (Δ.fan c).cones),
      ρ₁.1 = ρ.1.map (ConeComplex.faceExtend hr) →
        (y ∈ Set.range ((Δ.fan c).affineToricChartι ρ₁) ↔
          y₀ ∈ Set.range ((Δ.fan c₀).affineToricChartι ρ))) :
    y ∈ Set.range ((Δ.fan c).affineToricChartι σ) \
        ⋃ (ρ : (Δ.fan c).cones) (_ : ρ.1.IsFaceOf σ.1 ∧ ρ ≠ σ),
          Set.range ((Δ.fan c).affineToricChartι ρ) ↔
      y₀ ∈ Set.range ((Δ.fan c₀).affineToricChartι τ) \
        ⋃ (ρ : (Δ.fan c₀).cones) (_ : ρ.1.IsFaceOf τ.1 ∧ ρ ≠ τ),
          Set.range ((Δ.fan c₀).affineToricChartι ρ) := by
  have hinj := ConeComplex.faceExtend_injective hr
  refine and_congr (h τ σ hσ) (not_congr ⟨fun hy => ?_, fun hy => ?_⟩)
  · obtain ⟨ρ₁, ⟨hf, hne⟩, hy⟩ := Set.mem_iUnion₂.1 hy
    have hsupp : ∀ v ∈ ρ₁.1, ∀ r : K.rays c, r.1 ∉ K.rays c₀ → v r = 0 := by
      intro v hv r hrc
      have h1 := hf.le hv
      rw [hσ] at h1
      obtain ⟨w, -, rfl⟩ := h1
      exact ConeComplex.faceExtend_apply_eq_zero hr w hrc
    have h2 := ConeComplex.map_faceExtend_restrict hr hsupp
    have h3 : (ρ₁.1.map (LinearMap.funLeft ℝ ℝ (Set.inclusion hr))).IsFaceOf τ.1 := by
      refine (PointedCone.isFaceOf_map_iff hinj).1 ?_
      rw [h2, ← hσ]
      exact hf
    let ρ : (Δ.fan c₀).cones := ⟨_, (Δ.fan c₀).mem_of_isFaceOf τ.2 h3⟩
    refine Set.mem_iUnion₂.2 ⟨ρ, ⟨h3, ?_⟩, (h ρ ρ₁ h2.symm).1 hy⟩
    intro h4
    exact hne (Subtype.ext (h2.symm.trans ((congrArg
      (fun k : (Δ.fan c₀).cones => k.1.map (ConeComplex.faceExtend hr)) h4).trans hσ.symm)))
  · obtain ⟨ρ, ⟨hf, hne⟩, hy⟩ := Set.mem_iUnion₂.1 hy
    let ρ₁ : (Δ.fan c).cones := ⟨_, Δ.map_faceExtend_mem_fan hr hle ρ.2⟩
    refine Set.mem_iUnion₂.2 ⟨ρ₁, ⟨?_, ?_⟩, (h ρ ρ₁ rfl).2 hy⟩
    · rw [hσ]
      exact hf.map _ hinj
    · intro h1
      have h5 : ρ.1.map (ConeComplex.faceExtend hr) = τ.1.map (ConeComplex.faceExtend hr) :=
        (congrArg Subtype.val h1).trans hσ
      refine hne (Subtype.ext (SetLike.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩))
      · obtain ⟨w, hw, hwv⟩ := h5.le ⟨v, hv, rfl⟩
        exact hinj hwv ▸ hw
      · obtain ⟨w, hw, hwv⟩ := h5.ge ⟨v, hv, rfl⟩
        exact hinj hwv ▸ hw

/-- Over an open set `O` with a coordinate map for a cell `c`, all of whose points lie in faces of
`c`, the stratum of a cone `τ` over a face `c₀` of `c` is the preimage of the orbit of the
extension `σ` of `τ` to `c`. -/
theorem RealizesSubdivision.mem_stratum_iff_of_coordinates {W V : Over 𝐒}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral V.left] [IsSeparated V.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    {U : W.left.Opens} {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {f : V ⟶ W} (hf : RealizesSubdivision W V U hK Δ f)
    [∀ c, Fintype ((ConeComplex.mk _ hK).rays c)]
    {c c₀ : (ConeComplex.mk _ hK).Cell} {τ : (Δ.fan c₀).cones}
    (hτ : ∃ v ∈ τ.1, ∀ r : (ConeComplex.mk _ hK).rays c₀, 0 < v r)
    (hle : (ConeComplex.mk _ hK).faceLE c₀ c)
    (hr : (ConeComplex.mk _ hK).rays c₀ ⊆ (ConeComplex.mk _ hK).rays c)
    {O : W.left.Opens} (hO : ∀ z ∈ O, ∀ d : (ConeComplex.mk _ hK).Cell,
      z ∈ toroidalBoundaryComplex.carrier d → (ConeComplex.mk _ hK).faceLE d c)
    (b : O.toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays c; 𝐒)) [Smooth b]
    (hb : b ≫ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒) ↘ 𝐒) = O.ι ≫ W.hom)
    (hcoord : ∀ (r : (ConeComplex.mk _ hK).rays c) (x : O.toScheme),
      b x ∈ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
        O.ι x ∈ toroidalBoundaryComplex.component r.1)
    {q : (f.left ⁻¹ᵁ O).toScheme ⟶ (Δ.fan c).algebraicRealization}
    (hq : IsPullback (f.left ∣_ O) q b (Δ.toricMap c).left)
    {σ : (Δ.fan c).cones} (hσ : σ.1 = τ.1.map (ConeComplex.faceExtend hr))
    (x : (f.left ⁻¹ᵁ O).toScheme) :
    (f.left ⁻¹ᵁ O).ι x ∈ hf.stratum c₀ τ hτ ↔
      q x ∈ Set.range ((Δ.fan c).affineToricChartι σ) \
        ⋃ (ρ : (Δ.fan c).cones) (_ : ρ.1.IsFaceOf σ.1 ∧ ρ ≠ σ),
          Set.range ((Δ.fan c).affineToricChartι ρ) := by
  classical
  have := hK.finite_ray
  obtain rfl : ‹∀ c, Fintype ((ConeComplex.mk _ hK).rays c)› = fun c => Fintype.ofFinite _ :=
    Subsingleton.elim _ _
  let _ : ∀ c : (ConeComplex.mk _ hK).Cell, Fintype ((ConeComplex.mk _ hK).rays c) :=
    fun c => Fintype.ofFinite _
  obtain ⟨-, -, hrefl, -, -, hmono, hface, -⟩ := PreConeComplex.isRegular_iff.1 hK
  have hdense := realizationUnique_dense_preimage U hK Δ f hf
  -- The comparison with an arbitrary toroidal chart at a point of `c₀`.
  have key {p : W.left} (η : ToroidalChartAtPoint W U p) {m : ℕ}
      (e : η.chart.X.X ≅
        𝔸((ConeComplex.mk _ hK).rays c₀; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X)
      (he : ∀ (r : (ConeComplex.mk _ hK).rays c₀) (w : η.chart.V.toScheme),
        (e.hom ≫ fst _ _).left (η.chart.eta w) ∈
          (𝔸((ConeComplex.mk _ hK).rays c₀; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
        η.chart.V.ι w ∈ toroidalBoundaryComplex.component r.1)
      (ψ : Over.mk (f.left ∣_ η.chart.V) ≅
          Over.mk (pullback.fst (η.chart.eta ≫ e.hom.left)
            (Δ.toricMap c₀ ▷ (splitTorusOver 𝐒 (Fin m)).X).left))
      (x' : (f.left ⁻¹ᵁ η.chart.V).toScheme) (hx' : (f.left ⁻¹ᵁ η.chart.V).ι x' =
        (f.left ⁻¹ᵁ O).ι x)
      (hxc : f.left ((f.left ⁻¹ᵁ O).ι x) ∈ toroidalBoundaryComplex.carrier c₀) :
      q x ∈ Set.range ((Δ.fan c).affineToricChartι σ) \
        ⋃ (ρ : (Δ.fan c).cones) (_ : ρ.1.IsFaceOf σ.1 ∧ ρ ≠ σ),
          Set.range ((Δ.fan c).affineToricChartι ρ) ↔
      (fst ((Δ.fan c₀).algebraicRealization.asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left
          (pullback.snd (η.chart.eta ≫ e.hom.left)
            (Δ.toricMap c₀ ▷ (splitTorusOver 𝐒 (Fin m)).X).left (ψ.hom.left x')) ∈
          Set.range ((Δ.fan c₀).affineToricChartι τ) \
            ⋃ (ρ : (Δ.fan c₀).cones) (_ : ρ.1.IsFaceOf τ.1 ∧ ρ ≠ τ),
              Set.range ((Δ.fan c₀).affineToricChartι ρ) := by
    obtain ⟨hs, hover⟩ := smooth_chart_coordinates η e
    have h1 := isPullback_of_overMk_iso (f.left ∣_ η.chart.V) (η.chart.eta ≫ e.hom.left)
      (Δ.toricMap c₀ ▷ (splitTorusOver 𝐒 (Fin m)).X).left ψ
    have h2 := h1.paste_vert ((isPullback_whiskerRight_fst (Δ.toricMap c₀)
      (splitTorusOver 𝐒 (Fin m)).X).map (Over.forget 𝐒))
    let b₂ : η.chart.V.toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays c₀; 𝐒) :=
      (η.chart.eta ≫ e.hom.left) ≫
        (fst (𝔸((ConeComplex.mk _ hK).rays c₀; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left
    have hs' : Smooth b₂ := hs
    refine mem_orbit_iff Δ hle hr hσ fun ρ ρ₁ hρ => ?_
    exact mem_chart_iff_of_coordinate_maps Δ hle (hrefl c₀) hr subset_rfl b b₂ hb hover hcoord he
      hdense hq h2 hρ
      (ConeComplex.map_faceExtend_self subset_rfl ρ.1).symm x x' hx'.symm hxc
  refine (hf.mem_stratum_iff c₀ τ hτ _).trans ⟨?_, ?_⟩
  · rintro ⟨hxc, p, -, -, η, m, -, e, -, he, ψ, x', hx', hmem⟩
    exact (key η e he ψ x' hx' hxc).2 hmem
  · intro hmem
    let z : W.left := f.left ((f.left ⁻¹ᵁ O).ι x)
    have hzO : O.ι ((f.left ∣_ O) x) = z := by
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    have hbq : b ((f.left ∣_ O) x) = (Δ.toricMap c).left (q x) :=
      (Scheme.Hom.comp_apply _ _ _).symm.trans ((congrArg
        (fun k : (f.left ⁻¹ᵁ O).toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays c; 𝐒) => k x) hq.w).trans
          (Scheme.Hom.comp_apply _ _ _))
    have hzr (r : (ConeComplex.mk _ hK).rays c) :
        z ∈ toroidalBoundaryComplex.component r.1 ↔ r.1 ∈ (ConeComplex.mk _ hK).rays c₀ := by
      have h1 : z ∈ toroidalBoundaryComplex.component r.1 ↔ ∃ v ∈ σ.1, v r ≠ 0 := by
        rw [← hzO]
        exact (hcoord r _).symm.trans ((iff_of_eq (congrArg
          (fun t : 𝔸((ConeComplex.mk _ hK).rays c; 𝐒) =>
            t ∈ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r})
          hbq)).trans (coord_eq_zero_iff_of_mem_orbit Δ c σ r hmem))
      rw [h1, hσ]
      constructor
      · rintro ⟨v, ⟨w, -, rfl⟩, hv⟩
        by_contra hrc
        exact hv (ConeComplex.faceExtend_apply_eq_zero hr w hrc)
      · intro hrc
        obtain ⟨w, hw, hpos⟩ := hτ
        refine ⟨_, ⟨w, hw, rfl⟩, ?_⟩
        show ConeComplex.faceExtend hr w r ≠ 0
        rw [ConeComplex.faceExtend_apply, dite_eq_left hrc]
        exact (hpos _).ne'
    obtain ⟨d, hd⟩ := toroidalBoundaryComplex.exists_mem_carrier (U := (U : Set W.left)) z
    have hdc := hO z x.2 d hd
    have hrd : (toroidalBoundaryComplex W.left (U : Set W.left)).rays d =
        (toroidalBoundaryComplex W.left (U : Set W.left)).rays c₀ := by
      ext r
      rw [toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier d hd r]
      constructor
      · intro h1
        exact (hzr ⟨r, hmono _ _ hdc
          ((toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier d hd r).2 h1)⟩).1 h1
      · intro h1
        exact (hzr ⟨r, hr h1⟩).2 h1
    obtain rfl : d = c₀ := (hface c _ hr).unique ⟨hdc, hrd⟩ ⟨hle, rfl⟩
    obtain ⟨p, hp, hpc, hpz⟩ := exists_closed_point_carrier W.hom hd
    obtain ⟨η, m, hdim, e, htor, he, ⟨ψ⟩⟩ := hf.exists_chart p hpc d hp
    have hzη : z ∈ η.chart.V := by
      obtain ⟨y, hy, rfl⟩ := mem_closure_iff.1 hpz _ η.chart.V.isOpen η.chart.p_mem_V
      exact hy
    exact ⟨hd, p, hp, hpc, η, m, hdim, e, htor, he, ψ, ⟨(f.left ⁻¹ᵁ O).ι x, hzη⟩, rfl,
      (key η e he ψ _ rfl hd).1 hmem⟩

end HodgeAtoms
