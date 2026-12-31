module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_stratum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_source_chart.dense_torus_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.center_irreducible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.stratum_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp.boundary_component_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp.boundary_matching
import TauCeti.Geometry.Convex.Cone.Face.Finite
import Hironaka.Resolution.Algebraic.Kol07.ComponentwiseTransforms

/-!
# Matched boundary components are closures of strata

Over a coordinate chart of the realized subdivision, the boundary component of the source matched
with a ray of a cone is the closure of the stratum of that ray.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.Toric TopologicalSpace

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Let `g` realize `Δ` and let `β` be smooth coordinates on the source adapted to the faces of a
cone of `Δ`. At a point where all coordinates vanish, the boundary component of the source matched
with a coordinate is the closure of the stratum of the corresponding ray. -/
@[blueprint "exists_boundary_components_eq_closure_strata"]
theorem exists_boundary_components_eq_closure_strata {W₂ W₃ : Over 𝐒}
    [IsIntegral W₂.left] [IsSeparated W₂.hom] [LocallyOfFiniteType W₂.hom] [QuasiCompact W₂.hom]
    [IsIntegral W₃.left] [IsSeparated W₃.hom] [LocallyOfFiniteType W₃.hom] [QuasiCompact W₃.hom]
    {U₃ : W₃.left.Opens} {hK : (toroidalBoundaryComplex W₃.left (U₃ : Set W₃.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {g : W₂ ⟶ W₃}
    (hg : RealizesSubdivision W₃ W₂ U₃ hK Δ g) (hΔ : ∀ c, (Δ.fan c).IsRegular)
    (U₂ : W₂.left.Opens) (hU₂ : U₂ = g.left ⁻¹ᵁ U₃)
    [Finite (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Ray]
    [∀ c, Fintype ((ConeComplex.mk _ hK).rays c)]
    (c : (ConeComplex.mk _ hK).Cell) {O : W₃.left.Opens}
    (hO : ∀ z ∈ O, ∀ d : (ConeComplex.mk _ hK).Cell,
      z ∈ toroidalBoundaryComplex.carrier d → (ConeComplex.mk _ hK).faceLE d c)
    (b : O.toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays c; 𝐒)) [Smooth b]
    (hb : b ≫ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒) ↘ 𝐒) = O.ι ≫ W₃.hom)
    (hcoord : ∀ (r : (ConeComplex.mk _ hK).rays c) (x : O.toScheme),
      b x ∈ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
        O.ι x ∈ toroidalBoundaryComplex.component r.1)
    {qg : (g.left ⁻¹ᵁ O).toScheme ⟶ (Δ.fan c).algebraicRealization}
    (hqg : IsPullback (g.left ∣_ O) qg b (Δ.toricMap c).left)
    {n : Type} [Finite n] (gen : n → ((ConeComplex.mk _ hK).rays c → ℝ))
    (hgen : LinearIndependent ℝ gen) (τc : Set n → (Δ.fan c).cones)
    (hτc : ∀ J, (τc J).1 = PointedCone.hull ℝ (gen '' J))
    {V : W₂.left.Opens} (hVO : V ≤ g.left ⁻¹ᵁ O) (β : V.toScheme ⟶ 𝔸(n; 𝐒)) [Smooth β]
    (hcrit : ∀ (J : Set n) (x : V.toScheme), qg (W₂.left.homOfLE hVO x) ∈
        Set.range ((Δ.fan c).affineToricChartι (τc J)) ↔
      ∀ i ∉ J, β x ∉ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 i})
    (z : V.toScheme) (hz : ∀ i, β z ∈ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 i}) :
    ∃ (V' : W₂.left.Opens) (h : V' ≤ V), V.ι z ∈ V' ∧
      ∃ e : n ≃ {r : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Ray //
          V.ι z ∈ toroidalBoundaryComplex.component r},
        (∀ (i : n) (x : V'.toScheme), β (W₂.left.homOfLE h x) ∈
            (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 i} ↔
          V'.ι x ∈ toroidalBoundaryComplex.component (e i).1) ∧
        ∀ (i : n) (c₀ : (ConeComplex.mk _ hK).Cell) (τ : (Δ.fan c₀).cones)
          (hτ : ∃ v ∈ τ.1, ∀ r : (ConeComplex.mk _ hK).rays c₀, 0 < v r)
          (hr : (ConeComplex.mk _ hK).rays c₀ ⊆ (ConeComplex.mk _ hK).rays c),
          (ConeComplex.mk _ hK).faceLE c₀ c →
          PointedCone.hull ℝ (gen '' {i}) = τ.1.map (ConeComplex.faceExtend hr) →
          (toroidalBoundaryComplex.component (e i).1 : Set W₂.left) =
            closure (hg.stratum c₀ τ hτ) := by
  obtain ⟨-, -, -, -, -, hmono, -, -⟩ := PreConeComplex.isRegular_iff.1 hK
  have hVι (x : V.toScheme) : (g.left ⁻¹ᵁ O).ι (W₂.left.homOfLE hVO x) = V.ι x := by
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
  have hbd (x : V.toScheme) : V.ι x ∈ U₂ ↔
      ∀ i, β x ∉ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 i} := by
    let x' := W₂.left.homOfLE hVO x
    have h1 : O.ι ((g.left ∣_ O) x') = g.left (V.ι x) := by
      rw [← hVι x, ← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    have h2 : b ((g.left ∣_ O) x') = (Δ.toricMap c).left (qg x') :=
      congrArg (fun k : (g.left ⁻¹ᵁ O).toScheme ⟶ _ => k x') hqg.w
    have h3 : g.left (V.ι x) ∈ U₃ ↔ ∀ r : (ConeComplex.mk _ hK).rays c,
        b ((g.left ∣_ O) x') ∉
          (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} := by
      constructor
      · intro hU r hr
        have h4 := (hcoord r _).1 hr
        rw [h1] at h4
        exact toroidalBoundaryComplex.component_subset_compl r.1 h4 hU
      · intro hall
        by_contra hU
        obtain ⟨r, hr⟩ := exists_mem_boundary_component (U := (U₃ : Set W₃.left)) U₃.isOpen hU
        obtain ⟨d, hd⟩ := toroidalBoundaryComplex.exists_mem_carrier (U := (U₃ : Set W₃.left))
          (g.left (V.ι x))
        have hdc := hO _ (h1 ▸ ((g.left ∣_ O) x').2) d hd
        have hrc : r ∈ (ConeComplex.mk _ hK).rays c := hmono _ _ hdc
          ((toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier d hd r).2 hr)
        exact hall ⟨r, hrc⟩ ((hcoord ⟨r, hrc⟩ _).2 (h1.symm ▸ hr))
    have hne : Nonempty (Δ.fan c).cones := ⟨τc ∅⟩
    have h5 : Set.range ((Δ.fan c).denseTorusι hne) =
        Set.range ((Δ.fan c).affineToricChartι (τc ∅)) := by
      have h6 : (τc ∅).1 = ⊥ := by
        rw [hτc, Set.image_empty]
        exact Submodule.span_empty
      have hf := ((Δ.fan c).isToricCone (τc ∅).2).salient.bot_isFaceOf
      let ρ : (Δ.fan c).cones := ⟨⊥, (Δ.fan c).mem_of_isFaceOf (τc ∅).2 hf⟩
      have hρ : ρ = τc ∅ := Subtype.ext h6.symm
      have h7 := (Δ.fan c).denseTorusι_face (τc ∅)
      have h8 := Fan.faceAffineToricSchemeMap_comp_affineToricChartι (Φ := Δ.fan c) (τ := ρ)
        (σ := τc ∅) hf
      rw [← hρ]
      exact congrArg (fun k : (Δ.fan c).denseTorus ⟶ (Δ.fan c).algebraicRealization => Set.range k)
        (h7.trans h8)
    have h7 := toricMap_denseTorus_iff Δ c hne (qg x')
    change qg x' ∈ Set.range ((Δ.fan c).denseTorusι hne) ↔ _ at h7
    rw [h5, hcrit ∅ x] at h7
    rw [hU₂]
    change g.left (V.ι x) ∈ U₃ ↔ _
    rw [h3, h2]
    exact h7.symm.trans ⟨fun h i => h i (Set.notMem_empty i), fun h i _ => h i⟩
  obtain ⟨V', h, hzV, e, he⟩ :=
    exists_boundary_components_of_coordinates (W := W₂) U₂ β hbd z hz
  refine ⟨V', h, hzV, e, he, fun i c₀ τ hτ hr hle hgeni => ?_⟩
  let σ := τc {i}
  have hσ : σ.1 = τ.1.map (ConeComplex.faceExtend hr) := (hτc _).trans hgeni
  have hbot : (τc ∅).1 = ⊥ := by
    rw [hτc, Set.image_empty]
    exact Submodule.span_empty
  have hgi : gen i ∈ σ.1 := by
    rw [hτc]
    exact Submodule.subset_span ⟨i, rfl, rfl⟩
  have hfaces (ρ : (Δ.fan c).cones) : ρ.1.IsFaceOf σ.1 ∧ ρ ≠ σ ↔ ρ = τc ∅ := by
    constructor
    · rintro ⟨hρ, hne⟩
      have h1 := PointedCone.IsFaceOf.eq_hull_inter_of_eq_hull hρ (hτc {i})
      by_cases hi : gen i ∈ ρ.1
      · refine absurd (Subtype.ext (le_antisymm hρ.le ?_)) hne
        rw [hτc, Set.image_singleton]
        exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hi)
      · refine Subtype.ext ?_
        have h2 : gen '' {i} ∩ (ρ.1 : Set _) = ∅ := by
          rw [Set.image_singleton]
          exact Set.singleton_inter_eq_empty.2 hi
        rw [hbot, h1, h2]
        exact Submodule.span_empty
    · rintro rfl
      refine ⟨?_, fun heq => ?_⟩
      · have h1 := (Δ.fan c).inf_isFaceOf_right (τc ∅).2 σ.2
        rwa [inf_eq_left.2 (hbot ▸ bot_le)] at h1
      · have h1 : gen i ∈ (τc ∅).1 := heq ▸ hgi
        rw [hbot] at h1
        exact hgen.ne_zero i ((Submodule.mem_bot _).1 h1)
  have horbit (x : V.toScheme) : V.ι x ∈ hg.stratum c₀ τ hτ ↔
      (∀ j ≠ i, β x ∉ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 j}) ∧
        β x ∈ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 i} := by
    have h1 := hg.mem_stratum_iff_of_coordinates hτ hle hr hO b hb hcoord hqg hσ
      (W₂.left.homOfLE hVO x)
    rw [hVι] at h1
    have h2 : (⋃ (ρ : (Δ.fan c).cones) (_ : ρ.1.IsFaceOf σ.1 ∧ ρ ≠ σ),
        Set.range ((Δ.fan c).affineToricChartι ρ)) =
        Set.range ((Δ.fan c).affineToricChartι (τc ∅)) := by
      simp only [hfaces, Set.iUnion_iUnion_eq_left]
    rw [h1, h2, Set.mem_sdiff, hcrit, hcrit]
    constructor
    · rintro ⟨h3, h4⟩
      refine ⟨fun j hj => h3 j hj, by_contra fun hi => h4 fun j _ => ?_⟩
      by_cases hj : j = i
      · exact hj ▸ hi
      · exact h3 j hj
    · rintro ⟨h3, h4⟩
      exact ⟨fun j hj => h3 j hj, fun h5 => h5 i (Set.notMem_empty i) h4⟩
  let C : Set W₂.left := toroidalBoundaryComplex.component (e i).1
  have hC : IsClosed C := (toroidalBoundaryComplex.component (e i).1).isClosed
  obtain ⟨η, hη⟩ := QuasiSober.sober
    (toroidalBoundaryComplex.component (e i).1).isIrreducible hC
  have hηV : η ∈ V' := (hη.mem_open_set_iff V'.isOpen).2 ⟨V.ι z, (e i).2, hzV⟩
  have hηC : η ∈ C := hη.mem
  let xη : V'.toScheme := ⟨η, hηV⟩
  have hVV (x : V'.toScheme) : V.ι (W₂.left.homOfLE h x) = V'.ι x := by
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
  have hηS : η ∈ hg.stratum c₀ τ hτ := by
    have h1 := (horbit (W₂.left.homOfLE h xη)).2 ⟨fun j hj hmem => ?_, (he i xη).2 hηC⟩
    · rwa [hVV] at h1
    have hηj : η ∈ toroidalBoundaryComplex.component (e j).1 := (he j xη).1 hmem
    refine toroidalBoundaryComplex.component_not_subset_of_ne (r := (e i).1) (r' := (e j).1)
      (fun heq => hj (e.injective (Subtype.ext heq))) ?_
    refine hη.def.symm.subset.trans ?_
    exact (toroidalBoundaryComplex.component (e j).1).isClosed.closure_subset_iff.2
      (Set.singleton_subset_iff.2 hηj)
  have hS : IsPreirreducible (hg.stratum c₀ τ hτ) := by
    have := hg.irreducibleSpace_closure_stratum hΔ c₀ τ hτ
    let Z : Closeds W₂.left := ⟨closure (hg.stratum c₀ τ hτ), isClosed_closure⟩
    let j := (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι
    have hj : Set.range j = closure (hg.stratum c₀ τ hτ) := by
      refine (Scheme.IdealSheafData.range_subschemeι _).trans ?_
      rw [Hironaka.Sequence.support_vanishingIdeal_eq]
      rfl
    have h1 : IsPreirreducible (Set.range j) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).isPreirreducible.image _ j.continuous.continuousOn
    exact isPreirreducible_iff_closure.1 (hj ▸ h1)
  change C = _
  refine Set.Subset.antisymm ?_ (closure_minimal ?_ hC)
  · exact hη.def.symm.subset.trans (closure_mono (Set.singleton_subset_iff.2 hηS))
  refine (subset_closure_inter_of_isPreirreducible_of_isOpen hS V'.isOpen ⟨η, hηS, hηV⟩).trans
    (closure_minimal ?_ hC)
  rintro y ⟨hyS, hyV⟩
  let x : V'.toScheme := ⟨y, hyV⟩
  have h1 : V.ι (W₂.left.homOfLE h x) ∈ hg.stratum c₀ τ hτ := by rwa [hVV]
  exact (he i x).1 ((horbit _).1 h1).2

end HodgeAtoms
