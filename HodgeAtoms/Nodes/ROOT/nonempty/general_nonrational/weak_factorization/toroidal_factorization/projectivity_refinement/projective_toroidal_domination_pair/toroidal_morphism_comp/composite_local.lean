module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_stratum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.stratum_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.chart_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp.canonical_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp.chart_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp.cone_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_fan_support_simplicial
import TauCeti.Geometry.Toric.Algebraic.Ray.Generation
import TauCeti.Geometry.Toric.Algebraic.Ray.Primitive

/-!
# The local shape of the first morphism over a chart of the second
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.Toric

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Over a coordinate chart of `g`, the morphism `f` is near every point the pullback of the toric
morphism from the refined fan `D` to the fan of `Δ`. -/
@[blueprint "exists_isPullback_composite_chart"]
theorem exists_isPullback_composite_chart {W₁ W₂ W₃ : Over 𝐒}
    [IsIntegral W₁.left] [IsSeparated W₁.hom] [LocallyOfFiniteType W₁.hom] [QuasiCompact W₁.hom]
    [IsIntegral W₂.left] [IsSeparated W₂.hom] [LocallyOfFiniteType W₂.hom] [QuasiCompact W₂.hom]
    [IsIntegral W₃.left] [IsSeparated W₃.hom] [LocallyOfFiniteType W₃.hom] [QuasiCompact W₃.hom]
    {U₃ : W₃.left.Opens} {hK : (toroidalBoundaryComplex W₃.left (U₃ : Set W₃.left)).IsRegular}
    {Δ D : (ConeComplex.mk _ hK).Subdivision} {g : W₂ ⟶ W₃}
    (hg : RealizesSubdivision W₃ W₂ U₃ hK Δ g) (hΔ : ∀ c, (Δ.fan c).IsRegular)
    (hsub : ∀ c, (D.fan c).IsSubdivision (Δ.fan c))
    (U₂ : W₂.left.Opens) (hU₂ : U₂ = g.left ⁻¹ᵁ U₃)
    {hK₂ : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular}
    {Δf : (ConeComplex.mk _ hK₂).Subdivision} {f : W₁ ⟶ W₂}
    (hf : RealizesSubdivision W₂ W₁ U₂ hK₂ Δf f)
    (hD : ∀ (c : (ConeComplex.mk _ hK).Cell) (σ : (Δ.fan c).cones),
        ∃ (k : Type) (_ : Finite k)
          (L : (ToricRay σ.1 → ℤ) × (k → ℤ) ≃+ ((ConeComplex.mk _ hK).rays c → ℤ))
          (LR : ((ToricRay σ.1 → ℝ) × (k → ℝ)) ≃ₗ[ℝ] ((ConeComplex.mk _ hK).rays c → ℝ))
          (d : (ConeComplex.mk _ hK₂).Cell) (e : ToricRay σ.1 ≃ (ConeComplex.mk _ hK₂).rays d),
          (∀ x y, LR ((Int.castAddHom ℝ).compLeft _ x, (Int.castAddHom ℝ).compLeft _ y) =
            (Int.castAddHom ℝ).compLeft _ (L (x, y))) ∧
          PointedCone.map LR.toLinearMap
            ((PointedCone.positive ℝ (ToricRay σ.1 → ℝ)).prod (⊥ : PointedCone ℝ (k → ℝ))) =
              σ.1 ∧
          (∀ [DecidableEq (ToricRay σ.1)] (ρ : ToricRay σ.1),
            LR (Pi.single ρ 1, 0) ∈ ρ.toPointedCone) ∧
          (∀ (ρ : ToricRay σ.1) (c₁ : (ConeComplex.mk _ hK).Cell) (τ₁ : (Δ.fan c₁).cones)
            (hτ₁ : ∃ v ∈ τ₁.1, ∀ r : (ConeComplex.mk _ hK).rays c₁, 0 < v r)
            (hr : (ConeComplex.mk _ hK).rays c₁ ⊆ (ConeComplex.mk _ hK).rays c),
            (ConeComplex.mk _ hK).faceLE c₁ c →
            ρ.toPointedCone = τ₁.1.map (ConeComplex.faceExtend hr) →
            (toroidalBoundaryComplex.component (e ρ).1 : Set W₂.left) =
              closure (hg.stratum c₁ τ₁ hτ₁)) ∧
          (∀ (c₁ : (ConeComplex.mk _ hK).Cell) (τ₁ : (Δ.fan c₁).cones)
            (hτ₁ : ∃ v ∈ τ₁.1, ∀ r : (ConeComplex.mk _ hK).rays c₁, 0 < v r)
            (hr : (ConeComplex.mk _ hK).rays c₁ ⊆ (ConeComplex.mk _ hK).rays c),
            (ConeComplex.mk _ hK).faceLE c₁ c →
            σ.1 = τ₁.1.map (ConeComplex.faceExtend hr) →
            hg.stratum c₁ τ₁ hτ₁ ⊆ toroidalBoundaryComplex.carrier d) ∧
          {κ | κ ∈ (D.fan c).cones ∧ κ ≤ σ.1} =
            PointedCone.map (LR.toLinearMap ∘ₗ
              LinearMap.inl ℝ (ToricRay σ.1 → ℝ) (k → ℝ) ∘ₗ
              (LinearEquiv.funCongrLeft ℝ ℝ e).toLinearMap) '' (Δf.fan d).cones)
    [∀ c, Fintype ((ConeComplex.mk _ hK).rays c)]
    (c : (ConeComplex.mk _ hK).Cell) (O : W₃.left.Opens)
    (hO : ∀ z ∈ O, ∀ d : (ConeComplex.mk _ hK).Cell,
      z ∈ toroidalBoundaryComplex.carrier d → (ConeComplex.mk _ hK).faceLE d c)
    (b : O.toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays c; 𝐒)) (hbs : Smooth b)
    (hb : b ≫ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒) ↘ 𝐒) = O.ι ≫ W₃.hom)
    (hcoord : ∀ (r : (ConeComplex.mk _ hK).rays c) (x : O.toScheme),
      b x ∈ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
        O.ι x ∈ toroidalBoundaryComplex.component r.1)
    (qg : (g.left ⁻¹ᵁ O).toScheme ⟶ (Δ.fan c).algebraicRealization)
    (hqg : IsPullback (g.left ∣_ O) qg b (Δ.toricMap c).left)
    (z : (g.left ⁻¹ᵁ O).toScheme) :
    ∃ V : (g.left ⁻¹ᵁ O).toScheme.Opens, z ∈ V ∧
      ∃ q, IsPullback ((f.left ∣_ (g.left ⁻¹ᵁ O)) ∣_ V) q (V.ι ≫ qg)
        (hsub c).toFanHom.algebraicMap := by
  classical
  have := hbs
  have := hK.finite_ray
  have := hK₂.finite_ray
  have : JacobsonSpace W₂.left := LocallyOfFiniteType.jacobsonSpace W₂.hom
  obtain ⟨x₀, ⟨hx₀z, hx₀O⟩, hx₀c⟩ : ((closure {(g.left ⁻¹ᵁ O).ι z} ∩
      (g.left ⁻¹ᵁ O : Set W₂.left)) ∩ closedPoints W₂.left).Nonempty :=
    nonempty_inter_closedPoints ⟨_, subset_closure rfl, z.2⟩
      (isClosed_closure.isLocallyClosed.inter (g.left ⁻¹ᵁ O).isOpen.isLocallyClosed)
  let x' : (g.left ⁻¹ᵁ O).toScheme := ⟨x₀, hx₀O⟩
  -- The smallest cone whose chart contains the image of the closed point.
  obtain ⟨σ, hσmin⟩ : ∃ σ : (Δ.fan c).cones,
      Minimal (· ∈ {σ : (Δ.fan c).cones | qg x' ∈ Set.range ((Δ.fan c).affineToricChartι σ)}) σ := by
    have : Finite (Δ.fan c).cones := (Δ.fan c).finite_cones.to_subtype
    obtain ⟨σ₀, y, hy⟩ := (Δ.fan c).exists_affineToricChartι_apply_eq (qg x')
    exact (Set.toFinite _).exists_minimal ⟨σ₀, y, hy⟩
  obtain ⟨c₀, hr₀, τ, hle₀, hστ, hτ⟩ := Δ.exists_interior_face_cone c σ
  have horb : x₀ ∈ hg.stratum c₀ τ hτ := by
    refine (hg.mem_stratum_iff_of_coordinates hτ hle₀ hr₀ hO b hb hcoord hqg hστ x').2
      ⟨hσmin.1, fun h => ?_⟩
    obtain ⟨κ, ⟨hκσ, hne⟩, hκ⟩ := Set.mem_iUnion₂.1 h
    exact hne (le_antisymm hκσ.le (hσmin.2 hκ hκσ.le))
  obtain ⟨k, _, L, LR, d, e, hL, hσ, hray, hcomp, hcarrier, hcones⟩ := hD c σ
  have hx₀d : x₀ ∈ toroidalBoundaryComplex.carrier d := hcarrier c₀ τ hτ hr₀ hle₀ hστ horb
  -- The chart of the cone, in the coordinates of the cell of the source.
  let _ : Fintype ((ConeComplex.mk _ hK₂).rays d) := Fintype.ofFinite _
  let L' : ((ConeComplex.mk _ hK₂).rays d → ℤ) × (k → ℤ) ≃+ ((ConeComplex.mk _ hK).rays c → ℤ) :=
    (AddEquiv.prodCongr (LinearEquiv.funCongrLeft ℤ ℤ e).toAddEquiv (AddEquiv.refl _)).trans L
  let LR' : (((ConeComplex.mk _ hK₂).rays d → ℝ) × (k → ℝ)) ≃ₗ[ℝ]
      ((ConeComplex.mk _ hK).rays c → ℝ) :=
    (LinearEquiv.prodCongr (LinearEquiv.funCongrLeft ℝ ℝ e) (LinearEquiv.refl ℝ _)).trans LR
  have hσ' : PointedCone.map LR'.toLinearMap ((PointedCone.positive ℝ
      ((ConeComplex.mk _ hK₂).rays d → ℝ)).prod (⊥ : PointedCone ℝ (k → ℝ))) = σ.1 := by
    refine Eq.trans ?_ hσ
    ext v
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      refine ⟨(LinearEquiv.funCongrLeft ℝ ℝ e x, y), ⟨?_, hy⟩, rfl⟩
      exact (PointedCone.mem_positive ℝ _).2 fun ρ => (PointedCone.mem_positive ℝ _).1 hx (e ρ)
    · rintro ⟨⟨a, y⟩, ⟨ha, hy⟩, rfl⟩
      refine ⟨(a ∘ e.symm, y), ⟨(PointedCone.mem_positive ℝ _).2 fun r =>
        (PointedCone.mem_positive ℝ _).1 ha _, hy⟩, ?_⟩
      change LR (LinearEquiv.funCongrLeft ℝ ℝ e (a ∘ e.symm), y) = LR (a, y)
      have h1 : LinearEquiv.funCongrLeft ℝ ℝ e (a ∘ e.symm) = a := by
        funext ρ
        rw [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Function.comp_apply,
          e.symm_apply_apply]
      rw [h1]
  obtain ⟨X, j, p, hp, hj, hjr, hpj, hcrit, hpull⟩ :=
    exists_cone_chart L' LR' (fun x y => hL _ _) σ hσ'
  let gen (a : (ConeComplex.mk _ hK₂).rays d) : (ConeComplex.mk _ hK).rays c → ℝ :=
    LR' (Pi.single a 1, 0)
  have hgen : LinearIndependent ℝ gen := by
    have h1 : LinearIndependent ℝ fun a : (ConeComplex.mk _ hK₂).rays d =>
        ((Pi.single a 1, 0) : ((ConeComplex.mk _ hK₂).rays d → ℝ) × (k → ℝ)) := by
      have h2 := (Pi.basisFun ℝ ((ConeComplex.mk _ hK₂).rays d)).linearIndependent.map'
        (LinearMap.inl ℝ ((ConeComplex.mk _ hK₂).rays d → ℝ) (k → ℝ))
        (LinearMap.ker_eq_bot.2 LinearMap.inl_injective)
      have h3 : (LinearMap.inl ℝ ((ConeComplex.mk _ hK₂).rays d → ℝ) (k → ℝ)) ∘
          (Pi.basisFun ℝ ((ConeComplex.mk _ hK₂).rays d)) = fun a => (Pi.single a 1, 0) := by
        funext a
        simp
      rwa [h3] at h2
    exact h1.map' LR'.toLinearMap (LinearMap.ker_eq_bot.2 LR'.injective)
  have hσr : IsRegularCone ((Int.castAddHom ℝ).compLeft ((ConeComplex.mk _ hK).rays c)) σ.1 :=
    Fan.isRegular_iff.1 (hΔ c) _ σ.2
  have hσt := hσr.toIsToricCone
  have hgen_mem (a : (ConeComplex.mk _ hK₂).rays d) : gen a ∈ (e.symm a).toPointedCone := by
    have h1 : gen a = LR (Pi.single (e.symm a) 1, 0) := by
      have h2 : LinearEquiv.funCongrLeft ℝ ℝ e (Pi.single a 1) = Pi.single (e.symm a) 1 := by
        funext ρ
        rw [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
        simp only [Pi.single_apply, ← e.eq_symm_apply]
      change LR (LinearEquiv.funCongrLeft ℝ ℝ e (Pi.single a 1), 0) = _
      rw [h2]
    rw [h1]
    exact hray (e.symm a)
  have hraygen (a : (ConeComplex.mk _ hK₂).rays d) :
      (e.symm a).toPointedCone = PointedCone.hull ℝ (gen '' {a}) := by
    rw [Set.image_singleton]
    exact (e.symm a).eq_hull_singleton (hσt.salient.anti (e.symm a).val.isFaceOf.le)
      (hgen_mem a) (hgen.ne_zero a)
  have hσgen : σ.1 = PointedCone.hull ℝ (Set.range gen) := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · refine (hσt.hull_primitiveGenerator (Δ.fan c).lattice).symm.le.trans (Submodule.span_le.2 ?_)
      rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
      have h1 : (Int.castAddHom ℝ).compLeft _
          (primitiveGenerator (Δ.fan c).lattice hσt ρ) ∈ ρ.toPointedCone :=
        primitiveGenerator_mem (Δ.fan c).lattice hσt ρ
      have h2 := hraygen (e ρ)
      rw [e.symm_apply_apply, Set.image_singleton] at h2
      rw [h2] at h1
      exact Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self (e ρ))) h1
    · rintro _ ⟨a, rfl⟩
      exact (e.symm a).val.isFaceOf.le (hgen_mem a)
  have hface (J : Set ((ConeComplex.mk _ hK₂).rays d)) :
      (PointedCone.hull ℝ (gen '' J)).IsFaceOf σ.1 := by
    have h1 := isFaceOf_hull_of_subset (s := Set.range gen) (t := gen '' J)
      hgen.linearIndepOn_id (Set.image_subset_range _ _)
    rwa [← hσgen] at h1
  let τc (J : Set ((ConeComplex.mk _ hK₂).rays d)) : (Δ.fan c).cones :=
    ⟨_, (Δ.fan c).mem_of_isFaceOf σ.2 (hface J)⟩
  -- The coordinates near the closed point.
  have hqs : Smooth qg := MorphismProperty.of_isPullback (P := @Smooth) hqg inferInstance
  let V : W₂.left.Opens := (g.left ⁻¹ᵁ O).ι ''ᵁ (qg ⁻¹ᵁ j.opensRange)
  have hVO : V ≤ g.left ⁻¹ᵁ O := (g.left ⁻¹ᵁ O).ι_image_le _
  have hlift : Set.range (W₂.left.homOfLE hVO ≫ qg) ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨w, hw, hwy⟩ := y.2
    have h1 : W₂.left.homOfLE hVO y = w := (g.left ⁻¹ᵁ O).ι.isOpenEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      exact hwy.symm)
    rw [Scheme.Hom.comp_apply, h1]
    exact hw
  let w := IsOpenImmersion.lift j (W₂.left.homOfLE hVO ≫ qg) hlift
  have hw : w ≫ j = W₂.left.homOfLE hVO ≫ qg := IsOpenImmersion.lift_fac _ _ _
  have hws : Smooth w := by
    have : IsOpenImmersion j := hj
    have h1 : IsPullback w (𝟙 _) j (W₂.left.homOfLE hVO ≫ qg) := by
      refine IsOpenImmersion.isPullback _ _ _ _ ((Category.id_comp _).trans hw.symm) ?_
      rw [Scheme.Hom.opensRange_of_isIso (𝟙 V.toScheme)]
      exact top_le_iff.1 fun y _ => hlift ⟨y, rfl⟩
    have h2 : Smooth (W₂.left.homOfLE hVO ≫ qg) :=
      MorphismProperty.comp_mem (@Smooth) _ _ inferInstance hqs
    exact MorphismProperty.of_isPullback (P := @Smooth) h1.flip h2
  have hwx (y : V.toScheme) : j (w y) = qg (W₂.left.homOfLE hVO y) :=
    congrArg (fun f : V.toScheme ⟶ (Δ.fan c).algebraicRealization => f y) hw
  have hcrit' (J : Set ((ConeComplex.mk _ hK₂).rays d)) (y : V.toScheme) :
      qg (W₂.left.homOfLE hVO y) ∈ Set.range ((Δ.fan c).affineToricChartι (τc J)) ↔
        ∀ i ∉ J, (w ≫ p) y ∉ (𝔸((ConeComplex.mk _ hK₂).rays d; 𝐒)).zeroLocus (U := ⊤)
          {AffineSpace.coord 𝐒 i} := by
    rw [← hwx]
    exact hcrit J (τc J) rfl (w y)
  have hxV : x₀ ∈ V := ⟨x', show qg x' ∈ Set.range j from hjr ▸ hσmin.1, rfl⟩
  let z₀ : V.toScheme := ⟨x₀, hxV⟩
  have hzx : W₂.left.homOfLE hVO z₀ = x' := (g.left ⁻¹ᵁ O).ι.isOpenEmbedding.injective (by
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
    rfl)
  have hz (i : (ConeComplex.mk _ hK₂).rays d) : (w ≫ p) z₀ ∈
      (𝔸((ConeComplex.mk _ hK₂).rays d; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 i} := by
    by_contra hi0
    have h1 := (hcrit' {i}ᶜ z₀).2 fun i' hi' => by
      obtain rfl : i' = i := not_not.1 hi'
      exact hi0
    rw [hzx] at h1
    have h2 := hσmin.2 (y := τc {i}ᶜ) h1 (hface _).le
    have h3 : gen i ∈ (τc {i}ᶜ).1 := by
      refine h2 ?_
      rw [hσgen]
      exact Submodule.subset_span ⟨i, rfl⟩
    refine hgen.notMem_span_image (s := {i}ᶜ) (x := i) (fun h4 => h4 rfl) ?_
    exact Submodule.span_le_restrictScalars {c : ℝ // 0 ≤ c} ℝ _ h3
  have : Smooth (w ≫ p) := inferInstance
  obtain ⟨V', hV', hzV', e', he', hclos⟩ := exists_boundary_components_eq_closure_strata hg hΔ U₂
    hU₂ c hO b hb hcoord hqg gen hgen τc (fun _ => rfl) hVO (w ≫ p) hcrit' z₀ hz
  have hsame (a : (ConeComplex.mk _ hK₂).rays d) : (e' a).1 = a.1 := by
    obtain ⟨c₁, hr₁, τ₁, hle₁, hρ, hτ₁⟩ := Δ.exists_interior_face_cone c
      ⟨(e.symm a).toPointedCone, (Δ.fan c).mem_of_isFaceOf σ.2 (e.symm a).val.isFaceOf⟩
    have h1 := hcomp (e.symm a) c₁ τ₁ hτ₁ hr₁ hle₁ hρ
    have h2 := hclos a c₁ τ₁ hτ₁ hr₁ hle₁ ((hraygen a).symm.trans hρ)
    rw [e.apply_symm_apply] at h1
    exact toroidalBoundaryComplex.component_injective
      (TopologicalSpace.IrreducibleCloseds.ext (h2.trans h1.symm))
  -- The first morphism over these coordinates.
  have hbs' : Smooth (W₂.left.homOfLE hV' ≫ w ≫ p) :=
    MorphismProperty.comp_mem (@Smooth) _ _ inferInstance inferInstance
  have hqgS : qg ≫ (Δ.fan c).algebraicRealizationStructureMap =
      (g.left ⁻¹ᵁ O).ι ≫ W₂.hom := by
    have h1 : (Δ.toricMap c).left ≫ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒) ↘ 𝐒) =
        (Δ.fan c).algebraicRealizationStructureMap := Over.w (Δ.toricMap c)
    rw [← h1]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hqg.w.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg _ hb).trans
        ((morphismRestrict_ι_assoc _ _ _).trans (congrArg _ (Over.w g))))))
  have hbS : (W₂.left.homOfLE hV' ≫ w ≫ p) ≫ (𝔸((ConeComplex.mk _ hK₂).rays d; 𝐒) ↘ 𝐒) =
      V'.ι ≫ W₂.hom := by
    rw [Category.assoc, Category.assoc, hpj, reassoc_of% hw, hqgS, Scheme.homOfLE_ι_assoc,
      Scheme.homOfLE_ι_assoc]
  obtain ⟨V'', hV'', hxV'', q₁, hq₁⟩ := hf.exists_isPullback hx₀c hx₀d
    (show x₀ ∈ V' from hzV') (W₂.left.homOfLE hV' ≫ w ≫ p) hbS (fun r x => by
      rw [show (W₂.left.homOfLE hV' ≫ w ≫ p) x = (w ≫ p) (W₂.left.homOfLE hV' x) from rfl,
        he' r x, hsame r])
  have hVV : V'' ≤ V := hV''.trans hV'
  have hVg : V'' ≤ g.left ⁻¹ᵁ O := hVV.trans hVO
  have hq₂ : IsPullback (f.left ∣_ V'') q₁ ((W₂.left.homOfLE hVV ≫ w) ≫ p)
      ((Δf.isSubdivision_affineSpace d).toFanHom.algebraicMap ≫
        (Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ ((ConeComplex.mk _ hK₂).rays d))
          (Δf.fan d).lattice).hom) := by
    have h1 : (W₂.left.homOfLE hVV ≫ w) ≫ p =
        W₂.left.homOfLE hV'' ≫ W₂.left.homOfLE hV' ≫ w ≫ p := by
      rw [Category.assoc, Scheme.homOfLE_homOfLE_assoc]
    rw [h1, ← Δf.toricMap_left d]
    exact hq₁
  obtain ⟨q', hq'⟩ := hpull (Δf.fan d) (Δf.fan d) _ (Δf.isSubdivision_affineSpace d) rfl (D.fan c)
    (hsub c) hcones (f.left ∣_ V'') q₁ (W₂.left.homOfLE hVV ≫ w) hq₂
  have hwj : (W₂.left.homOfLE hVV ≫ w) ≫ j = W₂.left.homOfLE hVg ≫ qg := by
    rw [Category.assoc, hw, Scheme.homOfLE_homOfLE_assoc]
  rw [hwj] at hq'
  -- Move the square to the open subscheme of the preimage of `O`.
  let V₀ : (g.left ⁻¹ᵁ O).toScheme.Opens := (g.left ⁻¹ᵁ O).ι ⁻¹ᵁ V''
  have hzV₀ : z ∈ V₀ :=
    (specializes_iff_mem_closure.2 hx₀z).mem_open V''.isOpen hxV''
  have hrange : Set.range (V₀.ι ≫ (g.left ⁻¹ᵁ O).ι) = Set.range V''.ι := by
    ext y
    rw [Scheme.Opens.range_ι]
    constructor
    · rintro ⟨u, rfl⟩
      exact u.2
    · intro hy
      exact ⟨⟨⟨y, hVg hy⟩, hy⟩, rfl⟩
  let E := IsOpenImmersion.isoOfRangeEq (V₀.ι ≫ (g.left ⁻¹ᵁ O).ι) V''.ι hrange
  have hE : E.hom ≫ V''.ι = V₀.ι ≫ (g.left ⁻¹ᵁ O).ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hE' : E.hom ≫ W₂.left.homOfLE hVg = V₀.ι := by
    rw [← cancel_mono (g.left ⁻¹ᵁ O).ι, Category.assoc, Scheme.homOfLE_ι, hE]
  have houter := (isPullback_morphismRestrict (f.left ∣_ (g.left ⁻¹ᵁ O)) V₀).paste_vert
    (isPullback_morphismRestrict f.left (g.left ⁻¹ᵁ O))
  have hin := isPullback_morphismRestrict f.left V''
  have hcond : (((f.left ∣_ (g.left ⁻¹ᵁ O)) ∣_ V₀) ≫ E.hom) ≫ V''.ι =
      ((((f.left ∣_ (g.left ⁻¹ᵁ O)) ⁻¹ᵁ V₀).ι ≫ (f.left ⁻¹ᵁ g.left ⁻¹ᵁ O).ι)) ≫ f.left := by
    rw [Category.assoc, hE]
    exact houter.w
  let m := hin.lift _ _ hcond
  have hm : IsPullback m ((f.left ∣_ (g.left ⁻¹ᵁ O)) ∣_ V₀) (f.left ∣_ V'') E.hom := by
    refine IsPullback.of_right ?_ (hin.lift_fst _ _ hcond) hin.flip
    rw [hin.lift_snd _ _ hcond, hE]
    exact houter.flip
  have hfinal := (hm.paste_horiz hq'.flip).flip
  rw [reassoc_of% hE'] at hfinal
  exact ⟨V₀, hzV₀, _, hfinal⟩

end HodgeAtoms
