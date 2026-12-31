module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_stratum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_stratum.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.good_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.center_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.center_irreducible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.stratum_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.orbit_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_fan_support_simplicial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp.canonical_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp.cone_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp.cone_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp.chart_identification
import TauCeti.Geometry.Toric.Algebraic.Ray.Generation
import TauCeti.Geometry.Toric.Algebraic.Ray.Primitive
import Hironaka.Resolution.Algebraic.Kol07.ComponentwiseTransforms

/-!
# The boundary data of a stratum

A stratum of a realized subdivision with regular fans lies in one cell of the boundary complex of
the source, whose components are the closures of the strata of the rays of the cone.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.Toric TopologicalSpace

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A stratum lies in one cell of the source boundary complex, whose rays correspond to the rays
of the cone, each component being the closure of the stratum of its ray. -/
@[blueprint "exists_stratum_boundary_cell"]
theorem exists_stratum_boundary_cell {W₂ W₃ : Over 𝐒}
    [IsIntegral W₂.left] [IsSeparated W₂.hom] [LocallyOfFiniteType W₂.hom] [QuasiCompact W₂.hom]
    [IsIntegral W₃.left] [IsSeparated W₃.hom] [LocallyOfFiniteType W₃.hom] [QuasiCompact W₃.hom]
    {U₃ : W₃.left.Opens} {hK : (toroidalBoundaryComplex W₃.left (U₃ : Set W₃.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {g : W₂ ⟶ W₃}
    (hg : RealizesSubdivision W₃ W₂ U₃ hK Δ g) (hΔ : ∀ c, (Δ.fan c).IsRegular)
    (U₂ : W₂.left.Opens) (hU₂ : U₂ = g.left ⁻¹ᵁ U₃)
    [Finite (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Ray]
    (c : (ConeComplex.mk _ hK).Cell) (τ : (Δ.fan c).cones)
    (hτ : ∃ v ∈ τ.1, ∀ r : (ConeComplex.mk _ hK).rays c, 0 < v r) :
    ∃ (d : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Cell)
      (e : ToricRay τ.1 ≃ {a // a ∈ (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).rays d}),
      hg.stratum c τ hτ ⊆ toroidalBoundaryComplex.carrier d ∧
      ∀ (ρ : ToricRay τ.1) (c₁ : (ConeComplex.mk _ hK).Cell) (τ₁ : (Δ.fan c₁).cones)
        (hτ₁ : ∃ v ∈ τ₁.1, ∀ r : (ConeComplex.mk _ hK).rays c₁, 0 < v r)
        (hr : (ConeComplex.mk _ hK).rays c₁ ⊆ (ConeComplex.mk _ hK).rays c),
        (ConeComplex.mk _ hK).faceLE c₁ c →
        ρ.toPointedCone = τ₁.1.map (ConeComplex.faceExtend hr) →
        (toroidalBoundaryComplex.component (e ρ).1 : Set W₂.left) =
          closure (hg.stratum c₁ τ₁ hτ₁) := by
  classical
  have := hK.finite_ray
  let _ : ∀ c : (ConeComplex.mk _ hK).Cell, Fintype ((ConeComplex.mk _ hK).rays c) :=
    fun c => Fintype.ofFinite _
  obtain ⟨-, -, hrefl, -, -, -, -, -⟩ := PreConeComplex.isRegular_iff.1 hK
  let hi := (Δ.fan c).lattice
  have hτr : IsRegularCone ((Int.castAddHom ℝ).compLeft ((ConeComplex.mk _ hK).rays c)) τ.1 :=
    Fan.isRegular_iff.1 (hΔ c) _ τ.2
  have hτt := hτr.toIsToricCone
  obtain ⟨k, _, _, L, LR, hL, hprim, hσ⟩ := exists_orthant_coordinates hi hτr
  have := Fintype.ofFinite (ToricRay τ.1)
  let gen (ρ : ToricRay τ.1) : (ConeComplex.mk _ hK).rays c → ℝ := LR (Pi.single ρ 1, 0)
  have hgen_eq (ρ : ToricRay τ.1) : gen ρ = (Int.castAddHom ℝ).compLeft _
      (primitiveGenerator hi hτt ρ) := hprim ρ
  have hgen : LinearIndependent ℝ gen := by
    have h1 : LinearIndependent ℝ fun ρ : ToricRay τ.1 =>
        ((Pi.single ρ 1, 0) : (ToricRay τ.1 → ℝ) × (k → ℝ)) := by
      have h2 := (Pi.basisFun ℝ (ToricRay τ.1)).linearIndependent.map'
        (LinearMap.inl ℝ (ToricRay τ.1 → ℝ) (k → ℝ))
        (LinearMap.ker_eq_bot.2 LinearMap.inl_injective)
      have h3 : (LinearMap.inl ℝ (ToricRay τ.1 → ℝ) (k → ℝ)) ∘
          (Pi.basisFun ℝ (ToricRay τ.1)) = fun ρ => (Pi.single ρ 1, 0) := by
        funext ρ
        simp
      rwa [h3] at h2
    exact h1.map' LR.toLinearMap (LinearMap.ker_eq_bot.2 LR.injective)
  have hτgen : τ.1 = PointedCone.hull ℝ (Set.range gen) := by
    have h1 : Set.range gen = (Int.castAddHom ℝ).compLeft _ ''
        Set.range (primitiveGenerator hi hτt) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext hgen_eq)
    rw [h1]
    exact (hτt.hull_primitiveGenerator hi).symm
  have hsub (J : Set (ToricRay τ.1)) : (PointedCone.hull ℝ (gen '' J)).IsFaceOf τ.1 := by
    have h1 := isFaceOf_hull_of_subset (s := Set.range gen) (t := gen '' J)
      hgen.linearIndepOn_id (Set.image_subset_range _ _)
    rwa [← hτgen] at h1
  let τc (J : Set (ToricRay τ.1)) : (Δ.fan c).cones :=
    ⟨_, (Δ.fan c).mem_of_isFaceOf τ.2 (hsub J)⟩
  have hray (ρ : ToricRay τ.1) : ρ.toPointedCone = PointedCone.hull ℝ (gen '' {ρ}) := by
    rw [Set.image_singleton]
    refine ρ.eq_hull_singleton (hτt.salient.anti ρ.val.isFaceOf.le) ?_ (hgen.ne_zero ρ)
    rw [hgen_eq]
    exact primitiveGenerator_mem hi hτt ρ
  obtain ⟨X, j, p, hp, hj, hjr, hpj, hcrit, -⟩ :=
    exists_cone_chart L LR hL τ hσ
  have hnot (i : ToricRay τ.1) : τc {i}ᶜ ≠ τ := by
    intro h
    have h1 : gen i ∈ (τc {i}ᶜ).1 := by
      rw [h, hτgen]
      exact Submodule.subset_span ⟨i, rfl⟩
    refine hgen.notMem_span_image (s := {i}ᶜ) (x := i) (fun h2 => h2 rfl) ?_
    exact Submodule.span_le_restrictScalars {c : ℝ // 0 ≤ c} ℝ _ h1
  -- The components through a point of the stratum.
  have hpoint (x : W₂.left) (hx : x ∈ hg.stratum c τ hτ) :
      ∃ e : ToricRay τ.1 ≃ {a : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Ray //
          x ∈ toroidalBoundaryComplex.component a},
        ∀ (ρ : ToricRay τ.1) (c₁ : (ConeComplex.mk _ hK).Cell) (τ₁ : (Δ.fan c₁).cones)
          (hτ₁ : ∃ v ∈ τ₁.1, ∀ r : (ConeComplex.mk _ hK).rays c₁, 0 < v r)
          (hr : (ConeComplex.mk _ hK).rays c₁ ⊆ (ConeComplex.mk _ hK).rays c),
          (ConeComplex.mk _ hK).faceLE c₁ c →
          ρ.toPointedCone = τ₁.1.map (ConeComplex.faceExtend hr) →
          (toroidalBoundaryComplex.component (e ρ).1 : Set W₂.left) =
            closure (hg.stratum c₁ τ₁ hτ₁) := by
    have hxc := hg.apply_mem_carrier_of_mem_stratum c τ hτ hx
    obtain ⟨O, hxO, b, hbs, hO, hb, hcoord, qg, hqg⟩ := hg.exists_coordinates hxc
    let x' : (g.left ⁻¹ᵁ O).toScheme := ⟨x, hxO⟩
    have hqs : Smooth qg := MorphismProperty.of_isPullback (P := @Smooth) hqg inferInstance
    have horb := (hg.mem_stratum_iff_of_coordinates hτ (hrefl c) subset_rfl hO b hb hcoord hqg
      (ConeComplex.map_faceExtend_self subset_rfl τ.1).symm x').1 hx
    let V : W₂.left.Opens := (g.left ⁻¹ᵁ O).ι ''ᵁ (qg ⁻¹ᵁ j.opensRange)
    have hVO : V ≤ g.left ⁻¹ᵁ O := (g.left ⁻¹ᵁ O).ι_image_le _
    have hmem (y : (g.left ⁻¹ᵁ O).toScheme) (hy : qg y ∈ Set.range j) : (g.left ⁻¹ᵁ O).ι y ∈ V :=
      ⟨y, hy, rfl⟩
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
    have hcrit' (J : Set (ToricRay τ.1)) (y : V.toScheme) : qg (W₂.left.homOfLE hVO y) ∈
          Set.range ((Δ.fan c).affineToricChartι (τc J)) ↔
        ∀ i ∉ J, (w ≫ p) y ∉ (𝔸(ToricRay τ.1; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 i} := by
      rw [← hwx]
      exact hcrit J (τc J) rfl (w y)
    have hxV : x ∈ V := hmem x' (hjr ▸ horb.1)
    let z : V.toScheme := ⟨x, hxV⟩
    have hzx : W₂.left.homOfLE hVO z = x' := (g.left ⁻¹ᵁ O).ι.isOpenEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      rfl)
    have hz (i : ToricRay τ.1) : (w ≫ p) z ∈
        (𝔸(ToricRay τ.1; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 i} := by
      by_contra hi0
      have h1 := (hcrit' {i}ᶜ z).2 fun i' hi' => by
        obtain rfl : i' = i := not_not.1 hi'
        exact hi0
      rw [hzx] at h1
      exact horb.2 (Set.mem_iUnion₂.2 ⟨τc {i}ᶜ, ⟨hsub _, hnot i⟩, h1⟩)
    have : Smooth (w ≫ p) := inferInstance
    obtain ⟨V', h, hzV, e, -, he⟩ := exists_boundary_components_eq_closure_strata hg hΔ U₂ hU₂ c
      hO b hb hcoord hqg gen hgen τc (fun _ => rfl) hVO (w ≫ p) hcrit' z hz
    refine ⟨e, fun ρ c₁ τ₁ hτ₁ hr hle hρ => ?_⟩
    exact he ρ c₁ τ₁ hτ₁ hr hle ((hray ρ).symm.trans hρ)
  obtain ⟨x₀, hx₀⟩ : (hg.stratum c τ hτ).Nonempty :=
    closure_nonempty_iff.1 (hg.isConnected_closure_stratum hΔ c τ hτ).nonempty
  obtain ⟨d, hd⟩ := toroidalBoundaryComplex.exists_mem_carrier (U := (U₂ : Set W₂.left)) x₀
  obtain ⟨e₀, he₀⟩ := hpoint x₀ hx₀
  have hrays (a : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Ray) :
      a ∈ (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).rays d ↔
        x₀ ∈ toroidalBoundaryComplex.component a :=
    toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier d hd a
  refine ⟨d, e₀.trans (Equiv.subtypeEquivRight fun a => (hrays a).symm), ?_,
    fun ρ c₁ τ₁ hτ₁ hr hle hρ => he₀ ρ c₁ τ₁ hτ₁ hr hle hρ⟩
  -- The components through a point do not depend on the point of the stratum.
  have hsame (x y : W₂.left) (hx : x ∈ hg.stratum c τ hτ) (hy : y ∈ hg.stratum c τ hτ)
      (a : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Ray)
      (ha : x ∈ toroidalBoundaryComplex.component a) : y ∈ toroidalBoundaryComplex.component a := by
    obtain ⟨ex, hex⟩ := hpoint x hx
    obtain ⟨ey, hey⟩ := hpoint y hy
    let ρ := ex.symm ⟨a, ha⟩
    obtain ⟨c₁, hr, τ₁, hle, hρ, hτ₁⟩ := Δ.exists_interior_face_cone c
      ⟨ρ.toPointedCone, (Δ.fan c).mem_of_isFaceOf τ.2 ρ.val.isFaceOf⟩
    have h1 : (toroidalBoundaryComplex.component a : Set W₂.left) =
        toroidalBoundaryComplex.component (ey ρ).1 := by
      have h2 := hex ρ c₁ τ₁ hτ₁ hr hle hρ
      rw [show (ex ρ).1 = a from congrArg Subtype.val (ex.apply_symm_apply _)] at h2
      exact h2.trans (hey ρ c₁ τ₁ hτ₁ hr hle hρ).symm
    exact (Set.ext_iff.1 h1 y).2 (ey ρ).2
  have hS : IsPreirreducible (hg.stratum c τ hτ) := by
    have := hg.irreducibleSpace_closure_stratum hΔ c τ hτ
    let Z : Closeds W₂.left := ⟨closure (hg.stratum c τ hτ), isClosed_closure⟩
    let i := (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι
    have hi : Set.range i = closure (hg.stratum c τ hτ) := by
      refine (Scheme.IdealSheafData.range_subschemeι _).trans ?_
      rw [Hironaka.Sequence.support_vanishingIdeal_eq]
      rfl
    have h1 : IsPreirreducible (Set.range i) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).isPreirreducible.image _ i.continuous.continuousOn
    exact isPreirreducible_iff_closure.1 (hi ▸ h1)
  have hlevel : hg.stratum c τ hτ ⊆ {y | ∀ a, y ∈ toroidalBoundaryComplex.component a ↔
      a ∈ (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).rays d} := fun y hy a =>
    ⟨fun h => (hrays a).2 (hsame y x₀ hy hx₀ a h),
      fun h => hsame x₀ y hx₀ hy a ((hrays a).1 h)⟩
  rw [toroidalBoundaryComplex.carrier_eq_connectedComponentIn d hd]
  exact hS.isPreconnected.subset_connectedComponentIn hx₀ hlevel

/-- The stratum of a cone lies in the closure of the stratum of each of its faces. -/
@[blueprint "stratum_subset_closure_stratum"]
theorem stratum_subset_closure_stratum {W₂ W₃ : Over 𝐒}
    [IsIntegral W₂.left] [IsSeparated W₂.hom] [LocallyOfFiniteType W₂.hom] [QuasiCompact W₂.hom]
    [IsIntegral W₃.left] [IsSeparated W₃.hom] [LocallyOfFiniteType W₃.hom] [QuasiCompact W₃.hom]
    {U₃ : W₃.left.Opens} {hK : (toroidalBoundaryComplex W₃.left (U₃ : Set W₃.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {g : W₂ ⟶ W₃}
    (hg : RealizesSubdivision W₃ W₂ U₃ hK Δ g) (hΔ : ∀ c, (Δ.fan c).IsRegular)
    (c : (ConeComplex.mk _ hK).Cell) (τ τ' : (Δ.fan c).cones)
    (hτ : ∃ v ∈ τ.1, ∀ r : (ConeComplex.mk _ hK).rays c, 0 < v r)
    (hface : τ'.1.IsFaceOf τ.1)
    (c₁ : (ConeComplex.mk _ hK).Cell) (τ₁ : (Δ.fan c₁).cones)
    (hτ₁ : ∃ v ∈ τ₁.1, ∀ r : (ConeComplex.mk _ hK).rays c₁, 0 < v r)
    (hr : (ConeComplex.mk _ hK).rays c₁ ⊆ (ConeComplex.mk _ hK).rays c)
    (hle : (ConeComplex.mk _ hK).faceLE c₁ c)
    (h : τ'.1 = τ₁.1.map (ConeComplex.faceExtend hr)) :
    hg.stratum c τ hτ ⊆ closure (hg.stratum c₁ τ₁ hτ₁) := by
  classical
  have := hK.finite_ray
  let _ : ∀ c : (ConeComplex.mk _ hK).Cell, Fintype ((ConeComplex.mk _ hK).rays c) :=
    fun c => Fintype.ofFinite _
  obtain ⟨-, -, hrefl, -, -, -, -, -⟩ := PreConeComplex.isRegular_iff.1 hK
  intro x hx
  have hxc := hg.apply_mem_carrier_of_mem_stratum c τ hτ hx
  obtain ⟨O, hxO, b, hbs, hO, hb, hcoord, qg, hqg⟩ := hg.exists_coordinates hxc
  let x' : (g.left ⁻¹ᵁ O).toScheme := ⟨x, hxO⟩
  have horb := (hg.mem_stratum_iff_of_coordinates hτ (hrefl c) subset_rfl hO b hb hcoord hqg
    (ConeComplex.map_faceExtend_self subset_rfl τ.1).symm x').1 hx
  refine (hg.mem_closure_stratum_iff hΔ hτ₁ hle hr hO b hb hcoord hqg h x').2 ?_
  refine (mem_coneClosedSet (Δ.fan c) τ' _).2 fun σ hσ => hface.le.trans ?_
  have h1 : qg x' ∈ Set.range ((Δ.fan c).affineToricChartι (σ ⊓ τ)) := by
    rw [← Fan.range_affineToricChartι_inter_range_affineToricChartι]
    exact ⟨hσ, horb.1⟩
  by_contra hcon
  refine horb.2 (Set.mem_iUnion₂.2 ⟨σ ⊓ τ, ⟨(Δ.fan c).inf_isFaceOf_right σ.2 τ.2,
    fun heq => hcon ?_⟩, h1⟩)
  exact (congrArg Subtype.val heq).symm.le.trans inf_le_left

end HodgeAtoms
