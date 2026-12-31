module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.coordinate_subspace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.face_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.local_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_source_chart.fan_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.zero_face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.coordinate_units
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.toric_unit_twist

/-!
# The toric chart of a point of a realization does not depend on the coordinates

Over open subsets of `W` with coordinate maps, a morphism `f : W' ⟶ W` is the pullback of the toric
morphisms of a subdivision. For a point of `W'` over a common face of two cells, the cone charts
containing its images under the two projections correspond to each other.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

private theorem isSeparated_left_of_hom {S : Scheme.{0}} {X Y : Over S} (g : X ⟶ Y)
    [h : IsSeparated X.hom] : IsSeparated g.left := by
  rw [← Over.w g] at h
  exact IsSeparated.of_comp g.left Y.hom

/-- Two morphisms `q`, `q'` from a reduced scheme to a separated scheme over `T` which agree over `T`
are equal if `π : Z ⟶ T` becomes an isomorphism over a dense open subset of the source. -/
private theorem eq_of_isIso_pullback_fst {P Z T : Scheme.{0}} [IsReduced P] (π : Z ⟶ T)
    [IsSeparated π] {q q' : P ⟶ Z} {a : P ⟶ T} (h : q ≫ π = a) (h' : q' ≫ π = a) (O : P.Opens)
    (hO : Dense (O : Set P)) (hiso : IsIso (pullback.fst (O.ι ≫ a) π)) : q = q' := by
  have key (k : P ⟶ Z) (hk : k ≫ π = a) :
      O.ι ≫ k = inv (pullback.fst (O.ι ≫ a) π) ≫ pullback.snd (O.ι ≫ a) π := by
    have h1 : 𝟙 _ ≫ O.ι ≫ a = (O.ι ≫ k) ≫ π := by
      rw [Category.id_comp, Category.assoc, hk]
    have h2 : pullback.lift (𝟙 _) (O.ι ≫ k) h1 = inv (pullback.fst (O.ι ≫ a) π) := by
      rw [← cancel_mono (pullback.fst (O.ι ≫ a) π), pullback.lift_fst, IsIso.inv_hom_id]
    rw [← h2, pullback.lift_snd]
  have hdom : IsDominant O.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact hO⟩
  exact ext_of_isDominant_of_isSeparated π (h.trans h'.symm) O.ι ((key q h).trans (key q' h').symm)

/-- Two morphisms from a reduced scheme to the toric scheme of a subdivision at a cell are equal if
their composites to the affine space are equal and no coordinate vanishes on a dense open set. -/
theorem eq_of_comp_toricMap {K : ConeComplex.{0}} (Δ : K.Subdivision) (c : K.Cell)
    [Fintype (K.rays c)] {P : Scheme.{0}} [IsReduced P]
    {q q' : P ⟶ (Δ.fan c).algebraicRealization} {a : P ⟶ 𝔸(K.rays c; 𝐒)}
    (h : q ≫ (Δ.toricMap c).left = a) (h' : q' ≫ (Δ.toricMap c).left = a) (O : P.Opens)
    (hO : Dense (O : Set P))
    (hu : ∀ x ∈ O, ∀ r, a x ∉ (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) :
    q = q' := by
  have h1 : IsSeparated ((Δ.fan c).algebraicRealization.asOver 𝐒).hom :=
    isSeparated_algebraicRealizationStructureMap (Δ.fan c)
  have hp : IsSeparated (Δ.toricMap c).left := isSeparated_left_of_hom (Δ.toricMap c)
  refine eq_of_isIso_pullback_fst (Δ.toricMap c).left h h' O hO ?_
  exact isIso_of_coord_ne_zero Δ c (fun r x => by
    rw [Scheme.Hom.comp_apply]
    exact hu _ x.2 r) (IsPullback.of_hasPullback (O.ι ≫ a) (Δ.toricMap c).left)

/-- Let `f : W' ⟶ W` be the pullback of the toric morphisms of `Δ` at `c₁` and `c₂` along coordinate
maps on `V₁` and `V₂`, and let `x` be a point of `W'` over a cell `d` which is a face of `c₁` and
`c₂`. The first projection of `x` lies in the chart of a cone `ρ` of the fan at `d`, extended to `c₁`,
exactly when the second lies in the chart of `ρ`, extended to `c₂`. -/
theorem mem_chart_iff_of_coordinate_maps {W W' : Over 𝐒} [IsIntegral W.left] [IsReduced W'.left]
    {U : W.left.Opens} {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    (Δ : (ConeComplex.mk _ hK).Subdivision) [∀ c, Fintype ((ConeComplex.mk _ hK).rays c)]
    {c₁ c₂ d : (ConeComplex.mk _ hK).Cell}
    (hd₁ : (ConeComplex.mk _ hK).faceLE d c₁) (hd₂ : (ConeComplex.mk _ hK).faceLE d c₂)
    (hr₁ : (ConeComplex.mk _ hK).rays d ⊆ (ConeComplex.mk _ hK).rays c₁)
    (hr₂ : (ConeComplex.mk _ hK).rays d ⊆ (ConeComplex.mk _ hK).rays c₂)
    {V₁ V₂ : W.left.Opens}
    (b₁ : V₁.toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays c₁; 𝐒)) [Smooth b₁]
    (b₂ : V₂.toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays c₂; 𝐒)) [Smooth b₂]
    (hb₁ : b₁ ≫ (𝔸((ConeComplex.mk _ hK).rays c₁; 𝐒) ↘ 𝐒) = V₁.ι ≫ W.hom)
    (hb₂ : b₂ ≫ (𝔸((ConeComplex.mk _ hK).rays c₂; 𝐒) ↘ 𝐒) = V₂.ι ≫ W.hom)
    (hcoord₁ : ∀ (r : (ConeComplex.mk _ hK).rays c₁) (x : V₁.toScheme),
      b₁ x ∈ (𝔸((ConeComplex.mk _ hK).rays c₁; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
        V₁.ι x ∈ toroidalBoundaryComplex.component r.1)
    (hcoord₂ : ∀ (r : (ConeComplex.mk _ hK).rays c₂) (x : V₂.toScheme),
      b₂ x ∈ (𝔸((ConeComplex.mk _ hK).rays c₂; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
        V₂.ι x ∈ toroidalBoundaryComplex.component r.1)
    {f : W' ⟶ W} (hdense : Dense ((f.left ⁻¹ᵁ U : W'.left.Opens) : Set W'.left))
    {q₁ : (f.left ⁻¹ᵁ V₁).toScheme ⟶ (Δ.fan c₁).algebraicRealization}
    {q₂ : (f.left ⁻¹ᵁ V₂).toScheme ⟶ (Δ.fan c₂).algebraicRealization}
    (h₁ : IsPullback (f.left ∣_ V₁) q₁ b₁ (Δ.toricMap c₁).left)
    (h₂ : IsPullback (f.left ∣_ V₂) q₂ b₂ (Δ.toricMap c₂).left)
    {ρ : (Δ.fan d).cones} {ρ₁ : (Δ.fan c₁).cones} {ρ₂ : (Δ.fan c₂).cones}
    (hρ₁ : ρ₁.1 = ρ.1.map (ConeComplex.faceExtend hr₁))
    (hρ₂ : ρ₂.1 = ρ.1.map (ConeComplex.faceExtend hr₂))
    (x₁ : (f.left ⁻¹ᵁ V₁).toScheme) (x₂ : (f.left ⁻¹ᵁ V₂).toScheme)
    (hx : (f.left ⁻¹ᵁ V₁).ι x₁ = (f.left ⁻¹ᵁ V₂).ι x₂)
    (hxd : f.left ((f.left ⁻¹ᵁ V₁).ι x₁) ∈ toroidalBoundaryComplex.carrier d) :
    q₁ x₁ ∈ Set.range ((Δ.fan c₁).affineToricChartι ρ₁) ↔
      q₂ x₂ ∈ Set.range ((Δ.fan c₂).affineToricChartι ρ₂) := by
  have : Finite (toroidalBoundaryComplex W.left (U : Set W.left)).Ray := hK.finite_ray
  let z : W.left := f.left ((f.left ⁻¹ᵁ V₁).ι x₁)
  have hz₁ : z ∈ V₁ := x₁.2
  have hz₂ : z ∈ V₂ := by
    show f.left ((f.left ⁻¹ᵁ V₁).ι x₁) ∈ V₂
    rw [hx]
    exact x₂.2
  let F : Set W.left := ⋃ r ∈ {r | r ∉ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d},
    (toroidalBoundaryComplex.component r : Set W.left)
  have hF : IsClosed F := Set.Finite.isClosed_biUnion (Set.toFinite _) fun r _ =>
    (toroidalBoundaryComplex.component r).isClosed
  have hzF : z ∈ (⟨Fᶜ, hF.isOpen_compl⟩ : W.left.Opens) := by
    intro hzF
    obtain ⟨r, hr, hzr⟩ := Set.mem_iUnion₂.1 hzF
    exact hr ((toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier d hxd r).2 hzr)
  obtain ⟨O, hOaff, hzO, hO⟩ := exists_isAffineOpen_mem_and_subset
    (U := (V₁ ⊓ V₂) ⊓ ⟨Fᶜ, hF.isOpen_compl⟩) ⟨⟨hz₁, hz₂⟩, hzF⟩
  have hO₁ : O ≤ V₁ := fun x hx => (hO hx).1.1
  have hO₂ : O ≤ V₂ := fun x hx => (hO hx).1.2
  have hOF {x : W.left} (hx : x ∈ O) {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray}
      (hr : r ∉ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d) :
      x ∉ (toroidalBoundaryComplex.component r : Set W.left) :=
    fun hxr => (hO hx).2 (Set.mem_iUnion₂.2 ⟨r, hr, hxr⟩)
  have : IsAffine O.toScheme := hOaff
  have : Nonempty O.toScheme := ⟨⟨z, hzO⟩⟩
  have : IsIntegral O.toScheme := isIntegral_of_isOpenImmersion O.ι
  have hval₁ (x : O.toScheme) : V₁.ι (W.left.homOfLE hO₁ x) = O.ι x := by
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
  have hval₂ (x : O.toScheme) : V₂.ι (W.left.homOfLE hO₂ x) = O.ι x := by
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
  obtain ⟨q₁', h₁', hq₁'⟩ := exists_isPullback_toricMap_face Δ hr₁ hd₁
    (b' := AffineSpace.homOfVector
      (W.left.homOfLE hO₁ ≫ b₁ ≫ (𝔸((ConeComplex.mk _ hK).rays c₁; 𝐒) ↘ 𝐒))
      fun r : (ConeComplex.mk _ hK).rays d =>
        (W.left.homOfLE hO₁ ≫ b₁).appTop (AffineSpace.coord 𝐒 ⟨r.1, hr₁ r.2⟩))
    (by rw [AffineSpace.homOfVector_over, Category.assoc])
    (fun r => AffineSpace.homOfVector_appTop_coord _ _ _)
    (fun r hr => isUnit_appTop_coord _ r fun x => by
      rw [Scheme.Hom.comp_apply, hcoord₁, hval₁]
      exact hOF x.2 hr)
    (isPullback_morphismRestrict_homOfLE hO₁ h₁)
  obtain ⟨q₂', h₂', hq₂'⟩ := exists_isPullback_toricMap_face Δ hr₂ hd₂
    (b' := AffineSpace.homOfVector
      (W.left.homOfLE hO₂ ≫ b₂ ≫ (𝔸((ConeComplex.mk _ hK).rays c₂; 𝐒) ↘ 𝐒))
      fun r : (ConeComplex.mk _ hK).rays d =>
        (W.left.homOfLE hO₂ ≫ b₂).appTop (AffineSpace.coord 𝐒 ⟨r.1, hr₂ r.2⟩))
    (by rw [AffineSpace.homOfVector_over, Category.assoc])
    (fun r => AffineSpace.homOfVector_appTop_coord _ _ _)
    (fun r hr => isUnit_appTop_coord _ r fun x => by
      rw [Scheme.Hom.comp_apply, hcoord₂, hval₂]
      exact hOF x.2 hr)
    (isPullback_morphismRestrict_homOfLE hO₂ h₂)
  have hass (r : (ConeComplex.mk _ hK).rays d) :
      Associated ((W.left.homOfLE hO₁ ≫ b₁).appTop (AffineSpace.coord 𝐒 ⟨r.1, hr₁ r.2⟩))
        ((W.left.homOfLE hO₂ ≫ b₂).appTop (AffineSpace.coord 𝐒 ⟨r.1, hr₂ r.2⟩)) := by
    refine associated_coord_of_zeroLocus _ _ fun x => ?_
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hcoord₁, hcoord₂, hval₁, hval₂]
  choose u hu using hass
  obtain ⟨q₁'', h₁'', hq₁''⟩ := exists_isPullback_toricMap_of_units Δ d
    (a' := AffineSpace.homOfVector
      (W.left.homOfLE hO₂ ≫ b₂ ≫ (𝔸((ConeComplex.mk _ hK).rays c₂; 𝐒) ↘ 𝐒))
      fun r : (ConeComplex.mk _ hK).rays d =>
        (W.left.homOfLE hO₂ ≫ b₂).appTop (AffineSpace.coord 𝐒 ⟨r.1, hr₂ r.2⟩))
    (by rw [AffineSpace.homOfVector_over, AffineSpace.homOfVector_over, hb₁, hb₂,
      Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc]) u
    (fun r => by
      rw [AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord, ← hu r,
        mul_comm]) h₁'
  have hred : IsReduced (f.left ⁻¹ᵁ O).toScheme := isReduced_of_isOpenImmersion (f.left ⁻¹ᵁ O).ι
  have heq : q₁'' = q₂' := by
    refine eq_of_comp_toricMap Δ d h₁''.w.symm h₂'.w.symm ((f.left ⁻¹ᵁ O).ι ⁻¹ᵁ (f.left ⁻¹ᵁ U))
      (hdense.preimage (f.left ⁻¹ᵁ O).ι.isOpenEmbedding.isOpenMap) fun x hx r => ?_
    rw [mem_zeroLocus_coord_iff, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.homOfVector_appTop_coord, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← mem_zeroLocus_coord_iff, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hcoord₂, hval₂]
    have h3 : O.ι ((f.left ∣_ O) x) = f.left ((f.left ⁻¹ᵁ O).ι x) := by
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    rw [h3]
    exact fun h4 => toroidalBoundaryComplex.component_subset_compl _ h4 hx
  let x : (f.left ⁻¹ᵁ O).toScheme := ⟨(f.left ⁻¹ᵁ V₁).ι x₁, hzO⟩
  have hx₁ : W'.left.homOfLE (f.left.preimage_mono hO₁) x = x₁ := by
    apply (f.left ⁻¹ᵁ V₁).ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
    rfl
  have hx₂ : W'.left.homOfLE (f.left.preimage_mono hO₂) x = x₂ := by
    apply (f.left ⁻¹ᵁ V₂).ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι, ← hx]
    rfl
  have e₁ := hq₁' ρ ρ₁ hρ₁ x
  have e₂ := hq₂' ρ ρ₂ hρ₂ x
  rw [Scheme.Hom.comp_apply, hx₁] at e₁
  rw [Scheme.Hom.comp_apply, hx₂, ← heq] at e₂
  exact e₁.symm.trans ((hq₁'' ρ x).symm.trans e₂)

end HodgeAtoms
