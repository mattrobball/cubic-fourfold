module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.face_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.coordinate_units
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.toric_unit_twist
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.RecoveringMorphisms.Existence.PreimageOpen

/-!
# Local pieces over two charts agree

Let `Δ` be a subdivision of the boundary complex of an open subset `U` of `W`. A coordinate map on
an open set `V` for a cell `c` gives the piece over `V`: the pullback of the toric morphism of `Δ`
at `c`. Near a point of a cell which is a face of `c₁` and `c₂`, the pieces of two coordinate maps
for `c₁` and `c₂` are isomorphic.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A pullback square over an open `V` of `X` restricts to a pullback square over a smaller open. -/
theorem isPullback_restrict_of_le {X P Z T : Scheme.{0}} {V O : X.Opens} (h : O ≤ V)
    {p : P ⟶ V.toScheme} {q : P ⟶ Z} {b : V.toScheme ⟶ T} {π : Z ⟶ T} (hp : IsPullback p q b π) :
    IsPullback ((p ≫ V.ι) ∣_ O) (((p ≫ V.ι) ⁻¹ᵁ O).ι ≫ q) (X.homOfLE h ≫ b) π := by
  have h1 := isPullback_morphismRestrict (p ≫ V.ι) O
  have hw : ((p ≫ V.ι) ∣_ O) ≫ X.homOfLE h = ((p ≫ V.ι) ⁻¹ᵁ O).ι ≫ p := by
    rw [← cancel_mono V.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι]
    exact h1.w
  have h2 : IsPullback ((p ≫ V.ι) ∣_ O) ((p ≫ V.ι) ⁻¹ᵁ O).ι (X.homOfLE h) p := by
    refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
      (fun s => h1.lift s.fst s.snd (by
        rw [← Scheme.homOfLE_ι X h, ← Category.assoc, s.condition, Category.assoc]))
      (fun s => h1.lift_fst _ _ _) (fun s => h1.lift_snd _ _ _)
      (fun s m h₁ h₂ => h1.hom_ext ?_ ?_)⟩⟩
    · rw [h1.lift_fst, h₁]
    · rw [h1.lift_snd, h₂]
  exact h2.paste_vert hp

/-- A coordinate which does not vanish at any point of the source is a unit there. -/
theorem isUnit_appTop_coord {n : Type} {V : Scheme.{0}} (b : V ⟶ 𝔸(n; 𝐒)) (r : n)
    (h : ∀ x : V, b x ∉ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) :
    IsUnit (b.appTop (AffineSpace.coord 𝐒 r)) := by
  rw [Stacks.AlgebraicGeometry.Scheme.isUnit_iff_basicOpen_eq_top, eq_top_iff]
  intro x _
  have h1 := Scheme.preimage_basicOpen b (AffineSpace.coord 𝐒 r)
  refine (congrArg (x ∈ ·) h1).mp ?_
  have h2 := h x
  rw [Scheme.zeroLocus_singleton] at h2
  exact not_not.1 h2

/-- Let `p` be the pullback over the open `V` of the toric morphism of `Δ` at `c` along a coordinate
map `b`, and let `d` be a face of `c`. Over an open subset of `V` where the coordinates of the rays
outside `d` have no zeros, `p` is the pullback of the toric morphism at `d` along the coordinates of
the rays of `d`. -/
theorem exists_isPullback_toricMap_face_restrict {K : ConeComplex.{0}} (Δ : K.Subdivision)
    {c d : K.Cell} (h : K.rays d ⊆ K.rays c) (hface : K.faceLE d c)
    [Fintype (K.rays c)] [Fintype (K.rays d)] {X P : Scheme.{0}} {V O : X.Opens} (hO : O ≤ V)
    {p : P ⟶ V.toScheme} {q : P ⟶ (Δ.fan c).algebraicRealization}
    {b : V.toScheme ⟶ 𝔸(K.rays c; 𝐒)}
    (hunit : ∀ r : K.rays c, r.1 ∉ K.rays d → ∀ x : V.toScheme, V.ι x ∈ O →
      b x ∉ (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r})
    (hq : IsPullback p q b (Δ.toricMap c).left) :
    ∃ q', IsPullback ((p ≫ V.ι) ∣_ O) q'
      (AffineSpace.homOfVector (X.homOfLE hO ≫ b ≫ (𝔸(K.rays c; 𝐒) ↘ 𝐒)) fun r : K.rays d =>
        (X.homOfLE hO ≫ b).appTop (AffineSpace.coord 𝐒 ⟨r.1, h r.2⟩)) (Δ.toricMap d).left ∧
      ∀ (σ : (Δ.fan d).cones) (σ' : (Δ.fan c).cones), σ'.1 = σ.1.map (ConeComplex.faceExtend h) →
        ∀ x, q' x ∈ Set.range ((Δ.fan d).affineToricChartι σ) ↔
          q (((p ≫ V.ι) ⁻¹ᵁ O).ι x) ∈ Set.range ((Δ.fan c).affineToricChartι σ') := by
  refine exists_isPullback_toricMap_face Δ h hface ?_ (fun r => ?_) (fun r hr => ?_)
    (isPullback_restrict_of_le hO hq)
  · rw [AffineSpace.homOfVector_over, Category.assoc]
  · rw [AffineSpace.homOfVector_appTop_coord]
  · refine isUnit_appTop_coord _ r fun x => ?_
    rw [Scheme.Hom.comp_apply]
    refine hunit r hr (X.homOfLE hO x) ?_
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
    exact x.2

/-- Let `z` be a point of a cell `d` which is a face of the cells `c₁` and `c₂`. Two pieces
over neighbourhoods of `z`, given by coordinate maps for `c₁` and `c₂` whose coordinate hyperplanes
pull back to the boundary components, are isomorphic over a neighbourhood of `z`. -/
theorem exists_iso_of_coordinate_maps {W : Over 𝐒} [IsIntegral W.left] {U : W.left.Opens}
    {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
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
    {P₁ P₂ : Scheme.{0}} {p₁ : P₁ ⟶ V₁.toScheme} {q₁ : P₁ ⟶ (Δ.fan c₁).algebraicRealization}
    {p₂ : P₂ ⟶ V₂.toScheme} {q₂ : P₂ ⟶ (Δ.fan c₂).algebraicRealization}
    (h₁ : IsPullback p₁ q₁ b₁ (Δ.toricMap c₁).left)
    (h₂ : IsPullback p₂ q₂ b₂ (Δ.toricMap c₂).left)
    {z : W.left} (hz₁ : z ∈ V₁) (hz₂ : z ∈ V₂) (hz : z ∈ toroidalBoundaryComplex.carrier d) :
    ∃ O : W.left.Opens, z ∈ O ∧
      ∃ e : ((p₁ ≫ V₁.ι) ⁻¹ᵁ O).toScheme ≅ ((p₂ ≫ V₂.ι) ⁻¹ᵁ O).toScheme,
        e.hom ≫ ((p₂ ≫ V₂.ι) ∣_ O) = (p₁ ≫ V₁.ι) ∣_ O := by
  have : Finite (toroidalBoundaryComplex W.left (U : Set W.left)).Ray := hK.finite_ray
  let F : Set W.left := ⋃ r ∈ {r | r ∉ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d},
    (toroidalBoundaryComplex.component r : Set W.left)
  have hF : IsClosed F := Set.Finite.isClosed_biUnion (Set.toFinite _) fun r _ =>
    (toroidalBoundaryComplex.component r).isClosed
  have hzF : z ∈ (⟨Fᶜ, hF.isOpen_compl⟩ : W.left.Opens) := by
    intro hzF
    obtain ⟨r, hr, hzr⟩ := Set.mem_iUnion₂.1 hzF
    exact hr ((toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier d hz r).2 hzr)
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
  obtain ⟨q₁', h₁', -⟩ := exists_isPullback_toricMap_face_restrict Δ hr₁ hd₁ hO₁
    (fun r hr x hx hbx => hOF hx hr ((hcoord₁ r x).1 hbx)) h₁
  obtain ⟨q₂', h₂', -⟩ := exists_isPullback_toricMap_face_restrict Δ hr₂ hd₂ hO₂
    (fun r hr x hx hbx => hOF hx hr ((hcoord₂ r x).1 hbx)) h₂
  have hass (r : (ConeComplex.mk _ hK).rays d) :
      Associated ((W.left.homOfLE hO₁ ≫ b₁).appTop (AffineSpace.coord 𝐒 ⟨r.1, hr₁ r.2⟩))
        ((W.left.homOfLE hO₂ ≫ b₂).appTop (AffineSpace.coord 𝐒 ⟨r.1, hr₂ r.2⟩)) := by
    refine associated_coord_of_zeroLocus _ _ fun x => ?_
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hcoord₁, hcoord₂, ← Scheme.Hom.comp_apply,
      ← Scheme.Hom.comp_apply, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  choose u hu using hass
  obtain ⟨q₁'', h₁'', -⟩ := exists_isPullback_toricMap_of_units Δ d
    (a' := AffineSpace.homOfVector (W.left.homOfLE hO₂ ≫ b₂ ≫ (𝔸((ConeComplex.mk _ hK).rays c₂; 𝐒) ↘ 𝐒))
      fun r : (ConeComplex.mk _ hK).rays d =>
        (W.left.homOfLE hO₂ ≫ b₂).appTop (AffineSpace.coord 𝐒 ⟨r.1, hr₂ r.2⟩))
    (by rw [AffineSpace.homOfVector_over, AffineSpace.homOfVector_over, hb₁, hb₂,
      Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc]) u
    (fun r => by
      rw [AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord, ← hu r,
        mul_comm]) h₁'
  exact ⟨O, hzO, h₁''.isoIsPullback _ _ h₂', h₁''.isoIsPullback_hom_fst _ _ h₂'⟩

end HodgeAtoms
