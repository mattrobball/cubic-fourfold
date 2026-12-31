module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.face_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.local_comparison

/-!
# The toric morphism of a subdivision away from the coordinate hyperplanes

At a cell without rays the toric morphism of a subdivision is an isomorphism, and every cell has such
a face. So a pullback of the toric morphism is an isomorphism where no coordinate vanishes.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.Toric

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A subdivision of nonempty fans in the zero space induces an isomorphism of toric schemes. -/
private theorem isIso_toFanHom_of_subsingleton {N V : Type} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] [Subsingleton V] {i : N →+ V} {Φ Ψ : TauCeti.Toric.Fan i} (h : Φ.IsSubdivision Ψ)
    (hΨ : Ψ.cones.Nonempty) : IsIso h.toFanHom.algebraicMap := by
  have hc (σ τ : PointedCone ℝ V) : σ = τ := by
    ext v
    rw [Subsingleton.elim v 0]
    exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
  obtain ⟨τ, hτ⟩ := hΨ
  obtain ⟨σ, hσ, -⟩ := h.exists_mem_cone hτ (zero_mem τ)
  obtain rfl : Φ = Ψ := Fan.ext (Set.ext fun υ => ⟨fun _ => hc τ υ ▸ hτ, fun _ => hc σ υ ▸ hσ⟩)
  have h1 : h.toFanHom = FanHom.id Φ := Fan.IsSubdivision.toFanHom_refl Φ
  rw [h1, FanHom.algebraicMap_id]
  infer_instance

/-- The toric morphism of a subdivision at a cell without rays is an isomorphism. -/
private theorem isIso_toricMap_of_rays_eq_empty {K : ConeComplex.{0}} (Δ : K.Subdivision)
    (d : K.Cell) [Fintype (K.rays d)] (hd : K.rays d = ∅) : IsIso (Δ.toricMap d).left := by
  have : IsEmpty (K.rays d) := by rw [hd]; infer_instance
  have h1 := isIso_toFanHom_of_subsingleton (Δ.isSubdivision_affineSpace d)
    ⟨_, (Fan.mem_affineSpace_cones _ _).2 (.refl _)⟩
  rw [ConeComplex.Subdivision.toricMap_left]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (Iso.isIso_hom _)

/-- A pullback of the toric morphism of a subdivision along a coordinate map without zeros is an
isomorphism. -/
theorem isIso_of_coord_ne_zero {K : ConeComplex.{0}} (Δ : K.Subdivision) (c : K.Cell)
    [Fintype (K.rays c)] {V P : Scheme.{0}} {p : P ⟶ V} {q : P ⟶ (Δ.fan c).algebraicRealization}
    {b : V ⟶ 𝔸(K.rays c; 𝐒)}
    (hunit : ∀ (r : K.rays c) (x : V),
      b x ∉ (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r})
    (hq : IsPullback p q b (Δ.toricMap c).left) : IsIso p := by
  obtain ⟨-, -, -, -, -, -, hface, -⟩ := PreConeComplex.isRegular_iff.1 K.isRegular
  obtain ⟨d, ⟨hdc, hd⟩, -⟩ := hface c ∅ (Set.empty_subset _)
  have h : K.rays d ⊆ K.rays c := hd ▸ Set.empty_subset _
  have : Finite (K.rays d) := by rw [hd]; infer_instance
  let : Fintype (K.rays d) := Fintype.ofFinite _
  obtain ⟨q', hq', -⟩ := exists_isPullback_toricMap_face Δ h hdc
    (b' := AffineSpace.homOfVector (b ≫ (𝔸(K.rays c; 𝐒) ↘ 𝐒)) fun r : K.rays d =>
      b.appTop (AffineSpace.coord 𝐒 ⟨r.1, h r.2⟩))
    (AffineSpace.homOfVector_over _ _).symm (fun r => AffineSpace.homOfVector_appTop_coord _ _ _)
    (fun r _ => isUnit_appTop_coord b r (hunit r)) hq
  exact hq'.isIso_fst_of_isIso (isIso_toricMap_of_rays_eq_empty Δ d hd)

/-- Over an open subset on which no coordinate vanishes, a pullback of the toric morphism of a
subdivision along a coordinate map is an isomorphism. -/
theorem isIso_restrict_of_coord_ne_zero {K : ConeComplex.{0}} (Δ : K.Subdivision) (c : K.Cell)
    [Fintype (K.rays c)] {X P : Scheme.{0}} {V O : X.Opens} (hO : O ≤ V)
    {p : P ⟶ V.toScheme} {q : P ⟶ (Δ.fan c).algebraicRealization}
    {b : V.toScheme ⟶ 𝔸(K.rays c; 𝐒)}
    (hunit : ∀ (r : K.rays c) (x : V.toScheme), V.ι x ∈ O →
      b x ∉ (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r})
    (hq : IsPullback p q b (Δ.toricMap c).left) : IsIso ((p ≫ V.ι) ∣_ O) := by
  refine isIso_of_coord_ne_zero Δ c (fun r x => ?_) (isPullback_restrict_of_le hO hq)
  rw [Scheme.Hom.comp_apply]
  refine hunit r _ ?_
  rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
  exact x.2

end HodgeAtoms
