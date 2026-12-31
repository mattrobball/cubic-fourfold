module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_stratum.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_stratum
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.center_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.center_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.center_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.connected_of_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.good_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.stratum_chart
import Hironaka.Resolution.Algebraic.Kol07.ComponentwiseTransforms

/-!
# The center of a star blow-up is irreducible

Over the cell `c₀` of the cone, the center has irreducible fibres and is open over `c₀`. As `c₀` is
connected, so is the center, and a connected smooth scheme is irreducible.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

private theorem ι_morphismRestrict {X Y : Scheme.{0}} (f : X ⟶ Y) (O : Y.Opens)
    (x : (f ⁻¹ᵁ O).toScheme) : O.ι ((f ∣_ O) x) = f ((f ⁻¹ᵁ O).ι x) := by
  rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]

/-- Let `f : V ⟶ W` realize a subdivision with regular fans. The closure of the stratum of a cone is
connected. -/
theorem RealizesSubdivision.isConnected_closure_stratum {W V : Over 𝐒}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral V.left] [IsSeparated V.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    {U : W.left.Opens} {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {f : V ⟶ W} (hf : RealizesSubdivision W V U hK Δ f)
    (hΔ : ∀ c, (Δ.fan c).IsRegular) (c₀ : (ConeComplex.mk _ hK).Cell) (τ : (Δ.fan c₀).cones)
    (hpos : ∃ v ∈ τ.1, ∀ r, 0 < v r) : _root_.IsConnected (closure (hf.stratum c₀ τ hpos)) := by
  have := hK.finite_ray
  let _ : ∀ c : (ConeComplex.mk _ hK).Cell, Fintype ((ConeComplex.mk _ hK).rays c) :=
    fun c => Fintype.ofFinite _
  obtain ⟨-, -, hrefl, -, -, hmono, hface, -⟩ := PreConeComplex.isRegular_iff.1 hK
  let c₁ : Set W.left := toroidalBoundaryComplex.carrier (U := (U : Set W.left)) c₀
  let A : Set V.left := closure (hf.stratum c₀ τ hpos) ∩ f.left ⁻¹' c₁
  have hc₁ : _root_.IsPreconnected c₁ := by
    obtain ⟨x, hx⟩ := toroidalBoundaryComplex.carrier_nonempty (U := (U : Set W.left)) c₀
    show _root_.IsPreconnected (toroidalBoundaryComplex.carrier (U := (U : Set W.left)) c₀)
    rw [toroidalBoundaryComplex.carrier_eq_connectedComponentIn c₀ hx]
    exact isPreconnected_connectedComponentIn
  -- The local structure of the center over a neighbourhood of a point of `c₀`.
  have key (y : W.left) (hy : y ∈ c₁) : ∃ (O : W.left.Opens) (_ : y ∈ O) (A' : Set (f.left ⁻¹ᵁ O)),
      (∀ x : (f.left ⁻¹ᵁ O).toScheme, x ∈ A' ↔ (f.left ⁻¹ᵁ O).ι x ∈ A) ∧
      (∀ v : O.toScheme, O.ι v ∈ c₁ → IsIrreducible (A' ∩ (f.left ∣_ O) ⁻¹' {v})) ∧
      ∀ O' : Set (f.left ⁻¹ᵁ O).toScheme, IsOpen O' → ∃ N : Set O.toScheme, IsOpen N ∧
        ∀ v : O.toScheme, v ∈ (f.left ∣_ O) '' (A' ∩ O') ↔ O.ι v ∈ c₁ ∧ v ∈ N := by
    obtain ⟨O, hyO, b, hbs, hO, hb, hcoord, q, hq⟩ := hf.exists_coordinates hy
    obtain ⟨h1, h2, h3⟩ := fibres_preimage_coneClosedSet Δ c₀ (hΔ c₀) hpos hq
    have hcl (x : (f.left ⁻¹ᵁ O).toScheme) :=
      hf.mem_closure_stratum_iff hΔ hpos (hrefl c₀) subset_rfl hO b hb hcoord hq
        (ConeComplex.map_faceExtend_self subset_rfl τ.1).symm x
    have hD (v : O.toScheme) : (∀ r, b v ∈ (𝔸((ConeComplex.mk _ hK).rays c₀; 𝐒)).zeroLocus
        (U := ⊤) {AffineSpace.coord 𝐒 r}) ↔ O.ι v ∈ c₁ := by
      constructor
      · intro hv
        obtain ⟨d, hd⟩ := toroidalBoundaryComplex.exists_mem_carrier (U := (U : Set W.left)) (O.ι v)
        have hdc := hO _ v.2 d hd
        have hrd : (toroidalBoundaryComplex W.left (U : Set W.left)).rays d =
            (toroidalBoundaryComplex W.left (U : Set W.left)).rays c₀ :=
          (hmono _ _ hdc).antisymm fun r hr =>
            (toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier d hd r).2
              ((hcoord ⟨r, hr⟩ v).1 (hv ⟨r, hr⟩))
        obtain rfl : d = c₀ := (hface c₀ _ subset_rfl).unique ⟨hdc, hrd⟩ ⟨hrefl c₀, rfl⟩
        exact hd
      · intro hv r
        exact (hcoord r v).2 ((toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier c₀ hv r.1).1 r.2)
    have hfO (x : (f.left ⁻¹ᵁ O).toScheme) :
        O.ι ((f.left ∣_ O) x) = f.left ((f.left ⁻¹ᵁ O).ι x) :=
      ι_morphismRestrict f.left O _
    refine ⟨O, hyO, {x | q x ∈ coneClosedSet (Δ.fan c₀) τ}, fun x => ?_, fun v hv => h2 v ((hD v).2 hv),
      fun O' hO' => ?_⟩
    · refine ⟨fun hx => ⟨(hcl x).2 hx, ?_⟩, fun hx => (hcl x).1 hx.1⟩
      show f.left ((f.left ⁻¹ᵁ O).ι x) ∈ c₁
      rw [← hfO x]
      exact (hD _).1 (h1 x hx)
    · obtain ⟨N, hN, hNe⟩ := h3 O' hO'
      refine ⟨N, hN, fun v => (iff_of_eq (congrArg (v ∈ ·) hNe)).trans ?_⟩
      exact and_congr (hD v) Iff.rfl
  have hfib (y : W.left) (hy : y ∈ c₁) : _root_.IsConnected (A ∩ f.left ⁻¹' {y}) := by
    obtain ⟨O, hyO, A', hA', hirr, -⟩ := key y hy
    have h1 : A ∩ f.left ⁻¹' {y} =
        (f.left ⁻¹ᵁ O).ι '' (A' ∩ (f.left ∣_ O) ⁻¹' {(⟨y, hyO⟩ : O.toScheme)}) := by
      ext x
      constructor
      · rintro ⟨hx, rfl⟩
        exact ⟨⟨x, hyO⟩, ⟨(hA' _).2 hx, O.ι.isOpenEmbedding.injective
          (ι_morphismRestrict f.left O ⟨x, hyO⟩)⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hwy⟩, rfl⟩
        refine ⟨(hA' w).1 hw, ?_⟩
        have h2 : O.ι ((f.left ∣_ O) w) = y := congrArg O.ι hwy
        rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply] at h2
        exact h2
    rw [h1]
    exact ((hirr ⟨y, hyO⟩ hy).image _ (f.left ⁻¹ᵁ O).ι.continuous.continuousOn).isConnected
  have hA : _root_.IsPreconnected A := by
    refine isPreconnected_of_isConnected_fibres (f := f.left) hc₁ (fun x (hx : x ∈ A) => hx.2) hfib
      fun O' hO' x hx => ?_
    obtain ⟨O, hyO, A', hA', -, hopen⟩ := key (f.left x) hx.1.2
    obtain ⟨N, hN, hNe⟩ := hopen _ (hO'.preimage (f.left ⁻¹ᵁ O).ι.continuous)
    have hfO (w : (f.left ⁻¹ᵁ O).toScheme) :
        O.ι ((f.left ∣_ O) w) = f.left ((f.left ⁻¹ᵁ O).ι w) :=
      ι_morphismRestrict f.left O _
    refine ⟨O.ι '' N, O.ι.isOpenEmbedding.isOpenMap _ hN, ?_, ?_⟩
    · let w : (f.left ⁻¹ᵁ O).toScheme := ⟨x, hyO⟩
      exact ⟨(f.left ∣_ O) w, ((hNe _).1 ⟨w, ⟨(hA' w).2 hx.1, hx.2⟩, rfl⟩).2, hfO w⟩
    · rintro _ ⟨hv, v, hvN, rfl⟩
      obtain ⟨w, ⟨hw, hwO⟩, rfl⟩ := (hNe v).2 ⟨hv, hvN⟩
      exact ⟨(f.left ⁻¹ᵁ O).ι w, ⟨(hA' w).1 hw, hwO⟩, (hfO w).symm⟩
  have hcl : closure A = closure (hf.stratum c₀ τ hpos) :=
    (closure_minimal Set.inter_subset_left isClosed_closure).antisymm
      (closure_mono fun x hx => ⟨subset_closure hx,
        hf.apply_mem_carrier_of_mem_stratum c₀ τ hpos hx⟩)
  obtain ⟨y, hy⟩ := toroidalBoundaryComplex.carrier_nonempty (U := (U : Set W.left)) c₀
  obtain ⟨x, hx, -⟩ := (hfib y hy).nonempty
  exact ⟨⟨x, hx.1⟩, hcl ▸ hA.closure⟩

/-- Let `f : V ⟶ W` realize a subdivision with regular fans. The closure of the stratum of a cone,
with its reduced structure, is irreducible. -/
theorem RealizesSubdivision.irreducibleSpace_closure_stratum {W V : Over 𝐒}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral V.left] [IsSeparated V.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    {U : W.left.Opens} {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {f : V ⟶ W} (hf : RealizesSubdivision W V U hK Δ f)
    (hΔ : ∀ c, (Δ.fan c).IsRegular) (c₀ : (ConeComplex.mk _ hK).Cell) (τ : (Δ.fan c₀).cones)
    (hpos : ∃ v ∈ τ.1, ∀ r, 0 < v r) :
    IrreducibleSpace (Scheme.IdealSheafData.vanishingIdeal
      (⟨closure (hf.stratum c₀ τ hpos), isClosed_closure⟩ : Closeds V.left)).subscheme := by
  let Z : Closeds V.left := ⟨closure (hf.stratum c₀ τ hpos), isClosed_closure⟩
  let i := (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι
  have hi : Set.range i = closure (hf.stratum c₀ τ hpos) := by
    refine (Scheme.IdealSheafData.range_subschemeι _).trans ?_
    rw [Hironaka.Sequence.support_vanishingIdeal_eq]
    rfl
  have h1 : _root_.IsConnected (Set.range i) := hi ▸ hf.isConnected_closure_stratum hΔ c₀ τ hpos
  have h2 : ConnectedSpace (Set.range i) := Subtype.connectedSpace h1
  let e := i.isClosedEmbedding.isEmbedding.toHomeomorph
  have h3 : ConnectedSpace (Scheme.IdealSheafData.vanishingIdeal Z).subscheme :=
    e.symm.surjective.connectedSpace e.symm.continuous
  have h4 : Smooth (i ≫ V.hom) := hf.smooth_closure_stratum hΔ c₀ τ hpos
  exact irreducibleSpace_of_smooth_connectedSpace (i ≫ V.hom)

/-- The closure of the stratum of a nonzero cone does not meet the preimage of `U`. -/
theorem RealizesSubdivision.disjoint_closure_stratum {W V : Over 𝐒}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral V.left] [IsSeparated V.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    {U : W.left.Opens} {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {f : V ⟶ W} (hf : RealizesSubdivision W V U hK Δ f)
    (c₀ : (ConeComplex.mk _ hK).Cell) (τ : (Δ.fan c₀).cones) (hne : τ.1 ≠ ⊥)
    (hpos : ∃ v ∈ τ.1, ∀ r, 0 < v r) :
    Disjoint (closure (hf.stratum c₀ τ hpos)) (f.left ⁻¹ᵁ U : Set V.left) := by
  obtain ⟨v, -, hv⟩ := (Submodule.ne_bot_iff _).1 hne
  obtain ⟨r, -⟩ := Function.ne_iff.1 hv
  have h1 : closure (hf.stratum c₀ τ hpos) ⊆
      f.left ⁻¹' (toroidalBoundaryComplex.component r.1 : Set W.left) :=
    closure_minimal (fun x hx =>
      (toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier c₀
        (hf.apply_mem_carrier_of_mem_stratum c₀ τ hpos hx) r.1).1 r.2)
      ((toroidalBoundaryComplex.component r.1).isClosed.preimage f.left.continuous)
  exact Set.disjoint_left.2 fun x hx hxU =>
    toroidalBoundaryComplex.component_subset_compl r.1 (h1 hx) hxU

end HodgeAtoms
