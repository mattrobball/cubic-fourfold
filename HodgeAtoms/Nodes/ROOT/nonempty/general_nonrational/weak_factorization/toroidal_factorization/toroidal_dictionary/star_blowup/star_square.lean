module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_stratum
public import Hironaka.Scheme.BlowUp.Glue.Global
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.center_pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at.exists_smooth_star
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.orthant_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_source_chart.fan_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.center_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.toric_blowup
import Hironaka.Resolution.Algebraic.Hir64.OpenPieceTransport
import Hironaka.Resolution.Algebraic.Smooth.GeometricallyReduced
import Hironaka.Scheme.BlowUp.InvertibleSheaf
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Composition

/-!
# The blow-up of a realization along the center of a star subdivision, in a coordinate chart
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

section Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The toric morphism from a fan to an equal fan is a blow-up of the unit ideal. -/
private theorem isBlowUp_top_of_eq {Φ Φ' : TauCeti.Toric.Fan i} (h : Φ' = Φ)
    (h' : Φ'.IsSubdivision Φ) : IsBlowUp ⊤ h'.toFanHom.algebraicMap := by
  subst h
  have h1 : h'.toFanHom.algebraicMap = 𝟙 _ :=
    (congrArg (fun k => k.algebraicMap) (TauCeti.Toric.Fan.IsSubdivision.toFanHom_refl Φ')).trans
      (TauCeti.Toric.FanHom.algebraicMap_id Φ')
  rw [h1]
  exact isBlowUp_id_of_isInvertible Scheme.IdealSheafData.isInvertible_top

/-- The toric morphism from a fan equal to the star subdivision along `σ` is the blow-up along the
closed set of `σ`. -/
private theorem isBlowUp_star_of_eq {Φ Φ' : TauCeti.Toric.Fan i} (hΦ : Φ.IsRegular) (σ : Φ.cones)
    (hσ : σ.1 ≠ ⊥) (h : Φ' = Φ.starSubdivisionAlong hΦ σ.2) (h' : Φ'.IsSubdivision Φ) :
    IsBlowUp (Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ σ)) h'.toFanHom.algebraicMap := by
  subst h
  exact isBlowUp_starSubdivisionAlong Φ hΦ σ hσ

end Fan

/-- Extending a cone from a face by zero and restricting it back changes nothing. -/
private theorem map_funLeft_map_faceExtend {K : ConeComplex.{0}} {d c : K.Cell}
    (h : K.rays d ⊆ K.rays c) (τ : PointedCone ℝ (K.rays d → ℝ)) :
    (τ.map (ConeComplex.faceExtend h)).map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ := by
  ext v
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact (ConeComplex.funLeft_faceExtend h w).symm ▸ hw
  · intro hv
    exact ⟨_, ⟨v, hv, rfl⟩, ConeComplex.funLeft_faceExtend h v⟩

/-- Two pullback squares, one on top of the other, with named composites. -/
private theorem isPullback_of_comp {C : Type*} [Category C] {P Q R T T' A : C} {p' : P ⟶ Q}
    {p : Q ⟶ R} {q' : P ⟶ T'} {q : Q ⟶ T} {t : T' ⟶ T} {b : R ⟶ A} {s : T ⟶ A} {u : T' ⟶ A}
    {r : P ⟶ R} (h' : IsPullback p' q' q t) (h : IsPullback p q b s) (hu : t ≫ s = u)
    (hr : r = p' ≫ p) : IsPullback r q' b u := by
  subst hu hr
  exact (h'.flip.paste_vert h.flip).flip

/-- The fans of a star subdivision subdivide the original fans. -/
theorem ConeComplex.Subdivision.IsSmoothStarSubdivisionAt.isSubdivision {K : ConeComplex.{0}}
    {Δ' Δ : K.Subdivision} {hΔ : ∀ c, (Δ.fan c).IsRegular} {c₀ : K.Cell}
    {τ : PointedCone ℝ (K.rays c₀ → ℝ)} {hτ : τ ∈ (Δ.fan c₀).cones} {hne : τ ≠ ⊥}
    {hpos : ∃ v ∈ τ, ∀ r, 0 < v r} (h : Δ'.IsSmoothStarSubdivisionAt Δ hΔ c₀ τ hτ hne hpos)
    (c : K.Cell) : (Δ'.fan c).IsSubdivision (Δ.fan c) := by
  by_cases hex : ∃ (h : K.rays c₀ ⊆ K.rays c), K.faceLE c₀ c ∧ ∃ σ ∈ (Δ.fan c).cones,
      (∀ v ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays c₀ → v r = 0) ∧
      σ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ
  · obtain ⟨hr, hle, σ, hσ, hsupp, hmap⟩ := hex
    rw [((ConeComplex.Subdivision.isSmoothStarSubdivisionAt_iff hΔ c₀ τ hτ hne hpos).1 h c).1
      hr hle σ hσ hsupp hmap]
    refine (Δ.fan c).starSubdivisionAlong_isSubdivision (hΔ c) hσ ?_
    rintro rfl
    exact hne (hmap.symm.trans (Submodule.map_bot _))
  · rw [((ConeComplex.Subdivision.isSmoothStarSubdivisionAt_iff hΔ c₀ τ hτ hne hpos).1 h c).2 hex]
    exact TauCeti.Toric.Fan.IsSubdivision.refl _

/-- The fans of a smooth star subdivision are regular. -/
theorem ConeComplex.Subdivision.IsSmoothStarSubdivisionAt.isRegular {K : ConeComplex.{0}}
    {Δ' Δ : K.Subdivision} {hΔ : ∀ c, (Δ.fan c).IsRegular} {c₀ : K.Cell}
    {τ : PointedCone ℝ (K.rays c₀ → ℝ)} {hτ : τ ∈ (Δ.fan c₀).cones} {hne : τ ≠ ⊥}
    {hpos : ∃ v ∈ τ, ∀ r, 0 < v r} (h : Δ'.IsSmoothStarSubdivisionAt Δ hΔ c₀ τ hτ hne hpos)
    (c : K.Cell) : (Δ'.fan c).IsRegular := by
  by_cases hex : ∃ (h : K.rays c₀ ⊆ K.rays c), K.faceLE c₀ c ∧ ∃ σ ∈ (Δ.fan c).cones,
      (∀ v ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays c₀ → v r = 0) ∧
      σ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ
  · obtain ⟨hr, hle, σ, hσ, hsupp, hmap⟩ := hex
    rw [((ConeComplex.Subdivision.isSmoothStarSubdivisionAt_iff hΔ c₀ τ hτ hne hpos).1 h c).1
      hr hle σ hσ hsupp hmap]
    exact (Δ.fan c).isRegular_starSubdivisionAlong (hΔ c) hσ
  · rw [((ConeComplex.Subdivision.isSmoothStarSubdivisionAt_iff hΔ c₀ τ hτ hne hpos).1 h c).2 hex]
    exact hΔ c

/-- Let `f` realize `Δ` and let `Δ'` be the smooth star subdivision of `Δ` at a cone `τ` over the cell
`c₀`. Over an open set with a smooth coordinate map for a cell `c`, meeting only faces of `c`, on
which `f` is the pullback of the toric morphism of `Δ` at `c`, the composite of `f` with the blow-up
along the closure of the stratum of `τ` is the pullback of the toric morphism of `Δ'` at `c`. -/
theorem RealizesSubdivision.exists_isPullback_blowUp_star {W V : Over 𝐒}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral V.left] [IsSeparated V.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    {U : W.left.Opens} {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ Δ' : (ConeComplex.mk _ hK).Subdivision} {f : V ⟶ W} (hf : RealizesSubdivision W V U hK Δ f)
    [∀ c, Fintype ((ConeComplex.mk _ hK).rays c)] (hΔ : ∀ c, (Δ.fan c).IsRegular)
    (c₀ : (ConeComplex.mk _ hK).Cell) (τ : (Δ.fan c₀).cones)
    (hne : τ.1 ≠ ⊥) (hpos : ∃ v ∈ τ.1, ∀ r, 0 < v r)
    (hstar : Δ'.IsSmoothStarSubdivisionAt Δ hΔ c₀ τ.1 τ.2 hne hpos)
    {c : (ConeComplex.mk _ hK).Cell} {O : W.left.Opens}
    (hO : ∀ z ∈ O, ∀ d : (ConeComplex.mk _ hK).Cell, z ∈ toroidalBoundaryComplex.carrier d →
      (ConeComplex.mk _ hK).faceLE d c)
    (b : O.toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays c; 𝐒)) [Smooth b]
    (hb : b ≫ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒) ↘ 𝐒) = O.ι ≫ W.hom)
    (hcoord : ∀ (r : (ConeComplex.mk _ hK).rays c) (x : O.toScheme),
      b x ∈ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
        O.ι x ∈ toroidalBoundaryComplex.component r.1)
    {q : (f.left ⁻¹ᵁ O).toScheme ⟶ (Δ.fan c).algebraicRealization}
    (hq : IsPullback (f.left ∣_ O) q b (Δ.toricMap c).left) :
    let I := Scheme.IdealSheafData.vanishingIdeal
      (⟨closure (hf.stratum c₀ τ hpos), isClosed_closure⟩ : Closeds V.left)
    ∃ q', IsPullback ((I.blowUpπ ≫ f.left) ∣_ O) q' b (Δ'.toricMap c).left := by
  intro I
  have hqs : Smooth q := MorphismProperty.of_isPullback (P := @Smooth) hq inferInstance
  have hsub := hstar.isSubdivision c
  have hst := (ConeComplex.Subdivision.isSmoothStarSubdivisionAt_iff hΔ c₀ τ.1 τ.2 hne hpos).1 hstar
  obtain ⟨-, -, -, -, -, hmono, -, -⟩ := PreConeComplex.isRegular_iff.1 hK
  have hI := Hironaka.Sequence.vanishingIdeal_comap_of_isOpenImmersion (f.left ⁻¹ᵁ O).ι
    (⟨closure (hf.stratum c₀ τ hpos), isClosed_closure⟩ : Closeds V.left)
  -- The center is the pullback of a center on the toric scheme whose blow-up is the star morphism.
  obtain ⟨J, hJ, hπ⟩ : ∃ J : (Δ.fan c).algebraicRealization.IdealSheafData,
      J.comap q = I.comap (f.left ⁻¹ᵁ O).ι ∧ IsBlowUp J hsub.toFanHom.algebraicMap := by
    by_cases hle : (ConeComplex.mk _ hK).faceLE c₀ c
    · have hr := hmono c c₀ hle
      let σ : (Δ.fan c).cones := ⟨_, Δ.map_faceExtend_mem_fan hr hle τ.2⟩
      have hmap : σ.1.map (LinearMap.funLeft ℝ ℝ (Set.inclusion hr)) = τ.1 :=
        map_funLeft_map_faceExtend hr τ.1
      have hσ : σ.1 ≠ ⊥ := fun h => hne (by rw [← hmap, h]; exact Submodule.map_bot _)
      have hfan := (hst c).1 hr hle σ.1 σ.2 (by
        rintro _ ⟨w, -, rfl⟩ r hrc
        exact ConeComplex.faceExtend_apply_eq_zero hr w hrc) hmap
      have := quasiCompact_algebraicRealizationStructureMap (Δ.fan c)
      have := locallyOfFiniteType_algebraicRealizationStructureMap (Δ.fan c)
      have : NoetherianSpace (Δ.fan c).algebraicRealization :=
        Stacks.AlgebraicGeometry.noetherianSpace_of_locallyOfFiniteType
          (Δ.fan c).algebraicRealizationStructureMap
      refine ⟨_, ?_, isBlowUp_star_of_eq (hΔ c) σ hσ hfan hsub⟩
      refine (Hironaka.Smooth.comap_vanishingIdeal_of_smooth q _).trans (Eq.trans ?_ hI.symm)
      exact congrArg Scheme.IdealSheafData.vanishingIdeal (SetLike.ext fun x =>
        (hf.mem_closure_stratum_iff hΔ hpos hle hr hO b hb hcoord hq rfl x).symm)
    · have hfan := (hst c).2 (by
        rintro ⟨-, h, -⟩
        exact hle h)
      refine ⟨⊤, ?_, isBlowUp_top_of_eq hfan hsub⟩
      have h1 : (⟨closure (hf.stratum c₀ τ hpos), isClosed_closure⟩ : Closeds V.left).preimage
          (f.left ⁻¹ᵁ O).ι.continuous = ⊥ :=
        SetLike.ext fun x => ⟨fun h => (hf.notMem_closure_stratum hpos hle hO x h).elim, fun h =>
          h.elim⟩
      rw [Scheme.IdealSheafData.comap_top]
      refine Eq.trans ?_ hI.symm
      rw [h1]
      exact Scheme.IdealSheafData.vanishingIdeal_bot.symm
  obtain ⟨q', hq'⟩ := exists_isPullback_blowUp_restrict I (f.left ⁻¹ᵁ O) q hJ hπ
  have h1 : hsub.toFanHom.algebraicMap ≫ (Δ.toricMap c).left = (Δ'.toricMap c).left :=
    congrArg (fun k => k.left) (toFanHom_comp_toricMap Δ' Δ c hsub)
  exact ⟨q', isPullback_of_comp hq' hq h1 (morphismRestrict_comp _ _ _)⟩

end HodgeAtoms
