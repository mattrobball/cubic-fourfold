module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_stratum
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.smooth_closed_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_source_chart.fan_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.center_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.good_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.orbit_closure
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Composition

/-!
# The center of a star blow-up is smooth
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

private theorem comp_eq_of_square {C : Type*} [Category C] {P O T A W V S : C} {p : P ⟶ O}
    {q : P ⟶ T} {b : O ⟶ A} {g : T ⟶ A} {a : A ⟶ S} {t : T ⟶ S} {j : O ⟶ W} {w : W ⟶ S}
    {j' : P ⟶ V} {f : V ⟶ W} {v : V ⟶ S} (h : p ≫ b = q ≫ g) (h1 : g ≫ a = t)
    (hb : b ≫ a = j ≫ w) (h3 : p ≫ j = j' ≫ f) (h2 : f ≫ w = v) : q ≫ t = j' ≫ v := by
  rw [← h1, ← Category.assoc, ← h, Category.assoc, hb, ← Category.assoc, h3, Category.assoc, h2]

/-- Let `f : V ⟶ W` realize a subdivision with regular fans. The closure of the stratum of a cone,
with its reduced structure, is smooth over the complex numbers. -/
theorem RealizesSubdivision.smooth_closure_stratum {W V : Over 𝐒}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral V.left] [IsSeparated V.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    {U : W.left.Opens} {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {f : V ⟶ W} (hf : RealizesSubdivision W V U hK Δ f)
    (hΔ : ∀ c, (Δ.fan c).IsRegular) (c₀ : (ConeComplex.mk _ hK).Cell) (τ : (Δ.fan c₀).cones)
    (hpos : ∃ v ∈ τ.1, ∀ r, 0 < v r) :
    Smooth ((Scheme.IdealSheafData.vanishingIdeal
      (⟨closure (hf.stratum c₀ τ hpos), isClosed_closure⟩ : Closeds V.left)).subschemeι ≫ V.hom) := by
  have := hK.finite_ray
  let _ : ∀ c : (ConeComplex.mk _ hK).Cell, Fintype ((ConeComplex.mk _ hK).rays c) :=
    fun c => Fintype.ofFinite _
  obtain ⟨-, -, -, -, -, hmono, -, -⟩ := PreConeComplex.isRegular_iff.1 hK
  refine smooth_vanishingIdeal_of_local V.hom _ fun z hz => ?_
  obtain ⟨c, hc⟩ := toroidalBoundaryComplex.exists_mem_carrier (U := (U : Set W.left)) (f.left z)
  obtain ⟨O, hzO, b, hbs, hO, hb, hcoord, q, hq⟩ := hf.exists_coordinates hc
  have hqs : Smooth q := MorphismProperty.of_isPullback (P := @Smooth) hq inferInstance
  have hle : (ConeComplex.mk _ hK).faceLE c₀ c := by
    by_contra hle
    exact hf.notMem_closure_stratum hpos hle hO ⟨z, hzO⟩ hz
  have hr := hmono c c₀ hle
  let σ : (Δ.fan c).cones := ⟨_, Δ.map_faceExtend_mem_fan hr hle τ.2⟩
  have := quasiCompact_algebraicRealizationStructureMap (Δ.fan c)
  have := locallyOfFiniteType_algebraicRealizationStructureMap (Δ.fan c)
  have hover : q ≫ (Δ.fan c).algebraicRealizationStructureMap =
      (f.left ⁻¹ᵁ O).ι ≫ V.hom :=
    comp_eq_of_square hq.w (Over.w (Δ.toricMap c)) hb (morphismRestrict_ι f.left O) (Over.w f)
  exact ⟨f.left ⁻¹ᵁ O, hzO, (Δ.fan c).algebraicRealization,
    Stacks.AlgebraicGeometry.noetherianSpace_of_locallyOfFiniteType
      (Δ.fan c).algebraicRealizationStructureMap,
    (Δ.fan c).algebraicRealizationStructureMap, q, hqs, coneClosedSet (Δ.fan c) σ, hover,
    fun x => (hf.mem_closure_stratum_iff hΔ hpos hle hr hO b hb hcoord hq rfl x).symm,
    smooth_coneClosedSet (Δ.fan c) (hΔ c) σ⟩

end HodgeAtoms
