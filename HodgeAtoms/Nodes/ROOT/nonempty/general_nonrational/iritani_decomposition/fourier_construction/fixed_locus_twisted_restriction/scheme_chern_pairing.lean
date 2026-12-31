module
public import HodgeAtoms.Nodes.«def».algebraic_bundle_singular_chern_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
public import HodgeAtoms.Nodes.«def».qrr_flow.three.eval
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_class

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_projective_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_segre_lift
import HodgeAtoms.Nodes.«def».qrr_flow.grr.generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.section_pairing
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.freeLineEuler
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api

public noncomputable section
open scoped DirectSum
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack QRR

/-- The scheme Chern operation pairs against cup product by the corresponding Betti class. -/
theorem bigJFixed_scheme_chern_pairing (F : SmoothProjectiveComplexVariety)
    (V : FiniteLocallyFreeSheaf F.scheme)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (hV : ∀ x, V.rank x = r)
    (e : (E.pullback ⟨F.scheme, ⟨⟨𝟙 F.scheme⟩⟩⟩).obj ≅ V.obj)
    (a : CohomologyRing F) (k : ℕ) (hk : k ≤ r) (m : ℤ) :
    letI : IsLocallyNoetherian F.over.left := LocallyOfFiniteType.isLocallyNoetherian F.over.hom
    letI : LocallyOfFiniteType (F.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (LocallyOfFiniteType F.over.hom)
    let S : StackOver (Spec (.of ℂ)) := ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩
    let pair := fun (b : CohomologyRing F) (d : ℤ) (x : rationalChowGroup S.X d) =>
      totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint F.over)) b
        (projectiveCycleClassTotal F.over d
          (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ F.over.left d).toIntLinearMap x))
    ∀ (hS : IsDeligneMumford S.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack S) (x : rationalChowGroup S.X m),
      pair a (m - (k : ℤ)) (chernOperationsDMStacks S hS E r hr k m x) =
      pair (a * DirectSum.of (cohomologyPart F) (2*k)
        ((algebraicBundleSingularChernCharacter F.over r
          ⟨V, (FiniteLocallyFreeSheaf.isConstantRank_iff V r).mpr hV⟩ ℂ).1 k)) m x := by
  intro S pair hS x
  let : IsLocallyNoetherian F.over.left := LocallyOfFiniteType.isLocallyNoetherian F.over.hom
  let : LocallyOfFiniteType (F.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (LocallyOfFiniteType F.over.hom)
  let V' : FiniteLocallyFreeSheaf.FixedRank F.over.left r :=
    ⟨V, (FiniteLocallyFreeSheaf.isConstantRank_iff V r).mpr hV⟩
  let c := fun i : ℕ => DirectSum.of (cohomologyPart F) (2 * i)
    ((algebraicBundleSingularChernCharacter F.over r V' ℂ).1 i)
  have hc : c 0 = 1 := algebraicBundleSingularChernCharacter_zero_term_eq_one F.over r V'
  let Q := fun (j : ℕ) (z : ℤ) (u : rationalChowGroup S.X z) =>
    pair (a * c j) z u
  let D : ∀ z, rationalChowGroup S.X z →ₗ[ℚ] ℂ := fun z =>
    { toFun := pair a z
      map_add' := by intros; simp only [pair, map_add]
      map_smul' := by intros; simp only [pair, map_rat_smul, RingHom.id_apply] }
  refine qrrFlowSegrePairing S hS E r hr D Q ?_ ?_ k hk m x
  · intro z u
    dsimp only [Q]
    rw [hc, mul_one]
    rfl
  intro n hn hnr z u
  refine qrrFlowHyperplane S hS E r hr Q ?_ n hn hnr z u ?_
  · intro j l
    simp only [Q, pair, map_zero]
  obtain ⟨atlas⟩ := exists_topologicalVectorBundleOnPointsAtlas F.over r V'
  have hl := bigJFixed_scheme_segre_lift F V E r hr hV e atlas (by omega) hS z u
  obtain ⟨Z, hI, hN, hP, hft, d, hd, h₂, hcount, f, hf, hZ, B, hB, hi, L, he, g, t,
    hg, hξ, ht⟩ := hl
  let W := (topologicalVectorBundleOnPoints F.over r V' atlas).Fiber
  let P := SymplecticGeometry.Bundle.ProjectiveBundle ℂ (Fin r → ℂ) W
  let π : TopCat.of P ⟶ TopCat.of (ComplexPoint F.over) :=
    TopCat.ofHom (SymplecticGeometry.Bundle.ProjectiveBundle.projection ℂ (Fin r → ℂ) W)
  obtain ⟨A, hA⟩ := bigJFixed_scheme_projective_pairing F Z d hZ B hB L he _ t f π.hom g _ hg hξ
    a
  have hrel := qrrFlowProjectiveRelation F r V' atlas (n - 1)
  have hsum := congrArg A hrel
  rw [map_sum, map_zero] at hsum
  refine Eq.trans (Finset.sum_congr rfl ?_) hsum
  intro j hj
  have hp (v : CohomologyRing F) :
      ordinaryCohomologyPullback ℂ π.hom v =
      (DirectSum.map fun l => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
        (k := ℂ) (M := ModuleCat.of ℂ ℂ) π l).hom.toAddMonoidHom) v := by
    change (ordinaryCohomologyPullback ℂ π.hom).toLinearMap v = _
    rw [ordinaryCohomologyPullback_toLinearMap]
    rfl
  have ha := hA (c j) (r - j + (n - 1))
  rw [hp] at ha
  refine Eq.trans ?_ ha
  dsimp only [Q, pair]
  exact congrArg (fun y => totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint F.over))
    (a * c j) (projectiveCycleClassTotal F.over (z + (r : ℤ) - 1 - ((r - j + (n - 1) : ℕ) : ℤ)) y))
    (ht (r - j + (n - 1)))

end HodgeAtoms
