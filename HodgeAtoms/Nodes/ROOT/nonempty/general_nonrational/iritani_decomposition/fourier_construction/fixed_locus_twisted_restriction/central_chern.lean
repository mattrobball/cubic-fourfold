module
public import HodgeAtoms.Nodes.«def».algebraic_bundle_singular_chern_character
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
public import HodgeAtoms.Nodes.«def».qrr_flow.three.eval
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_class

import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective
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

/-- A Chern cap from one factor of a scheme power acts on arbitrary
cohomology tests by multiplication with the pulled back Chern class. -/
theorem bigJFixed_central_chern {ar : ℕ} (pos : Fin ar) (F : SmoothProjectiveComplexVariety)
    (V : FiniteLocallyFreeSheaf F.scheme) (k : ℕ)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (hV : ∀ x, V.rank x = r)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj V.obj)
    (a : OrdinaryCohomologyRing (ComplexPoint (schemePower F.over ar)) ℂ) (m : ℤ) (hk : k ≤ r) :
    let T := schemePower F.over ar
    let S : StackOver (Spec (.of ℂ)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
    let p : StackInGroupoids.Hom S.X (schemeStack F.scheme) :=
      schemeStackMap (Limits.WidePullback.π (fun _ : Fin ar => F.over.hom) pos)
    letI : AlgebraicGeometry.IsIntegral T.left := (schemePower_projective_integral F ar).1
    letI : IsLocallyNoetherian T.left := (schemePower_projective_integral F ar).2.1
    letI : IsProjective T.hom := (schemePower_projective_integral F ar).2.2.1
    letI : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
      (schemePower_projective_integral F ar).2.2.2.1
    let pair := fun (b : OrdinaryCohomologyRing (ComplexPoint T) ℂ) (d : ℤ) (x : rationalChowGroup S.X d) =>
      totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint T))
        b
        (projectiveCycleClassTotal T d
          (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ T.left d).toIntLinearMap x))
    let V' : FiniteLocallyFreeSheaf.FixedRank F.over.left r :=
      ⟨V, (FiniteLocallyFreeSheaf.isConstantRank_iff V r).mpr hV⟩
    let c := fun i : ℕ => DirectSum.of (cohomologyPart F) (2 * i)
      ((algebraicBundleSingularChernCharacter F.over r V' ℂ).1 i)
    ∀ (hS : IsSeparatedDMFiniteType S) (x : rationalChowGroup S.X m),
      pair a (m - (k : ℤ)) (chernOperationsDMStacks S hS
        (stackFiniteLocallyFree_pullback p E) r (stackFiniteLocallyFree_pullback_rank p E r hr) k m x) =
      pair (a * ordinaryCohomologyPullback ℂ (schemePowerProjTop F.over ar pos).hom (c k)) m x := by
  intro T S p pair V' c hS x
  have hc : c 0 = 1 := algebraicBundleSingularChernCharacter_zero_term_eq_one F.over r V'
  let Q := fun (j : ℕ) (z : ℤ) (u : rationalChowGroup S.X z) =>
    pair (a * ordinaryCohomologyPullback ℂ (schemePowerProjTop F.over ar pos).hom (c j)) z u
  let D : ∀ z, rationalChowGroup S.X z →ₗ[ℚ] ℂ := fun z =>
    { toFun := pair a z
      map_add' := by intros; simp only [pair, map_add]
      map_smul' := by intros; simp only [pair, map_rat_smul, RingHom.id_apply] }
  let E' := stackFiniteLocallyFree_pullback p E
  have hrE := stackFiniteLocallyFree_pullback_rank p E r hr
  refine qrrFlowSegrePairing S hS E' r hrE D Q ?_ ?_ k hk m x
  · intro z u
    dsimp only [Q]
    rw [hc, map_one, mul_one]
    rfl
  intro n hn hnr z u
  refine qrrFlowHyperplane S hS E' r hrE Q ?_ n hn hnr z u ?_
  · intro j l
    simp only [Q, pair, map_zero]
  obtain ⟨atlas⟩ := exists_topologicalVectorBundleOnPointsAtlas F.over r V'
  have hl := qrrFlowGRRSegreLift pos F V E r hr hV e atlas (by omega) hS z u
  obtain ⟨Z, hI, hN, hP, hft, d, hd, h₂, hcount, f, hf, hZ, B, hB, hi, L, he, g, t,
    hg, hξ, ht⟩ := hl
  let W := (topologicalVectorBundleOnPoints F.over r V' atlas).Fiber
  let P := SymplecticGeometry.Bundle.ProjectiveBundle ℂ (Fin r → ℂ) W
  let π : TopCat.of P ⟶ TopCat.of (ComplexPoint F.over) :=
    TopCat.ofHom (SymplecticGeometry.Bundle.ProjectiveBundle.projection ℂ (Fin r → ℂ) W)
  obtain ⟨A, hA⟩ := qrrFlowGRRProjectivePairing pos F Z d hZ B hB L he _ t f π.hom g _ hg hξ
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
  dsimp only [Q, pair, E']
  rw [ht (r - j + (n - 1))]

end HodgeAtoms
