module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.index_pair
import HodgeAtoms.Nodes.«def».qrr_flow.index_pair.api
import HodgeAtoms.Nodes.«def».qrr_flow.unstable.api
import HodgeAtoms.Nodes.«def».qrr_flow.api

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.eval_character.api
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.eval_pair.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.coeff
import HodgeAtoms.Nodes.«def».qrr_flow.grr.insertion.api
import HodgeAtoms.Nodes.«def».qrr_flow.virtual_pair.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_chern_character_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension.api
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
namespace HodgeAtoms
open Stack

open QRR
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)

/-- Recover the numerical coefficient from virtual pairings without truncations. -/
theorem qrrFlowGRRNumerical (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (n : ℕ) (d : effectiveNumericalCurveClasses F.structureMap)
    (b : Fin n → ℕ) (a : Fin n → CohomologyRing F) (r p : ℕ) :
    (((qrrFlowTwistedCorrelator F W hW V n b).2 d a).coeff r).coeff p =
      ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        qrrFlowVirtualPairing F n β b a p
          ((qrrFlowTwistingOperationTotal n β W hW V p).coeff r).val
          (virtualFundamentalClass F n β).classes := by
  rw [qrrFlowTwistedCorrelator_snd_apply_eq_sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [qrrFlowFixedCoeff, ← qrrFlowIndexPairing_virtual]
  split
  · rfl
  · exact (qrrFlowIndexPairing_negative F n β b a p (by omega) _).symm

variable (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    {W : Finset ℤ} (hW : 0 ∉ W) (B : W → FiniteLocallyFreeSheaf F.scheme) (u s : ℕ)

/-- Transfer an evaluation character through the twist to the insertion on the left. -/
theorem qrrFlowGRREvalTwistedCharacter (i : Fin n) (V : FiniteLocallyFreeSheaf F.scheme) (l : ℕ)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (hV : ∀ x, V.rank x = r)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj V.obj)
    (a : Fin n → CohomologyRing F) (k : ℤ) :
    let M := stableMapDMRealization F n β
    let hM := stableMapDMRealization_dm F n β
    let p := schemeStackMap (Limits.WidePullback.π (fun _ : Fin n => F.over.hom) i)
    let ev := evaluationProductMorphism F n β
    let G := stackFiniteLocallyFree_pullback p E
    let hg := stackFiniteLocallyFree_pullback_rank p E r hr
    let T : Module.End ℚ CH[M] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ (m - (l : ℤ))).comp ((dmStackChernCharacter M hM).1
        (stackFiniteLocallyFree_pullback ev.left G) r
        (stackFiniteLocallyFree_pullback_rank ev.left G r hg) l m)
    ∀ x, qrrFlowEvaluationPairing F n β a (k - (l : ℤ))
      (((qrrFlowTwistingOperationTotal n β W hW B s).coeff u).val (T x)) =
      qrrFlowEvaluationPairing F n β (Function.update a i (bundleChernCharacter F V l * a i)) k
        (((qrrFlowTwistingOperationTotal n β W hW B s).coeff u).val x) := by
  intro M hM p ev G hg T x
  have comm : a i * bundleChernCharacter F V l = bundleChernCharacter F V l * a i := by
    rw [bundleChernCharacter_def]
    exact (ordinaryCohomologyRing_commute_of_even (ComplexPoint F.over) (even_two_mul l) _ _).eq
  rw [← comm]
  refine Eq.trans (congrArg (qrrFlowEvaluationPairing F n β a (k - (l : ℤ)))
    (qrrFlowGRRTwistCharacter F n β hW B u s (stackFiniteLocallyFree_pullback ev.left G) r
      (stackFiniteLocallyFree_pullback_rank ev.left G r hg) l x).symm) ?_
  exact qrrFlowGRREvalCharacter F n β i V l E r hr hV e a k _

/-- Project the extra marking with its character and all descendants. -/
theorem qrrFlowGRRLeading (stable : β ≠ 0 ∨ 3 ≤ n)
    (V : FiniteLocallyFreeSheaf F.scheme) (l : ℕ)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (hV : ∀ x, V.rank x = r)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj V.obj)
    (a : Fin n → CohomologyRing F) (b : Fin n → ℕ) (j t : ℕ) (ht : j + l = t + 1) :
    let N := stableMapDMRealization F n β
    let hN := stableMapDMRealization_dm F n β
    let M := stableMapDMRealization F (n+1) β
    let hM := stableMapDMRealization_dm F (n+1) β
    let g := (actualStabilizationStableRange F n β stable).2.val.2.1
    ∀ (hp : IsProperMorphismDMStacks hM hN g),
    let push : CH[M] →ₗ[ℚ] CH[N] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ m).comp (chowProperPushforward ℂ m hM hN g hp)
    let p := schemeStackMap (Limits.WidePullback.π (fun _ : Fin (n+1) => F.over.hom) 0)
    let ev := evaluationProductMorphism F (n+1) β
    let G := stackFiniteLocallyFree_pullback p E
    let hg := stackFiniteLocallyFree_pullback_rank p E r hr
    let T : Module.End ℚ CH[M] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ (m - (l : ℤ))).comp ((dmStackChernCharacter M hM).1
        (stackFiniteLocallyFree_pullback ev.left G) r
        (stackFiniteLocallyFree_pullback_rank ev.left G r hg) l m)
    let c := Fin.cons (α := fun _ => ℕ) j b
    let P := ((List.finRange (n+1)).map fun i => stableMapPsiPowerTotal F (n+1) β i (c i)).prod
    qrrFlowEvaluationPairing F n β a (gwVirtualDimension F n β - ∑ i, (b i : ℤ) - ((s+t : ℕ) : ℤ))
      (((qrrFlowTwistingOperationTotal n β W hW B s).coeff u).val
        (push (T (P (virtualFundamentalClass F (n+1) β).classes)))) =
    qrrFlowVirtualPairing F (n+1) β c
      (Fin.cons (α := fun _ => CohomologyRing F) (bundleChernCharacter F V l) a) s
      ((qrrFlowTwistingOperationTotal (n+1) β W hW B s).coeff u).val
      (virtualFundamentalClass F (n+1) β).classes := by
  intro N hN M hM g hp push p ev G hg T c P
  let k := gwVirtualDimension F (n+1) β - ∑ i, (c i : ℤ) - (s : ℤ)
  have hk : gwVirtualDimension F n β - ∑ i, (b i : ℤ) - ((s+t : ℕ) : ℤ) = k - (l : ℤ) := by
    dsimp only [k, c]
    rw [gwVirtualDimension_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
  let a' : Fin (n+1) → CohomologyRing F := Fin.cases 1 a
  have ha : Function.update a' 0 (bundleChernCharacter F V l * a' 0) =
      Fin.cons (α := fun _ => CohomologyRing F) (bundleChernCharacter F V l) a := by
    funext i
    cases i using Fin.cases <;> simp [a']
  rw [hk, qrrFlowVirtualPairing_eval, ← ha]
  exact (qrrFlowGRREvalTwist F n β stable a (k - (l : ℤ)) hW B u s hp
    (T (P (virtualFundamentalClass F (n+1) β).classes))).trans
      (qrrFlowGRREvalTwistedCharacter F (n+1) β hW B u s 0 V l E r hr hV e a' k _)

/-- Project the marking correction with the colliding descendant exponent. -/
theorem qrrFlowGRRUpdated (i : Fin n) (V : FiniteLocallyFreeSheaf F.scheme) (l : ℕ)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (hV : ∀ x, V.rank x = r)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj V.obj)
    (a : Fin n → CohomologyRing F) (b : Fin n → ℕ) (j t : ℕ) (ht : j + l = t + 1)
    (hi : 1 ≤ b i + j) :
    let M := stableMapDMRealization F n β
    let hM := stableMapDMRealization_dm F n β
    let p := schemeStackMap (Limits.WidePullback.π (fun _ : Fin n => F.over.hom) i)
    let ev := evaluationProductMorphism F n β
    let G := stackFiniteLocallyFree_pullback p E
    let hg := stackFiniteLocallyFree_pullback_rank p E r hr
    let T : Module.End ℚ CH[M] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ (m - (l : ℤ))).comp ((dmStackChernCharacter M hM).1
        (stackFiniteLocallyFree_pullback ev.left G) r
        (stackFiniteLocallyFree_pullback_rank ev.left G r hg) l m)
    let c := Function.update b i (b i + j - 1)
    let P := ((List.finRange n).map fun z => stableMapPsiPowerTotal F n β z (c z)).prod
    qrrFlowEvaluationPairing F n β a (gwVirtualDimension F n β - ∑ z, (b z : ℤ) - ((s+t : ℕ) : ℤ))
      (((qrrFlowTwistingOperationTotal n β W hW B s).coeff u).val
        (T (P (virtualFundamentalClass F n β).classes))) =
    qrrFlowVirtualPairing F n β c
      (Function.update a i (bundleChernCharacter F V l * a i)) s
      ((qrrFlowTwistingOperationTotal n β W hW B s).coeff u).val
      (virtualFundamentalClass F n β).classes := by
  intro M hM p ev G hg T c P
  let k := gwVirtualDimension F n β - ∑ z, (c z : ℤ) - (s : ℤ)
  have hk : gwVirtualDimension F n β - ∑ z, (b z : ℤ) - ((s+t : ℕ) : ℤ) = k - (l : ℤ) := by
    have hu : (fun z => (c z : ℤ)) =
        Function.update (fun z => (b z : ℤ)) i ((b i + j - 1 : ℕ) : ℤ) := by
      funext z
      by_cases h : z = i <;> simp [c, h]
    have hs := Finset.sum_update_of_mem (Finset.mem_univ i) (fun z => (b z : ℤ))
      ((b i + j - 1 : ℕ) : ℤ)
    have ho := Finset.sum_update_of_mem (Finset.mem_univ i) (fun z => (b z : ℤ)) (b i : ℤ)
    rw [← hu] at hs
    rw [Function.update_eq_self] at ho
    dsimp only [k]
    rw [hs, ho]
    omega
  rw [hk, qrrFlowVirtualPairing_eval]
  exact qrrFlowGRREvalTwistedCharacter F n β hW B u s i V l E r hr hV e a k _

end HodgeAtoms
