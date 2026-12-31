module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.padNonzero.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.borelCohomology_stability_bijective
import HodgeAtoms.Nodes.change.borel_approximation_perm.homotopic_id
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

public noncomputable section

open CategoryTheory
namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction
attribute [local instance high] SMulMemClass.continuousSMul

local notation "V[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)
local notation "C₂" => ModuleCat.of ℂ ℂ

/-- A fibrewise identity map from the first to the second Borel model, induced
by any equivariant map of punctured vector spaces, has the standard pullback
in degree two. Interpolate in disjoint coordinate blocks at stage five. -/
theorem borelOne_equivariant_pullback_two (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (φ : C(V[1], V[2]))
    (hφ : ∀ (s : ℂˣ) (v : V[1]), φ (s • v) = s • φ v)
    (f : borelApproximation Y 1 ⟶ borelApproximation Y 2)
    (hf : ∀ v y, f (TauCeti.BalancedProduct.mk ℂˣ v y) =
      TauCeti.BalancedProduct.mk ℂˣ (φ v) y) :
    TopCat.singularCohomologyMap (R := C₂) (k := ℂ) (M := C₂) f 2 =
      TopCat.singularCohomologyMap (finiteModelInclusion Y 1 2 (by decide)) 2 := by
  let A : V[1] → V[5] := fun v => padNonzero (show 2 ≤ 5 by decide) (φ v)
  let B : V[1] → V[5] := padNonzero (show 1 ≤ 5 by decide)
  let raw : unitInterval × V[1] → Fin 6 → ℂ := fun p i =>
    (1 - (p.1.val : ℂ)) * (A p.2).val i + (p.1.val : ℂ) * (B p.2).val (Fin.revPerm i)
  have hne (p : unitInterval × V[1]) : raw p ≠ 0 := by
    intro h
    by_cases ht : (p.1.val : ℂ) = 1
    · apply (B p.2).property
      funext i
      have hi := congrFun h (Fin.revPerm.symm i)
      simpa [raw, ht] using hi
    · apply (φ p.2).property
      funext i
      let j : Fin 6 := ⟨i.val, by omega⟩
      have hA : (A p.2).val j = (φ p.2).val i := by
        rw [show A p.2 = padNonzero (show 2 ≤ 5 by decide) (φ p.2) from rfl,
          padNonzero_apply, dite_eq_left (show j.val < 2 + 1 from i.isLt)]
      have hB : (B p.2).val (Fin.revPerm j) = 0 := by
        have hj : ¬(Fin.revPerm j).val < 1 + 1 := by
          rw [Fin.revPerm_apply, Fin.val_rev]
          dsimp [j]
          omega
        exact (padNonzero_apply (show 1 ≤ 5 by decide) p.2 (Fin.revPerm j)).trans (dite_eq_right hj)
      have hh : (1 - (p.1.val : ℂ)) * (A p.2).val j +
          (p.1.val : ℂ) * (B p.2).val (Fin.revPerm j) = 0 := congrFun h j
      rw [hA, hB, mul_zero, add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (Ne.symm ht))
  let H : unitInterval × V[1] → V[5] := fun p => ⟨raw p, hne p⟩
  have padCont {n : ℕ} (hn : n ≤ 5) (i : Fin 6) :
      Continuous (fun v : V[n] => (padNonzero hn v).val i) := by
    simp only [padNonzero_apply]
    split
    · exact (continuous_apply _).comp continuous_subtypeVal
    · exact continuous_const
  have hc : Continuous H := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have ht : Continuous (fun p : unitInterval × V[1] => (p.1.val : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)
    exact ((continuous_const.sub ht).mul
      ((padCont (show 2 ≤ 5 by decide) i).comp (φ.continuous.comp continuous_snd))).add
      (ht.mul ((padCont (show 1 ≤ 5 by decide) (Fin.revPerm i)).comp continuous_snd))
  have padSmul {n : ℕ} (hn : n ≤ 5) (i : Fin 6) (s : ℂˣ) (v w : V[n])
      (hw : ∀ j, w.val j = s.val * v.val j) :
      (padNonzero hn w).val i = s.val * (padNonzero hn v).val i := by
    rw [padNonzero_apply, padNonzero_apply]
    split
    · exact hw _
    · exact (mul_zero _).symm
  have he (t : unitInterval) (s : ℂˣ) (v : V[1]) : H (t, s • v) = s • H (t, v) := by
    apply Subtype.ext
    funext i
    change raw (t, s • v) i = (s : ℂ) * raw (t, v) i
    simp only [raw, A, B, hφ]
    rw [padSmul (show 2 ≤ 5 by decide) i s (φ v) (s • φ v) (fun _ => rfl),
      padSmul (show 1 ≤ 5 by decide) (Fin.revPerm i) s v (s • v) (fun _ => rfl)]
    ring
  let G : unitInterval → borelApproximation Y 1 → borelApproximation Y 5 := fun t =>
    Quotient.map' (Prod.map (fun v => H (t, v)) id) fun p q ⟨s, hs⟩ =>
      ⟨s, by cases hs; exact Prod.ext (he t s _).symm rfl⟩
  have hg : Continuous (fun p : unitInterval × borelApproximation Y 1 => G p.1 p.2) := by
    have hq := IsOpenQuotientMap.prodMap (IsOpenQuotientMap.id (X := unitInterval))
      (isOpenQuotientMap_balancedProductMk (G := ℂˣ) (E := V[1]) (A := Y))
    refine hq.isQuotientMap.continuous_iff.mpr ?_
    exact continuous_quotient_mk'.comp
      ((hc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
  let i := finiteModelInclusion Y 2 5 (by decide)
  let j := finiteModelInclusion Y 1 5 (by decide)
  let π := borelApproximationPerm Y 5 Fin.revPerm
  have hom : ContinuousMap.Homotopy (f ≫ i).hom (j ≫ π).hom := by
    refine { toFun := fun p => G p.1 p.2, continuous_toFun := hg,
             map_zero_left := ?_, map_one_left := ?_ }
    · intro z
      induction z using TauCeti.BalancedProduct.ind with
      | h v y =>
        change TauCeti.BalancedProduct.mk ℂˣ (H (0, v)) y =
          i (f (TauCeti.BalancedProduct.mk ℂˣ v y))
        rw [hf, show i = finiteModelInclusion Y 2 5 (by decide) from rfl, finiteModelInclusion_mk]
        have h0 : H (0, v) = A v := by
          apply Subtype.ext
          funext l
          change raw (0, v) l = _
          simp [raw]
        rw [h0]
        rfl
    · intro z
      induction z using TauCeti.BalancedProduct.ind with
      | h v y =>
        change TauCeti.BalancedProduct.mk ℂˣ (H (1, v)) y =
          π (j (TauCeti.BalancedProduct.mk ℂˣ v y))
        dsimp only [π, j]
        rw [finiteModelInclusion_mk, borelApproximationPerm_mk]
        refine congrArg (fun u : V[5] => TauCeti.BalancedProduct.mk ℂˣ u y) ?_
        apply Subtype.ext
        funext l
        change raw (1, v) l = (B v).val (Fin.revPerm l)
        simp [raw]
  have eq := TopCat.Homotopy.congr_singularCohomologyMap (f := f ≫ i) (g := j ≫ π)
    hom C₂ ℂ C₂ 2
  have hp : TopCat.singularCohomologyMap (R := C₂) (k := ℂ) (M := C₂) π 2 = 𝟙 _ :=
    borelApproximationPerm_singularCohomologyMap Y 5 Fin.revPerm C₂ ℂ C₂ 2
  have hj : j = finiteModelInclusion Y 1 2 (by decide) ≫ i :=
    (finiteModelInclusion_trans Y (show 1 ≤ 2 by decide) (show 2 ≤ 5 by decide)).symm
  rw [TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_comp, hp,
    Category.id_comp, hj, TopCat.singularCohomologyMap_comp] at eq
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (borelCohomology_stability_bijective C₂ Y 2 5 (by decide)).2 x
  exact congrArg (fun g => ModuleCat.Hom.hom g y) eq

end HodgeAtoms
