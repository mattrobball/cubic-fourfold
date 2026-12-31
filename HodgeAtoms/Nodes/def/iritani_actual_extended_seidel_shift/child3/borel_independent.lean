module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.toBorel
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.padNonzero
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.padNonzero.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.borelCohomology_stability_bijective
import HodgeAtoms.Nodes.change.borel_approximation_perm.homotopic_id
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.borel_independent.api
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

public noncomputable section

open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction
attribute [local instance high] SMulMemClass.continuousSMul

local notation "V[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)
local notation "C₂" => ModuleCat.of ℂ ℂ

/-- For any integer weight `k`, two weight-`k` equivariant maps of punctured vector spaces
induce the same pullback in degree two from the second finite Borel model of `Y` to `E_k(Y)`. -/
theorem SeidelVariety.toBorel_two_independent {k : ℤ}
    {Y : SmoothProjectiveComplexVariety} [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    (φ ψ : C(SeidelVector, V[2]))
    (hφ : ∀ (s : ℂˣ) (v : SeidelVector),
      (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val)
    (hψ : ∀ (s : ℂˣ) (v : SeidelVector),
      (ψ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (ψ v).val) :
    TopCat.singularCohomologyMap (R := C₂) (k := ℂ) (M := C₂)
        (E.toBorel φ hφ) 2 =
      TopCat.singularCohomologyMap (R := C₂) (k := ℂ) (M := C₂)
        (E.toBorel ψ hψ) 2 := by
  let F := ComplexPoint Y.over
  let A : SeidelVector → V[5] := fun v => padNonzero (show 2 ≤ 5 by decide) (φ v)
  let B : SeidelVector → V[5] := fun v => padNonzero (show 2 ≤ 5 by decide) (ψ v)
  let raw : unitInterval × SeidelVector → Fin 6 → ℂ := fun p i =>
    (1 - (p.1.val : ℂ)) * (A p.2).val i + (p.1.val : ℂ) * (B p.2).val (Fin.revPerm i)
  have hne (p : unitInterval × SeidelVector) : raw p ≠ 0 := by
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
        have hj : ¬(Fin.revPerm j).val < 2 + 1 := by
          rw [Fin.revPerm_apply, Fin.val_rev]
          dsimp [j]
          omega
        exact (padNonzero_apply (show 2 ≤ 5 by decide) (ψ p.2) (Fin.revPerm j)).trans
          (dite_eq_right hj)
      have hh : (1 - (p.1.val : ℂ)) * (A p.2).val j +
          (p.1.val : ℂ) * (B p.2).val (Fin.revPerm j) = 0 := congrFun h j
      rw [hA, hB, mul_zero, add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (Ne.symm ht))
  let H : unitInterval × SeidelVector → V[5] := fun p => ⟨raw p, hne p⟩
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
    have ht : Continuous (fun p : unitInterval × SeidelVector => (p.1.val : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)
    exact ((continuous_const.sub ht).mul
      ((padCont (show 2 ≤ 5 by decide) i).comp (φ.continuous.comp continuous_snd))).add
      (ht.mul ((padCont (show 2 ≤ 5 by decide) (Fin.revPerm i)).comp
        (ψ.continuous.comp continuous_snd)))
  have padSmul {n : ℕ} (hn : n ≤ 5) (i : Fin 6) (s : ℂˣ) (v w : V[n])
      (hw : ∀ j, w.val j = s.val * v.val j) :
      (padNonzero hn w).val i = s.val * (padNonzero hn v).val i := by
    rw [padNonzero_apply, padNonzero_apply]
    split
    · exact hw _
    · exact (mul_zero _).symm
  have hφ' (s : ℂˣ) (v : SeidelVector) : φ (s • v) = (s ^ k : ℂˣ) • φ v :=
    Subtype.ext (hφ s v)
  have hψ' (s : ℂˣ) (v : SeidelVector) : ψ (s • v) = (s ^ k : ℂˣ) • ψ v :=
    Subtype.ext (hψ s v)
  have he (t : unitInterval) (s : ℂˣ) (v : SeidelVector) :
      H (t, s • v) = (s ^ k : ℂˣ) • H (t, v) := by
    apply Subtype.ext
    funext i
    change raw (t, s • v) i = ((s ^ k : ℂˣ) : ℂ) * raw (t, v) i
    simp only [raw, A, B, hφ', hψ']
    rw [padSmul (show 2 ≤ 5 by decide) i (s ^ k : ℂˣ) (φ v) ((s ^ k : ℂˣ) • φ v)
        (fun _ => rfl),
      padSmul (show 2 ≤ 5 by decide) (Fin.revPerm i) (s ^ k : ℂˣ) (ψ v)
        ((s ^ k : ℂˣ) • ψ v) (fun _ => rfl)]
    ring
  let G : unitInterval → SeidelSpace k F → borelApproximation F 5 := fun t =>
    Quotient.lift
      (fun p : SeidelVector × F =>
        TauCeti.BalancedProduct.mk ℂˣ (H (t, p.1)) p.2)
      (by
        rintro ⟨a, y⟩ ⟨b, y'⟩ ⟨s, hs⟩
        obtain rfl : s • b = a := congrArg Prod.fst hs
        obtain rfl : (s ^ k : ℂˣ) • y' = y := congrArg Prod.snd hs
        change TauCeti.BalancedProduct.mk ℂˣ (H (t, s • b)) ((s ^ k : ℂˣ) • y') =
          TauCeti.BalancedProduct.mk ℂˣ (H (t, b)) y'
        rw [he t s b, TauCeti.BalancedProduct.mk_smul_left, inv_smul_smul])
  have hcontSeidel : Continuous (fun p : ℂˣ × SeidelVector => p.1 • p.2) := by
    have heq : (fun p : ℂˣ × SeidelVector => p.1 • p.2) =
        fun p => (⟨(p.1 : ℂ) • p.2.val, smul_ne_zero p.1.ne_zero p.2.property⟩ :
          SeidelVector) := by
      funext p
      apply Subtype.ext
      funext i
      rfl
    rw [heq]
    exact Continuous.subtype_mk
      ((Units.continuous_val.comp continuous_fst).smul
        (continuous_subtypeVal.comp continuous_snd)) _
  have hcontTw_std : Continuous (fun p : ℂˣ × F => (p.1 ^ k : ℂˣ) • p.2) :=
    ((continuous_zpow k).comp continuous_fst).smul continuous_snd
  have hq : IsOpenQuotientMap (fun p : SeidelVector × F => seidelMk k p.1 p.2) := by
    letI : MulAction ℂˣ F := cocharacterTwistAction k F
    haveI : ContinuousSMul ℂˣ SeidelVector := ⟨hcontSeidel⟩
    haveI : ContinuousSMul ℂˣ F := ⟨hcontTw_std⟩
    exact isOpenQuotientMap_balancedProductMk (G := ℂˣ) (E := SeidelVector) (A := F)
  have hg : Continuous (fun p : unitInterval × SeidelSpace k F => G p.1 p.2) := by
    have hqq := IsOpenQuotientMap.prodMap (IsOpenQuotientMap.id (X := unitInterval)) hq
    refine hqq.isQuotientMap.continuous_iff.mpr ?_
    exact continuous_quotient_mk'.comp
      ((hc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
  let i := finiteModelInclusion F 2 5 (by decide)
  let π := borelApproximationPerm F 5 Fin.revPerm
  have hom : ContinuousMap.Homotopy
      ((E.toBorel φ hφ) ≫ i).hom
      ((E.toBorel ψ hψ) ≫ (i ≫ π)).hom := by
    refine { toFun := fun p => G p.1 (E.points.symm p.2), continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }
    · exact hg.comp (continuous_fst.prodMk
        (E.points.symm.continuous.comp continuous_snd))
    · intro z
      let x : SeidelSpace k F := E.points.symm z
      have hz : z = E.points x := (E.points.apply_symm_apply z).symm
      rw [hz]
      change G 0 (E.points.symm (E.points x)) =
        i (E.toBorel φ hφ (E.points x))
      rw [E.points.symm_apply_apply]
      induction x using Quotient.inductionOn with
      | h p =>
        rcases p with ⟨v, y⟩
        change TauCeti.BalancedProduct.mk ℂˣ (H (0, v)) y =
          i (E.toBorel φ hφ (E.points (seidelMk k v y)))
        rw [SeidelVariety.toBorel_apply_seidelMk]
        change TauCeti.BalancedProduct.mk ℂˣ (H (0, v)) y =
          i (TauCeti.BalancedProduct.mk ℂˣ (φ v) y)
        rw [show i = finiteModelInclusion F 2 5 (by decide) from rfl,
          finiteModelInclusion_mk]
        have h0 : H (0, v) = A v := by
          apply Subtype.ext
          funext l
          change raw (0, v) l = (A v).val l
          simp [raw]
        rw [h0]
        rfl
    · intro z
      let x : SeidelSpace k F := E.points.symm z
      have hz : z = E.points x := (E.points.apply_symm_apply z).symm
      rw [hz]
      change G 1 (E.points.symm (E.points x)) =
        π (i (E.toBorel ψ hψ (E.points x)))
      rw [E.points.symm_apply_apply]
      induction x using Quotient.inductionOn with
      | h p =>
        rcases p with ⟨v, y⟩
        change TauCeti.BalancedProduct.mk ℂˣ (H (1, v)) y =
          π (i (E.toBorel ψ hψ (E.points (seidelMk k v y))))
        rw [SeidelVariety.toBorel_apply_seidelMk]
        change TauCeti.BalancedProduct.mk ℂˣ (H (1, v)) y =
          π (i (TauCeti.BalancedProduct.mk ℂˣ (ψ v) y))
        dsimp only [π, i]
        rw [finiteModelInclusion_mk, borelApproximationPerm_mk]
        refine congrArg (fun u : V[5] => TauCeti.BalancedProduct.mk ℂˣ u y) ?_
        apply Subtype.ext
        funext l
        change raw (1, v) l = (B v).val (Fin.revPerm l)
        simp [raw]
  have eq := TopCat.Homotopy.congr_singularCohomologyMap
    (f := (E.toBorel φ hφ) ≫ i)
    (g := (E.toBorel ψ hψ) ≫ (i ≫ π)) hom C₂ ℂ C₂ 2
  have hp : TopCat.singularCohomologyMap (R := C₂) (k := ℂ) (M := C₂) π 2 = 𝟙 _ :=
    borelApproximationPerm_singularCohomologyMap F 5 Fin.revPerm C₂ ℂ C₂ 2
  rw [TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_comp,
    TopCat.singularCohomologyMap_comp, hp, Category.id_comp] at eq
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (borelCohomology_stability_bijective C₂ F 2 5 (by decide)).2 x
  exact congrArg (fun g => ModuleCat.Hom.hom g y) eq

end HodgeAtoms
