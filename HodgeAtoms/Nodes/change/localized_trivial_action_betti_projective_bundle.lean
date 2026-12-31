module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.api
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_low_rank_vanishing_generator
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_first_chern
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

section PB

variable {K : Type u} [Field K]

/-- Iterated first Chern cap operations add up: `c₁(L)^a ∩ (c₁(L)^b ∩ x) = c₁(L)^(a+b) ∩ x`,
up to the degree bookkeeping. -/
theorem firstChernChowOperationIter_add
    (Z : StackOver (Spec (CommRingCat.of K)))
    (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (L : SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) L]
    (a b : ℕ) (m : ℤ) (x : rationalChowGroup Z.X m) :
    firstChernChowOperationIter Z hZ L a (m - (b : ℤ))
        (firstChernChowOperationIter Z hZ L b m x) =
      rationalChowReindex (X := Z.X)
        (show m - ((b + a : ℕ) : ℤ) = m - (b : ℤ) - (a : ℤ) by omega)
        (firstChernChowOperationIter Z hZ L (b + a) m x) := by
  induction a generalizing m with
  | zero =>
    rw [firstChernChowOperationIter_zero Z hZ L (m - (b : ℤ))
      (by simp : m - (b : ℤ) = m - (b : ℤ) - ((0 : ℕ) : ℤ))]
    have h₁ : m - (b : ℤ) = m - (b : ℤ) - ((0 : ℕ) : ℤ) := by simp
    rw [← rationalChowReindex_apply (X := Z.X) h₁]
    exact rationalChowReindex_eq_proof _ _ _
  | succ a ih =>
    have hsucc : m - (b : ℤ) - (a : ℤ) - 1 = m - (b : ℤ) - ((a + 1 : ℕ) : ℤ) := by
      push_cast; omega
    rw [firstChernChowOperationIter_succ Z hZ L a (m - (b : ℤ)) hsucc
      (firstChernChowOperationIter Z hZ L b m x)]
    rw [← rationalChowReindex_apply (X := Z.X) hsucc]
    rw [ih m]
    have h2 : m - ((b + a : ℕ) : ℤ) = m - (b : ℤ) - (a : ℤ) := by push_cast; omega
    have hc1 : m - ((b + a : ℕ) : ℤ) - 1 = m - (b : ℤ) - (a : ℤ) - 1 := by push_cast; omega
    rw [firstChernChowOperation_reindex Z hZ L h2 hc1
      (firstChernChowOperationIter Z hZ L (b + a) m x)]
    have hsucc2 : m - ((b + a : ℕ) : ℤ) - 1 = m - ((b + a + 1 : ℕ) : ℤ) := by push_cast; omega
    have hcast : firstChernChowOperationIter Z hZ L (b + (a + 1)) m x =
        rationalChowReindex (X := Z.X) hsucc2
          (firstChernChowOperation Z hZ L (m - ((b + a : ℕ) : ℤ))
            (firstChernChowOperationIter Z hZ L (b + a) m x)) :=
      (firstChernChowOperationIter_succ Z hZ L (b + a) m hsucc2 x).trans
        (rationalChowReindex_apply (X := Z.X) hsucc2 _).symm
    rw [hcast]
    rw [rationalChowReindex_trans (X := Z.X) hc1 hsucc
      (firstChernChowOperation Z hZ L (m - ((b + a : ℕ) : ℤ))
        (firstChernChowOperationIter Z hZ L (b + a) m x)),
      rationalChowReindex_trans (X := Z.X) hsucc2
        (show m - ((b + a + 1 : ℕ) : ℤ) = m - (b : ℤ) - ((a + 1 : ℕ) : ℤ) by push_cast; omega)
        (firstChernChowOperation Z hZ L (m - ((b + a : ℕ) : ℤ))
          (firstChernChowOperationIter Z hZ L (b + a) m x))]

/-- The low-rank Segre operations of a bundle of rank `r` vanish in degree `e` with
`e + 2 ≤ r`. -/
theorem segreLowRank_eq_zero
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ) (hr : 1 ≤ r)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (m : ℤ) (e : ℕ) (he : e + 2 ≤ r) :
    (segreOperationsDMStacks Y hY F r hF).1 e m = 0 := by
  classical
  let ec := (rationalChowQuotientComparison Y hY m).exists.choose
  let S := (segreOperationsDMStacks Y hY F r hF).1 e m
  let q := Submodule.mkQ (rationalEquivalenceSubspace K Y hY m)
  have hgen : ∀ (W : {W : IntegralClosedSubstack Y //
      W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m}),
      S (ec (q (Finsupp.single W 1))) = 0 :=
    fun W => segreLowRankVanishing_generator Y hY F r hr hF m e he W
  have hφ : S.comp (ec.toLinearMap.comp q) = 0 := by
    refine Finsupp.lhom_ext (fun W c => ?_)
    have hc : (Finsupp.single W c : {W : IntegralClosedSubstack Y //
        W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m} →₀ ℚ) =
        c • Finsupp.single W (1 : ℚ) := by
      ext W'
      simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases h : W' = W
      · subst h; simp
      · simp [h]
    rw [hc]
    change S (ec (q (c • Finsupp.single W (1 : ℚ)))) = 0
    rw [map_smul, map_smul, map_smul, hgen W, smul_zero]
  apply LinearMap.ext
  intro x
  obtain ⟨f, hf⟩ := Submodule.mkQ_surjective (rationalEquivalenceSubspace K Y hY m) (ec.symm x)
  have hx : x = ec (q f) := by
    rw [← ec.apply_symm_apply x]
    exact congrArg ec hf.symm
  rw [hx]
  exact LinearMap.congr_fun hφ f

/-- The projective-bundle formula map of the projective bundle of a finite locally free
module `F` of rank `n + 1` on a separated finite-type Deligne–Mumford stack `Y`:
`(b_j) ↦ Σ_{j = 0}^{n} c₁(O(1))^j ∩ q^* b_j`, with `b_j` in degree `d - n + j`. -/
def projectiveBundleFormulaMap
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (n : ℕ) (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = n + 1)
    (d : ℤ) :
    (∀ j : Fin (n + 1), rationalChowGroup Y.X (d - (n : ℤ) + (j : ℤ))) →ₗ[ℚ]
      rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (n + 1) hF)).X d :=
  let Fet := stackFiniteLocallyFree_toEtale F
  let hFet := stackFiniteLocallyFree_toEtale_hasRank hY.1 F (n + 1) hF
  let P := stackProjectiveBundleStack Y hY.1 Fet hFet
  let q := stackProjectiveBundleProj Y hY.1 Fet hFet
  let hP : IsSeparatedDMFiniteType P :=
    ⟨stackProjectiveBundle_isDeligneMumford hY.1 Fet hFet,
      HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 Fet hFet,
      stackProjectiveBundle_isFiniteType hY.1 hY.2.2 Fet hFet⟩
  let hqFlat : IsFlatMorphismDMStacks q.left := stackProjectiveBundle_isFlat hY.1 Fet hFet
  let hqDim : IsPureRelativeDimensionDMStacks q.left n :=
    stackProjectiveBundle_isPureRelativeDimension hY.1 Fet (Nat.succ_pos n) hFet
  let taut := stackTautologicalLineSubbundle Y hY.1 F hF
  let O1 := stackFiniteLocallyFree_toEtale taut.twisting
  let hO1 : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) O1 :=
    etaleModuleHasRank_one_isInvertible O1
      (stackFiniteLocallyFree_toEtale_hasRank hP.1 taut.twisting 1 taut.twisting_rank_eq)
  ∑ j : Fin (n + 1),
    (rationalChowReindex (X := P.X)
        (show d - (n : ℤ) + ((j : ℕ) : ℤ) + (n : ℤ) - ((j : ℕ) : ℤ) = d by omega)).comp
      ((@firstChernChowOperationIter K _ P hP O1 hO1 (j : ℕ)
          (d - (n : ℤ) + ((j : ℕ) : ℤ) + (n : ℤ))).comp
        ((rationalChowFlatPullback hP hY q hqFlat n hqDim (d - (n : ℤ) + ((j : ℕ) : ℤ))).comp
          (LinearMap.proj j)))

/-- The projective-bundle formula map applied to a tuple `b`: it is the sum over `j` of
`c₁(O(1))^j ∩ q^* b_j`. -/
theorem projectiveBundleFormulaMap_apply
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (n : ℕ) (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = n + 1)
    (d : ℤ) (b : ∀ j : Fin (n + 1), rationalChowGroup Y.X (d - (n : ℤ) + (j : ℤ))) :
    projectiveBundleFormulaMap Y hY n F hF d b =
      let Fet := stackFiniteLocallyFree_toEtale F
      let hFet := stackFiniteLocallyFree_toEtale_hasRank hY.1 F (n + 1) hF
      let P := stackProjectiveBundleStack Y hY.1 Fet hFet
      let q := stackProjectiveBundleProj Y hY.1 Fet hFet
      let hP : IsSeparatedDMFiniteType P :=
        ⟨stackProjectiveBundle_isDeligneMumford hY.1 Fet hFet,
          HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 Fet hFet,
          stackProjectiveBundle_isFiniteType hY.1 hY.2.2 Fet hFet⟩
      let hqFlat : IsFlatMorphismDMStacks q.left := stackProjectiveBundle_isFlat hY.1 Fet hFet
      let hqDim : IsPureRelativeDimensionDMStacks q.left n :=
        stackProjectiveBundle_isPureRelativeDimension hY.1 Fet (Nat.succ_pos n) hFet
      let taut := stackTautologicalLineSubbundle Y hY.1 F hF
      let O1 := stackFiniteLocallyFree_toEtale taut.twisting
      let hO1 : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) O1 :=
        etaleModuleHasRank_one_isInvertible O1
          (stackFiniteLocallyFree_toEtale_hasRank hP.1 taut.twisting 1 taut.twisting_rank_eq)
      ∑ j : Fin (n + 1),
        rationalChowReindex (X := P.X)
            (show d - (n : ℤ) + ((j : ℕ) : ℤ) + (n : ℤ) - ((j : ℕ) : ℤ) = d by omega)
          (@firstChernChowOperationIter K _ P hP O1 hO1 (j : ℕ)
              (d - (n : ℤ) + ((j : ℕ) : ℤ) + (n : ℤ))
            (rationalChowFlatPullback hP hY q hqFlat n hqDim
              (d - (n : ℤ) + ((j : ℕ) : ℤ)) (b j))) := by
  unfold projectiveBundleFormulaMap
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

/-- The projective-bundle formula map is injective. -/
theorem projectiveBundleFormula_injective
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (n : ℕ) (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = n + 1)
    (d : ℤ) :
    Function.Injective (projectiveBundleFormulaMap Y hY n F hF d) := by
  classical
  intro b b' hbb'
  let Fet := stackFiniteLocallyFree_toEtale F
  let hFet := stackFiniteLocallyFree_toEtale_hasRank hY.1 F (n + 1) hF
  let P := stackProjectiveBundleStack Y hY.1 Fet hFet
  let q := stackProjectiveBundleProj Y hY.1 Fet hFet
  let hP : IsSeparatedDMFiniteType P :=
    ⟨stackProjectiveBundle_isDeligneMumford hY.1 Fet hFet,
      HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 Fet hFet,
      stackProjectiveBundle_isFiniteType hY.1 hY.2.2 Fet hFet⟩
  let hqFlat : IsFlatMorphismDMStacks q.left := stackProjectiveBundle_isFlat hY.1 Fet hFet
  let hqDim : IsPureRelativeDimensionDMStacks q.left n :=
    stackProjectiveBundle_isPureRelativeDimension hY.1 Fet (Nat.succ_pos n) hFet
  let hqProper : IsProperMorphismDMStacks hP hY q := stackProjectiveBundle_isProper hY Fet hFet
  let taut := stackTautologicalLineSubbundle Y hY.1 F hF
  let O1 := stackFiniteLocallyFree_toEtale taut.twisting
  haveI hO1 : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) O1 :=
    etaleModuleHasRank_one_isInvertible O1
      (stackFiniteLocallyFree_toEtale_hasRank hP.1 taut.twisting 1 taut.twisting_rank_eq)
  let term : ∀ j : Fin (n + 1),
      rationalChowGroup Y.X (d - (n : ℤ) + (j : ℤ)) →ₗ[ℚ] rationalChowGroup P.X d :=
    fun j =>
      (rationalChowReindex (X := P.X)
          (show d - (n : ℤ) + ((j : ℕ) : ℤ) + (n : ℤ) - ((j : ℕ) : ℤ) = d by omega)).comp
        ((firstChernChowOperationIter P hP O1 (j : ℕ) (d - (n : ℤ) + ((j : ℕ) : ℤ) + (n : ℤ))).comp
          (rationalChowFlatPullback hP hY q hqFlat n hqDim (d - (n : ℤ) + ((j : ℕ) : ℤ))))
  let Φ : (∀ j : Fin (n + 1), rationalChowGroup Y.X (d - (n : ℤ) + (j : ℤ))) →ₗ[ℚ]
      rationalChowGroup P.X d :=
    projectiveBundleFormulaMap Y hY n F hF d
  have hΦb : ∀ c, Φ c = ∑ j : Fin (n + 1), term j (c j) := by
    intro c
    have h1 : Φ = ∑ j : Fin (n + 1), (term j).comp (LinearMap.proj j) := rfl
    rw [h1]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  have hbb's : (∑ j : Fin (n + 1), term j (b j)) = ∑ j : Fin (n + 1), term j (b' j) := by
    rw [← hΦb b, ← hΦb b']
    exact hbb'
  have hΦ : Φ (b - b') = 0 := by
    rw [hΦb (b - b')]
    simp only [Pi.sub_apply, map_sub, Finset.sum_sub_distrib, sub_eq_zero]
    exact hbb's
  let S : ∀ (e : ℕ) (m : ℤ), rationalChowGroup Y.X m →ₗ[ℚ]
      rationalChowGroup Y.X (m + ((n + 1 : ℕ) : ℤ) - 1 - (e : ℤ)) :=
    (segreOperationsDMStacks Y hY F (n + 1) hF).1
  have hreindex_inj : ∀ {m n : ℤ} (h : m = n),
      Function.Injective (rationalChowReindex (X := Y.X) h) := by
    intro m n h
    exact (LinearEquiv.cast (R := ℚ) (M := fun d => rationalChowGroup Y.X d) h).injective
  have hid : ∀ {p q : ℤ} (h : p = q) (y : rationalChowGroup Y.X p),
      (((h ▸ (LinearMap.id : rationalChowGroup Y.X p →ₗ[ℚ] rationalChowGroup Y.X p)) :
        rationalChowGroup Y.X p →ₗ[ℚ] rationalChowGroup Y.X q) y) =
        rationalChowReindex (X := Y.X) h y := by
    intro p q h y
    cases h
    rw [rationalChowReindex_apply]
    rfl
  have segreDef : ∀ (e : ℕ) (m : ℤ) (x : rationalChowGroup Y.X m)
      (h : m + (n : ℤ) - (e : ℤ) = m + ((n + 1 : ℕ) : ℤ) - 1 - (e : ℤ)),
      S e m x = rationalChowReindex (X := Y.X) h
        (chowProperPushforward K (m + (n : ℤ) - (e : ℤ)) hP hY q hqProper
          (firstChernChowOperationIter P hP O1 e (m + (n : ℤ))
            (rationalChowFlatPullback hP hY q hqFlat n hqDim m x))) := by
    intro e m x h
    let push : DirectSum ℤ (fun d => rationalChowGroup P.X d) →ₗ[ℚ]
        DirectSum ℤ (fun d => rationalChowGroup Y.X d) :=
      DirectSum.toModule ℚ ℤ (DirectSum ℤ (fun d => rationalChowGroup Y.X d)) (fun d =>
        (DirectSum.lof ℚ ℤ (fun v => rationalChowGroup Y.X v) d).comp
          (chowProperPushforward K d hP hY q hqProper))
    let pull : DirectSum ℤ (fun d => rationalChowGroup Y.X d) →ₗ[ℚ]
        DirectSum ℤ (fun d => rationalChowGroup P.X d) :=
      DirectSum.toModule ℚ ℤ (DirectSum ℤ (fun d => rationalChowGroup P.X d)) (fun d =>
        (DirectSum.lof ℚ ℤ (fun v => rationalChowGroup P.X v) (d + (n : ℤ))).comp
          (rationalChowFlatPullback hP hY q hqFlat n hqDim d))
    let xop : Module.End ℚ (DirectSum ℤ (fun d => rationalChowGroup P.X d)) :=
      DirectSum.toModule ℚ ℤ (DirectSum ℤ (fun d => rationalChowGroup P.X d)) (fun d =>
        (DirectSum.lof ℚ ℤ (fun v => rationalChowGroup P.X v) (d - 1)).comp
          (firstChernChowOperation P hP O1 d))
    have hpush : ∀ (d : ℤ) (a : rationalChowGroup P.X d),
        push (DirectSum.lof ℚ ℤ (fun v => rationalChowGroup P.X v) d a) =
          DirectSum.lof ℚ ℤ (fun v => rationalChowGroup Y.X v) d
            (chowProperPushforward K d hP hY q hqProper a) := by
      intro d a
      simp only [push, DirectSum.toModule_lof, LinearMap.comp_apply]
    have hpull : ∀ (d : ℤ) (a : rationalChowGroup Y.X d),
        pull (DirectSum.lof ℚ ℤ (fun v => rationalChowGroup Y.X v) d a) =
          DirectSum.lof ℚ ℤ (fun v => rationalChowGroup P.X v) (d + (n : ℤ))
            (rationalChowFlatPullback hP hY q hqFlat n hqDim d a) := by
      intro d a
      simp only [pull, DirectSum.toModule_lof, LinearMap.comp_apply]
    have hx : ∀ (d : ℤ) (a : rationalChowGroup P.X d),
        xop (DirectSum.lof ℚ ℤ (fun v => rationalChowGroup P.X v) d a) =
          DirectSum.lof ℚ ℤ (fun v => rationalChowGroup P.X v) (d - 1)
            (firstChernChowOperation P hP O1 d a) := by
      intro d a
      simp only [xop, DirectSum.toModule_lof, LinearMap.comp_apply]
    have h1 := (segreOperationsDMStacks_lof Y hY F n hF hP hqProper hqFlat hqDim hO1
      push pull xop hpush hpull hx).1 e m x
    have hR : (xop ^ e) (pull (DirectSum.lof ℚ ℤ (fun v => rationalChowGroup Y.X v) m x)) =
        DirectSum.lof ℚ ℤ (fun v => rationalChowGroup P.X v) ((m + (n : ℤ)) - (e : ℤ))
          (firstChernChowOperationIter P hP O1 e (m + (n : ℤ))
            (rationalChowFlatPullback hP hY q hqFlat n hqDim m x)) := by
      rw [hpull]
      exact (firstChernChowOperationIter_lof P hP O1 xop hx e (m + (n : ℤ)) _).symm
    rw [hR] at h1
    rw [hpush] at h1
    have hcast : (m + (n : ℤ)) - (e : ℤ) = m + ((n + 1 : ℕ) : ℤ) - 1 - (e : ℤ) := by
      push_cast; omega
    have h1' := h1
    rw [← directSum_lof_cast_id (A := fun v => rationalChowGroup Y.X v) hcast
      (chowProperPushforward K ((m + (n : ℤ)) - (e : ℤ)) hP hY q hqProper
        (firstChernChowOperationIter P hP O1 e (m + (n : ℤ))
          (rationalChowFlatPullback hP hY q hqFlat n hqDim m x)))] at h1'
    have hcomp := congrArg (DirectSum.component ℚ ℤ (fun v => rationalChowGroup Y.X v)
      (m + ((n + 1 : ℕ) : ℤ) - 1 - (e : ℤ))) h1'
    simp only [DirectSum.component.lof_self] at hcomp
    rw [hid hcast _] at hcomp
    exact hcomp.trans (rationalChowReindex_eq_proof hcast h _)
  have hdiag : ∀ (m : ℤ) (x : rationalChowGroup Y.X m),
      rationalChowReindex (X := Y.X)
          (show m + ((n + 1 : ℕ) : ℤ) - 1 - ((n + 0 : ℕ) : ℤ) = m - 0 by push_cast; omega)
          (S n m x) =
        rationalChowReindex (X := Y.X) (show m = m - 0 by omega) x := by
    intro m x
    have h1 : m + ((n + 1 : ℕ) : ℤ) - 1 - ((n + 0 : ℕ) : ℤ) = m - 0 := by push_cast; omega
    have h2 : m = m - 0 := by omega
    have hz := LinearMap.congr_fun (segreOperationsDMStacks_zero_eq_id Y hY F (n + 1) hF m) x
    have hz1 : (((h1 ▸ (LinearMap.id : rationalChowGroup Y.X
          (m + ((n + 1 : ℕ) : ℤ) - 1 - ((n + 0 : ℕ) : ℤ)) →ₗ[ℚ]
            rationalChowGroup Y.X (m + ((n + 1 : ℕ) : ℤ) - 1 - ((n + 0 : ℕ) : ℤ)))) :
        rationalChowGroup Y.X (m + ((n + 1 : ℕ) : ℤ) - 1 - ((n + 0 : ℕ) : ℤ)) →ₗ[ℚ]
          rationalChowGroup Y.X (m - 0)) (S n m x)) =
        (((h2 ▸ (LinearMap.id : rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X m)) :
          rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X (m - 0)) x) := hz
    rw [hid h1 (S n m x), hid h2 x] at hz1
    exact (rationalChowReindex_eq_proof h1 _ (S n m x)).trans hz1
  have hEq : ∀ r : ℕ, r ≤ n → ∑ j : Fin (n + 1),
      rationalChowReindex (X := Y.X)
        (show d - (n : ℤ) + ((j : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) - 1 - (((j : ℕ) + r : ℕ) : ℤ) =
          d - (r : ℤ) by push_cast; omega)
        (S ((j : ℕ) + r) (d - (n : ℤ) + ((j : ℕ) : ℤ)) (b j - b' j)) = 0 := by
    intro r _
    have hstep : ∀ j : Fin (n + 1),
        chowProperPushforward K (d - (r : ℤ)) hP hY q hqProper
          (firstChernChowOperationIter P hP O1 r d (term j (b j - b' j)))
        = rationalChowReindex (X := Y.X)
            (show d - (n : ℤ) + ((j : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) - 1 -
              (((j : ℕ) + r : ℕ) : ℤ) = d - (r : ℤ) by push_cast; omega)
            (S ((j : ℕ) + r) (d - (n : ℤ) + ((j : ℕ) : ℤ)) (b j - b' j)) := by
      intro j
      let m : ℤ := d - (n : ℤ) + ((j : ℕ) : ℤ)
      have hterm : term j (b j - b' j) = rationalChowReindex (X := P.X)
          (show m + (n : ℤ) - ((j : ℕ) : ℤ) = d by omega)
          (firstChernChowOperationIter P hP O1 (j : ℕ) (m + (n : ℤ))
            (rationalChowFlatPullback hP hY q hqFlat n hqDim m (b j - b' j))) := rfl
      rw [hterm]
      have ha1 : m + (n : ℤ) - ((j : ℕ) : ℤ) = d := by omega
      have ha1' : m + (n : ℤ) - ((j : ℕ) : ℤ) - (r : ℤ) = d - (r : ℤ) := by omega
      rw [firstChernChowOperationIter_reindex P hP O1 r ha1 ha1']
      rw [firstChernChowOperationIter_add P hP O1 r (j : ℕ) (m + (n : ℤ))
        (rationalChowFlatPullback hP hY q hqFlat n hqDim m (b j - b' j))]
      rw [rationalChowReindex_trans (X := P.X)
        (m := (m + (n : ℤ)) - (((j : ℕ) + r : ℕ) : ℤ))
        (n := m + (n : ℤ) - ((j : ℕ) : ℤ) - (r : ℤ)) (p := d - (r : ℤ))
        (show (m + (n : ℤ)) - (((j : ℕ) + r : ℕ) : ℤ) =
          m + (n : ℤ) - ((j : ℕ) : ℤ) - (r : ℤ) by push_cast; omega) ha1']
      rw [← rationalChowReindex_properPushforward hP hY q hqProper
        (show m + (n : ℤ) - (((j : ℕ) + r : ℕ) : ℤ) = d - (r : ℤ) by push_cast; omega)
        (firstChernChowOperationIter P hP O1 ((j : ℕ) + r) (m + (n : ℤ))
          (rationalChowFlatPullback hP hY q hqFlat n hqDim m (b j - b' j)))]
      rw [segreDef ((j : ℕ) + r) m (b j - b' j)
        (show m + (n : ℤ) - (((j : ℕ) + r : ℕ) : ℤ) =
          m + ((n + 1 : ℕ) : ℤ) - 1 - (((j : ℕ) + r : ℕ) : ℤ) by push_cast; omega)]
      rw [rationalChowReindex_trans (X := Y.X)
        (m := m + (n : ℤ) - (((j : ℕ) + r : ℕ) : ℤ))
        (n := m + ((n + 1 : ℕ) : ℤ) - 1 - (((j : ℕ) + r : ℕ) : ℤ)) (p := d - (r : ℤ))
        (show m + (n : ℤ) - (((j : ℕ) + r : ℕ) : ℤ) =
          m + ((n + 1 : ℕ) : ℤ) - 1 - (((j : ℕ) + r : ℕ) : ℤ) by push_cast; omega)
        (show m + ((n + 1 : ℕ) : ℤ) - 1 - (((j : ℕ) + r : ℕ) : ℤ) = d - (r : ℤ) by
          push_cast; omega)]
    have hzero : chowProperPushforward K (d - (r : ℤ)) hP hY q hqProper
        (firstChernChowOperationIter P hP O1 r d (Φ (b - b'))) = 0 := by
      rw [hΦ, map_zero, map_zero]
    rw [← hzero]
    rw [hΦb (b - b'), map_sum, map_sum]
    exact Finset.sum_congr rfl (fun j _ => (hstep j).symm)
  have key : ∀ r : ℕ, r ≤ n → ∀ j : Fin (n + 1), n - r ≤ (j : ℕ) → b j = b' j := by
    intro r
    induction r with
    | zero =>
      intro _ j hj
      have hjt : (j : ℕ) = n := by omega
      have hsum0 := hEq 0 (Nat.zero_le n)
      have hsingle : (∑ j' : Fin (n + 1),
          rationalChowReindex (X := Y.X)
            (show d - (n : ℤ) + ((j' : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) - 1 -
              (((j' : ℕ) + 0 : ℕ) : ℤ) = d - (0 : ℤ) by push_cast; omega)
            (S ((j' : ℕ) + 0) (d - (n : ℤ) + ((j' : ℕ) : ℤ)) (b j' - b' j'))) =
          rationalChowReindex (X := Y.X)
            (show d - (n : ℤ) + ((j : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) - 1 -
              (((j : ℕ) + 0 : ℕ) : ℤ) = d - (0 : ℤ) by push_cast; omega)
            (S ((j : ℕ) + 0) (d - (n : ℤ) + ((j : ℕ) : ℤ)) (b j - b' j)) := by
        refine Finset.sum_eq_single j (fun j' _ hj' => ?_) (fun h => absurd (Finset.mem_univ j) h)
        have hlt : (j' : ℕ) < n := by
          have hle : (j' : ℕ) ≤ n := Nat.le_of_lt_succ j'.2
          have hne : (j' : ℕ) ≠ n := fun h => hj' (Fin.ext (h.trans hjt.symm))
          omega
        have hzero : S ((j' : ℕ) + 0) (d - (n : ℤ) + ((j' : ℕ) : ℤ)) = 0 :=
          segreLowRank_eq_zero Y hY F (n + 1) (by omega) hF _ _ (by omega)
        rw [hzero]
        simp
      rw [hsingle] at hsum0
      have hrew : ∀ (e : ℕ) (he : e = n),
          rationalChowReindex (X := Y.X)
            (show d - (n : ℤ) + ((j : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) - 1 - (e : ℤ) =
              d - (n : ℤ) + ((j : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) - 1 - n by rw [he])
            (S e (d - (n : ℤ) + ((j : ℕ) : ℤ)) (b j - b' j)) =
          S n (d - (n : ℤ) + ((j : ℕ) : ℤ)) (b j - b' j) := by
        intro e he'
        subst he'
        exact (rationalChowReindex_eq_proof _ rfl _).trans (rationalChowReindex_rfl _)
      have hS0 : S (j : ℕ) (d - (n : ℤ) + ((j : ℕ) : ℤ)) (b j - b' j) = 0 :=
        hreindex_inj _ (hsum0.trans (map_zero _).symm)
      have hS2 : S n (d - (n : ℤ) + ((j : ℕ) : ℤ)) (b j - b' j) = 0 := by
        rw [← hrew (j : ℕ) hjt, hS0, map_zero]
      have hd := hdiag (d - (n : ℤ) + ((j : ℕ) : ℤ)) (b j - b' j)
      rw [hS2, map_zero] at hd
      exact sub_eq_zero.mp (hreindex_inj _ (hd.symm.trans (map_zero _).symm))
    | succ r ih =>
      intro hr j hj
      have hjle : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.2
      by_cases hcase : (j : ℕ) = n - (r + 1)
      · let jstar : Fin (n + 1) := ⟨n - (r + 1), by omega⟩
        have hjstar : j = jstar := Fin.ext hcase
        rw [hjstar]
        have hsum0 := hEq (r + 1) hr
        have hsingle : (∑ j' : Fin (n + 1),
            rationalChowReindex (X := Y.X)
              (show d - (n : ℤ) + ((j' : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) - 1 -
                (((j' : ℕ) + (r + 1) : ℕ) : ℤ) = d - (r + 1 : ℤ) by push_cast; omega)
              (S ((j' : ℕ) + (r + 1)) (d - (n : ℤ) + ((j' : ℕ) : ℤ)) (b j' - b' j'))) =
            rationalChowReindex (X := Y.X)
              (show d - (n : ℤ) + ((jstar : ℕ) : ℤ) +
                ((n + 1 : ℕ) : ℤ) - 1 -
                (((jstar : ℕ) + (r + 1) : ℕ) : ℤ) =
                d - (r + 1 : ℤ) by push_cast; omega)
              (S ((jstar : ℕ) + (r + 1))
                (d - (n : ℤ) + ((jstar : ℕ) : ℤ))
                (b jstar - b' jstar)) := by
          refine Finset.sum_eq_single jstar
            (fun j' _ hj' => ?_) (fun h => absurd (Finset.mem_univ jstar) h)
          have hne : (j' : ℕ) ≠ n - (r + 1) := fun h => hj' (Fin.ext (by rw [h]))
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hzero : S ((j' : ℕ) + (r + 1)) (d - (n : ℤ) + ((j' : ℕ) : ℤ)) = 0 :=
              segreLowRank_eq_zero Y hY F (n + 1) (by omega) hF _ _ (by omega)
            rw [hzero]
            simp
          · have hbj : b j' = b' j' := ih (by omega) j' (by omega)
            rw [hbj, sub_self, map_zero, map_zero]
        rw [hsingle] at hsum0
        have he : (jstar : ℕ) + (r + 1) = n := by
          change (n - (r + 1)) + (r + 1) = n
          omega
        have hrew : ∀ (e : ℕ) (he : e = n),
            rationalChowReindex (X := Y.X)
              (show d - (n : ℤ) + ((jstar : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) - 1 - (e : ℤ) =
                d - (n : ℤ) + ((jstar : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) - 1 - n by rw [he])
              (S e (d - (n : ℤ) + ((jstar : ℕ) : ℤ)) (b jstar - b' jstar)) =
            S n (d - (n : ℤ) + ((jstar : ℕ) : ℤ)) (b jstar - b' jstar) := by
          intro e he'
          subst he'
          exact (rationalChowReindex_eq_proof _ rfl _).trans (rationalChowReindex_rfl _)
        have hS0 : S ((jstar : ℕ) + (r + 1)) (d - (n : ℤ) + ((jstar : ℕ) : ℤ))
            (b jstar - b' jstar) = 0 :=
          hreindex_inj _ (hsum0.trans (map_zero _).symm)
        have hS2 : S n (d - (n : ℤ) + ((jstar : ℕ) : ℤ)) (b jstar - b' jstar) = 0 := by
          rw [← hrew ((jstar : ℕ) + (r + 1)) he, hS0, map_zero]
        have hd := hdiag (d - (n : ℤ) + ((jstar : ℕ) : ℤ)) (b jstar - b' jstar)
        rw [hS2, map_zero] at hd
        exact sub_eq_zero.mp (hreindex_inj _ (hd.symm.trans (map_zero _).symm))
      · exact ih (by omega) j (by omega)
  have hall := key n (le_refl n)
  funext j
  exact hall j (by omega)

end PB

end HodgeAtoms.Stack


