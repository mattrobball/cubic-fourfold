module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter
public import HodgeAtoms.Nodes.def.dm_stack_chern_character.chern_operation_total.api
public import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex.api
public import HodgeAtoms.Nodes.def.chow.stack_rational_flat_pullback.api.rational_chow_flat_pullback_def
public import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.chern_flat_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_marked_curve_chart.space_rep_equivalence

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms HodgeAtoms.Stack Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {K : Type u} [Field K]

/-- The structure morphism `P^0_K → Spec K` is an isomorphism. -/
theorem projStack_toSpec_zero_isIso :
    IsIso (AlgebraicGeometry.ProjectiveSpace.toSpec 0 K) := by
  have hU : AlgebraicGeometry.ProjectiveSpace.U 0 K 0 = ⊤ := by
    apply top_unique
    rw [← AlgebraicGeometry.ProjectiveSpace.iSup_U (n := 0) (R := K)]
    refine iSup_le fun i => ?_
    have hi : i = (0 : Fin 1) := by fin_cases i; rfl
    subst hi
    exact le_rfl
  have hchart : IsIso (AlgebraicGeometry.ProjectiveSpace.chart
      (n := 0) (R := K) 0) := by
    apply AlgebraicGeometry.isIso_of_isOpenImmersion_of_opensRange_eq_top
    rw [AlgebraicGeometry.ProjectiveSpace.opensRange_chart]
    exact hU
  have hC : IsIso (Spec.map (CommRingCat.ofHom
      (MvPolynomial.C : K →+* MvPolynomial (Fin 0) K))) := by
    let e : K ≃+* MvPolynomial (Fin 0) K :=
      (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm.toRingEquiv
    have he : CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (Fin 0) K) =
        CommRingCat.ofHom e.toRingHom := by
      ext a
      simp [e]
    rw [he]
    exact inferInstanceAs (IsIso (Scheme.Spec.mapIso e.toCommRingCatIso.op).hom)
  have h := AlgebraicGeometry.ProjectiveSpace.chart_toSpec
    (n := 0) (R := K) (0 : Fin 1)
  have hcomp : IsIso ((AlgebraicGeometry.ProjectiveSpace.chart (n := 0) (R := K) 0) ≫
      AlgebraicGeometry.ProjectiveSpace.toSpec 0 K) := by
    rw [h]; exact hC
  haveI : IsIso ((AlgebraicGeometry.ProjectiveSpace.chart (n := 0) (R := K) 0) ≫
      AlgebraicGeometry.ProjectiveSpace.toSpec 0 K) := hcomp
  exact IsIso.of_isIso_comp_left
    (AlgebraicGeometry.ProjectiveSpace.chart (n := 0) (R := K) 0)
    (AlgebraicGeometry.ProjectiveSpace.toSpec 0 K)

/-- The second projection `P^0_K × X → X` is a fibrewise equivalence. -/
theorem twoFibreProductSnd_zero_isFiberwiseEquiv
    (X : StackOver (Spec (CommRingCat.of K))) :
    (StackOver.twoFibreProductSnd (B := Spec (CommRingCat.of K))
      (toBaseHomL (projStack K 0)) (toBaseHomL X)).left.IsFiberwiseEquiv := by
  haveI : IsIso (AlgebraicGeometry.ProjectiveSpace.toSpec 0 K) :=
    projStack_toSpec_zero_isIso (K := K)
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  have hα : ((toBaseHomL (projStack K 0)).left.app ⟨op T⟩).toFunctor.IsEquivalence := by
    rw [toBaseHomL_left]
    exact schemeStackMap_isEquivalence (AlgebraicGeometry.ProjectiveSpace.toSpec 0 K) ⟨op T⟩
  change ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
    (toBaseHomL (projStack K 0)).left (toBaseHomL X).left).app ⟨op T⟩).toFunctor.IsEquivalence
  haveI := hα
  infer_instance

/-- Nilpotence of a total Chern operation transfers from the target of a fibrewise
equivalence to its source, with the pullback bundle. -/
theorem chernOperationTotal_pow_eq_zero_of_isFiberwiseEquiv
    {Y X : StackOver (Spec (CommRingCat.of K))}
    (hY : IsSeparatedDMFiniteType Y) (hX : IsSeparatedDMFiniteType X)
    (e : StackOver.Hom Y X) (he : e.left.IsFiberwiseEquiv)
    (F : StackFiniteLocallyFreeModule X.X) (d : ℕ)
    (hF : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = d)
    (j k : ℕ) (hzero : chernOperationTotal X hX F d hF j ^ k = 0) :
    chernOperationTotal Y hY (stackFiniteLocallyFree_pullback e.left F) d
      (fun x t => hF ((Pseudofunctor.CoGrothendieck.map e.left).obj x) t) j ^ k = 0 := by
  classical
  obtain ⟨hproper, hflat, hpure⟩ :=
    equiv_isProper_flat_pureDimensionZero hY hX e he
  have heApp : ∀ S : Scheme.{u},
      (e.left.app ⟨op S⟩).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mp he
  set Fe : StackFiniteLocallyFreeModule Y.X :=
    stackFiniteLocallyFree_pullback e.left F with hFeDef
  set hFe : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (Fe.pullback x).rank t = d := fun x t =>
    hF ((Pseudofunctor.CoGrothendieck.map e.left).obj x) t
  -- The degreewise flat pullback followed by the zero-degree reindexing.
  let φ : ∀ m : ℤ, rationalChowGroup X.X m →ₗ[ℚ] rationalChowGroup Y.X m :=
    fun m => (rationalChowReindex (X := Y.X) (Int.add_zero m)).comp
      (rationalChowFlatPullback hY hX e hflat 0 hpure m)
  have hφ_apply : ∀ (m : ℤ) (γ : rationalChowGroup X.X m),
      φ m γ = rationalChowReindex (X := Y.X) (Int.add_zero m)
        (rationalChowFlatPullback hY hX e hflat 0 hpure m γ) := by
    intro m γ; rfl
  have hφ_surj : ∀ m, Function.Surjective (φ m) := by
    intro m γ
    refine ⟨chowProperPushforward K m hY hX e hproper γ, ?_⟩
    rw [hφ_apply]
    exact rationalChowFlatPullback_comp_pushforward_of_isEquivalence
      hY hX e heApp hproper hflat hpure m γ
  -- The total degreewise map.
  let Φ : (DirectSum ℤ fun m => rationalChowGroup X.X m) →ₗ[ℚ]
      (DirectSum ℤ fun m => rationalChowGroup Y.X m) :=
    DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ (fun m => rationalChowGroup Y.X m) m).comp (φ m)
  have hΦ_lof : ∀ (m : ℤ) (γ : rationalChowGroup X.X m),
      Φ (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m γ) =
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m (φ m γ) := by
    intro m γ
    simp [Φ, DirectSum.toModule_lof]
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero Φ⟩
    | of m γ =>
        obtain ⟨u, hu⟩ := hφ_surj m γ
        refine ⟨DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m u, ?_⟩
        rw [hΦ_lof, hu]
        rfl
    | add y₁ y₂ ih₁ ih₂ =>
        obtain ⟨u₁, hu₁⟩ := ih₁
        obtain ⟨u₂, hu₂⟩ := ih₂
        exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂]⟩
  -- The total Chern operation commutes with `Φ`.
  have hcomm : (chernOperationTotal Y hY Fe d hFe j).comp Φ =
      Φ.comp (chernOperationTotal X hX F d hF j) := by
    apply DirectSum.linearMap_ext ℚ
    intro m
    apply LinearMap.ext
    intro γ
    simp only [LinearMap.comp_apply]
    have hleft : (chernOperationTotal Y hY Fe d hFe j)
        (Φ (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m γ)) =
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))
          (chernOperationsDMStacks Y hY Fe d hFe j m (φ m γ)) := by
      rw [hΦ_lof, chernOperationTotal_lof]
    have hright : Φ ((chernOperationTotal X hX F d hF j)
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m γ)) =
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))
          (φ (m - (j : ℤ)) (chernOperationsDMStacks X hX F d hF j m γ)) := by
      rw [chernOperationTotal_lof, hΦ_lof]
    have hinner : chernOperationsDMStacks Y hY Fe d hFe j m (φ m γ) =
        φ (m - (j : ℤ)) (chernOperationsDMStacks X hX F d hF j m γ) := by
      set zX : rationalChowGroup X.X (m - (j : ℤ)) := chernOperationsDMStacks X hX F d hF j m γ
      set zY : rationalChowGroup Y.X (m + ((0 : ℕ) : ℤ) - (j : ℤ)) :=
        chernOperationsDMStacks Y hY Fe d hFe j (m + ((0 : ℕ) : ℤ))
          (rationalChowFlatPullback hY hX e hflat 0 hpure m γ)
      have hflatChern := chernOperationsDMStacks_flatPullback X Y hX hY e 0 hflat hpure
        F d hF hFe m j γ
      have hcast : rationalChowReindex (X := Y.X)
          (by omega : (m - (j : ℤ)) + ((0 : ℕ) : ℤ) = m + ((0 : ℕ) : ℤ) - (j : ℤ))
          (rationalChowFlatPullback hY hX e hflat 0 hpure (m - (j : ℤ)) zX) = zY := by
        rw [rationalChowReindex_apply]
        exact hflatChern
      have hL : chernOperationsDMStacks Y hY Fe d hFe j m (φ m γ) =
          rationalChowReindex (X := Y.X)
            (show m + ((0 : ℕ) : ℤ) - (j : ℤ) = m - (j : ℤ) by omega) zY := by
        rw [hφ_apply]
        exact chernOperationsDMStacks_rationalChowReindex Y hY Fe d hFe j
          (Int.add_zero m)
          (rationalChowFlatPullback hY hX e hflat 0 hpure m γ)
      have hφz : φ (m - (j : ℤ)) zX =
          rationalChowReindex (X := Y.X)
            (show (m - (j : ℤ)) + ((0 : ℕ) : ℤ) = m - (j : ℤ) by omega)
            (rationalChowFlatPullback hY hX e hflat 0 hpure (m - (j : ℤ)) zX) := by
        rw [hφ_apply]
      rw [hL, hφz]
      rw [← hcast]
      rw [rationalChowReindex_trans]
    rw [hleft, hright, hinner]
  -- Powers commute too.
  have hpow : ∀ (t : ℕ) (u : DirectSum ℤ fun m => rationalChowGroup X.X m),
      (chernOperationTotal Y hY Fe d hFe j ^ t) (Φ u) =
        Φ ((chernOperationTotal X hX F d hF j ^ t) u) := by
    intro t
    induction t with
    | zero => intro u; simp
    | succ t ih =>
        intro u
        rw [pow_succ', mul_apply_eq_comp, ih u]
        have h1 : (chernOperationTotal Y hY Fe d hFe j)
              (Φ ((chernOperationTotal X hX F d hF j ^ t) u)) =
            Φ ((chernOperationTotal X hX F d hF j)
              ((chernOperationTotal X hX F d hF j ^ t) u)) := by
          simpa only [LinearMap.comp_apply] using
            LinearMap.congr_fun hcomm ((chernOperationTotal X hX F d hF j ^ t) u)
        rw [h1]
        congr 1
        rw [pow_succ', mul_apply_eq_comp]
  -- Now prove the operator vanishes.
  apply LinearMap.ext
  intro y
  obtain ⟨u, rfl⟩ := hΦ_surj y
  rw [hpow k u]
  have hz : (chernOperationTotal X hX F d hF j ^ k) u = 0 := by
    rw [hzero]; rfl
  change Φ ((chernOperationTotal X hX F d hF j ^ k) u) = 0
  rw [hz, map_zero]

/-- Base case `n = 0` of the product induction: nilpotence on `X` gives nilpotence on
`P^0_K × X`, with the same exponent. -/
theorem twoFibreProduct_chernOperationTotal_pow_eq_zero_zero
    (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
    (B : StackFiniteLocallyFreeModule X.X) (d : ℕ)
    (hB : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (B.pullback x).rank t = d)
    (j k : ℕ) (hXnil : chernOperationTotal X hX B d hB j ^ k = 0) :
    let P := StackOver.twoFibreProduct (toBaseHomL (projStack K 0)) (toBaseHomL X)
    let hP : IsSeparatedDMFiniteType P :=
      twoFibreProduct_dmFiniteType hX (baseStackL_dm K) (projStack_dm K 0)
        (toBaseHomL X) (toBaseHomL (projStack K 0))
    let q := StackOver.twoFibreProductSnd (toBaseHomL (projStack K 0)) (toBaseHomL X)
    chernOperationTotal P hP (stackFiniteLocallyFree_pullback q.left B) d
      (fun x t => hB ((Pseudofunctor.CoGrothendieck.map q.left).obj x) t) j ^ k = 0 := by
  intro P hP q
  exact chernOperationTotal_pow_eq_zero_of_isFiberwiseEquiv hP hX q
    (twoFibreProductSnd_zero_isFiberwiseEquiv X) B d hB j k hXnil

end HodgeAtoms.Stack
