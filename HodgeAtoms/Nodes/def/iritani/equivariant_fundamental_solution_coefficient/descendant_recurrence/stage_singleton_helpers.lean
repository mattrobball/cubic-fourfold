module

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow.api
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
public import Other.AlgebraicTopology.Singular.CoefficientBaseChange
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_chow_cap
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_cap_relation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.tensor_additivity
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Limits MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped BigOperators MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Translating an annihilating word of mixed tensor-power and character-line first Chern
operations on a separated finite-type DM stack into the corresponding word of linear combinations
`m • ψ - a • Λ`. -/
theorem IsGeometricStableMapBorelStage.stage_word_fold_zero
    (Q : StackInGroupoids.{0})
    (q : StackInGroupoids.Hom Q (quotientStackOver (T).X (Over.mk (𝟙 S))).X)
    (B : Scheme.{0})
    (cB : StackInGroupoids.Hom (schemeStack B) (quotientStackOver (T).X (Over.mk (𝟙 S))).X)
    (P_sch : Over S) (P_prod : P_sch.left ⟶ B)
    (M : StackOver S) (hM : IsSeparatedDMFiniteType M)
    (g : StackInGroupoids.Hom M.X Q)
    (bM : StackInGroupoids.Hom M.X (schemeStack B))
    (ev : StackInGroupoids.Hom M.X
      (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map P_sch.hom))).X)
    (σ : @Iso _ Pseudofunctor.StrongTrans.homCategory (g.vcomp q) (bM.vcomp cB))
    (hev_base : ev.vcomp (schemeStackMap P_prod) = bM)
    (P_line : StackFiniteLocallyFreeModule Q)
    (hP_rank : ∀ (x : Q.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (P_line.pullback x).rank t = 1)
    (iP : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g P_line)))
    (iN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback ev
          (stackFiniteLocallyFree_pullback (schemeStackMap P_prod)
            (stackFiniteLocallyFree_pullback cB
              (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm
                (Finsupp.single ⟨0⟩ 1)))))))
    (w : List ({m : ℕ // 0 < m} × ℤ))
    (hw :
      let split := (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm
      let L : {m : ℕ // 0 < m} × ℤ → StackFiniteLocallyFreeModule Q := fun r =>
        stackFiniteLocallyFree_tensor (stackLineNatPow P_line r.1.1)
          (stackFiniteLocallyFree_pullback q
            (torusCharacterLine split (Finsupp.single ⟨0⟩ (-r.2))))
      let cap := fun (r : {m : ℕ // 0 < m} × ℤ) (x : Σ t : ℤ, rationalChowGroup M.X t) =>
        let Mr := stackFiniteLocallyFree_pullback g (L r)
        letI := etaleModuleHasRank_one_isInvertible _
          (stackFiniteLocallyFree_toEtale_hasRank hM.1 Mr 1
            (stackFiniteLocallyFree_pullback_rank g (L r) 1
              (stackFiniteLocallyFree_tensor_rank_one _ _ 1
                (stackLineNatPow_rank_one P_line hP_rank r.1.1)
                (stackFiniteLocallyFree_pullback_rank q _ 1
                  (torusCharacterLine_rank (k := ℂ) (r := 1) (Finsupp.single ⟨0⟩ (-r.2)))))))
        (⟨x.1 - 1, firstChernChowOperation M hM (stackFiniteLocallyFree_toEtale Mr) x.1 x.2⟩ :
          Σ t : ℤ, rationalChowGroup M.X t)
      ∀ p : Σ t : ℤ, rationalChowGroup M.X t, (w.foldr cap p).2 = 0) :
    let split := (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm
    let E_B : StackFiniteLocallyFreeModule (schemeStack B) :=
      stackFiniteLocallyFree_pullback cB (torusCharacterLine split (Finsupp.single ⟨0⟩ 1))
    let E_P : StackFiniteLocallyFreeModule
        (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map P_sch.hom))).X :=
      stackFiniteLocallyFree_pullback (schemeStackMap P_prod) E_B
    let N_M : SheafOfModules.{1} (structureSheaf M.X.toSchPseudofunctor) :=
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ev E_P)
    let ψ : ∀ t : ℤ, rationalChowGroup M.X t →ₗ[ℚ] rationalChowGroup M.X (t - 1) :=
      fun t => @firstChernChowOperation ℂ _ M hM
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g P_line)) iP t
    let Λ : ∀ t : ℤ, rationalChowGroup M.X t →ₗ[ℚ] rationalChowGroup M.X (t - 1) :=
      fun t => @firstChernChowOperation ℂ _ M hM N_M iN t
    let stepOp : ({m : ℕ // 0 < m} × ℤ) → (Σ t : ℤ, rationalChowGroup M.X t) →
        (Σ t : ℤ, rationalChowGroup M.X t) :=
      fun r p => ⟨p.1 - 1, (r.1.1 : ℚ) • ψ p.1 p.2 - (r.2 : ℚ) • Λ p.1 p.2⟩
    ∀ p : Σ t : ℤ, rationalChowGroup M.X t, (w.foldr stepOp p).2 = 0 := by
  intro split E_B E_P N_M ψ Λ stepOp p
  have hE_B_rank : ∀ (x : (schemeStack B).toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E_B.pullback x).rank t = 1 :=
    stackFiniteLocallyFree_pullback_rank cB _ 1
      (torusCharacterLine_rank (k := ℂ) (r := 1) (Finsupp.single ⟨0⟩ 1))
  let L : {m : ℕ // 0 < m} × ℤ → StackFiniteLocallyFreeModule Q := fun r =>
    stackFiniteLocallyFree_tensor (stackLineNatPow P_line r.1.1)
      (stackFiniteLocallyFree_pullback q
        (torusCharacterLine split (Finsupp.single ⟨0⟩ (-r.2))))
  have hcap_eq : ∀ (r : {m : ℕ // 0 < m} × ℤ) (y : Σ t : ℤ, rationalChowGroup M.X t),
      let Mr := stackFiniteLocallyFree_pullback g (L r)
      letI := etaleModuleHasRank_one_isInvertible _
        (stackFiniteLocallyFree_toEtale_hasRank hM.1 Mr 1
          (stackFiniteLocallyFree_pullback_rank g (L r) 1
            (stackFiniteLocallyFree_tensor_rank_one _ _ 1
              (stackLineNatPow_rank_one P_line hP_rank r.1.1)
              (stackFiniteLocallyFree_pullback_rank q _ 1
                (torusCharacterLine_rank (k := ℂ) (r := 1) (Finsupp.single ⟨0⟩ (-r.2)))))))
      (⟨y.1 - 1, firstChernChowOperation M hM (stackFiniteLocallyFree_toEtale Mr) y.1 y.2⟩ :
        Σ t : ℤ, rationalChowGroup M.X t) = stepOp r y := by
    intro r y
    let Mr := stackFiniteLocallyFree_pullback g (L r)
    have iMr : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale Mr) :=
      etaleModuleHasRank_one_isInvertible _
        (stackFiniteLocallyFree_toEtale_hasRank hM.1 Mr 1
          (stackFiniteLocallyFree_pullback_rank g (L r) 1
            (stackFiniteLocallyFree_tensor_rank_one _ _ 1
              (stackLineNatPow_rank_one P_line hP_rank r.1.1)
              (stackFiniteLocallyFree_pullback_rank q _ 1
                (torusCharacterLine_rank (k := ℂ) (r := 1) (Finsupp.single ⟨0⟩ (-r.2)))))))
    refine Sigma.ext rfl (heq_of_eq ?_)
    let A1 := stackFiniteLocallyFree_pullback g (stackLineNatPow P_line r.1.1)
    let A2 := stackFiniteLocallyFree_pullback g
      (stackFiniteLocallyFree_pullback q
        (torusCharacterLine split (Finsupp.single ⟨0⟩ (-r.2))))
    have hA1_rank : ∀ x t, (A1.pullback x).rank t = 1 :=
      stackFiniteLocallyFree_pullback_rank g _ 1 (stackLineNatPow_rank_one P_line hP_rank r.1.1)
    have hA2_rank : ∀ x t, (A2.pullback x).rank t = 1 :=
      stackFiniteLocallyFree_pullback_rank g _ 1
        (stackFiniteLocallyFree_pullback_rank q _ 1
          (torusCharacterLine_rank (k := ℂ) (r := 1) (Finsupp.single ⟨0⟩ (-r.2))))
    have iA1 := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hM.1 A1 1 hA1_rank)
    have iA2 := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hM.1 A2 1 hA2_rank)
    obtain ⟨ePT⟩ := stackFiniteLocallyFree_pullback_tensor_carrierIso g
      (stackLineNatPow P_line r.1.1)
      (stackFiniteLocallyFree_pullback q
        (torusCharacterLine split (Finsupp.single ⟨0⟩ (-r.2))))
    obtain ⟨eEt⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso ePT
    obtain ⟨eTen⟩ := stackFiniteLocallyFree_toEtale_tensor hM.1 A1 A2
    let toComm := SheafOfModules.restrictScalars.{1} (structureSheafComparison M.X).hom
    let fromComm := SheafOfModules.restrictScalars.{1} (structureSheafComparison M.X).inv
    have : TauCeti.SheafOfModules.IsInvertible
        (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))
        (toComm.obj (stackFiniteLocallyFree_toEtale A1)) :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison M.X).hom _ (hM := iA1)
    have : TauCeti.SheafOfModules.IsInvertible
        (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))
        (toComm.obj (stackFiniteLocallyFree_toEtale A2)) :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison M.X).hom _ (hM := iA2)
    have hTen : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor)
        (fromComm.obj (TauCeti.SheafOfModules.tensorProduct
          (structureSheafCommRing M.X.toSchPseudofunctor)
          (toComm.obj (stackFiniteLocallyFree_toEtale A1))
          (toComm.obj (stackFiniteLocallyFree_toEtale A2)))) :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison M.X).inv _
        (hM := TauCeti.SheafOfModules.IsInvertible.tensorProduct
          (R := structureSheafCommRing M.X.toSchPseudofunctor)
          (M := toComm.obj (stackFiniteLocallyFree_toEtale A1))
          (N := toComm.obj (stackFiniteLocallyFree_toEtale A2)))
    rw [LinearMap.congr_fun (@firstChernChowOperation_iso ℂ _ M hM _ _ iMr hTen (eEt ≪≫ eTen) y.1) y.2]
    have hadd := @firstChernChowOperation_tensor_additivity ℂ _ M hM
      (stackFiniteLocallyFree_toEtale A1) (stackFiniteLocallyFree_toEtale A2) iA1 iA2 y.1
    rw [LinearMap.congr_fun hadd y.2, LinearMap.add_apply]
    have hterm1 : @firstChernChowOperation ℂ _ M hM (stackFiniteLocallyFree_toEtale A1) iA1 y.1 y.2 =
        (r.1.1 : ℚ) • ψ y.1 y.2 :=
      @firstChernChowOperation_stackLineNatPow ℂ _ M hM Q g P_line hP_rank r.1.1 iP iA1 y.1 y.2
    obtain ⟨e2Iso⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso g q (bM.vcomp cB) σ
      (torusCharacterLine split (Finsupp.single ⟨0⟩ (-r.2)))
    let e2Iso' := e2Iso ≪≫ (stackFiniteLocallyFree_pullbackCompIso bM cB _).symm
    obtain ⟨e2Et⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso e2Iso'
    let χM (t : ℤ) := stackFiniteLocallyFree_pullback bM
      (stackFiniteLocallyFree_pullback cB (torusCharacterLine split (Finsupp.single ⟨0⟩ t)))
    have iχNeg := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hM.1 (χM (-r.2)) 1
        (stackFiniteLocallyFree_pullback_rank bM _ 1
          (stackFiniteLocallyFree_pullback_rank cB _ 1
            (torusCharacterLine_rank (k := ℂ) (r := 1) (Finsupp.single ⟨0⟩ (-r.2))))))
    have iχ1 := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hM.1 (χM 1) 1
        (stackFiniteLocallyFree_pullback_rank bM _ 1 hE_B_rank))
    obtain ⟨eBaseIso⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso
      ev (schemeStackMap P_prod) bM (eqToIso hev_base) E_B
    obtain ⟨eBaseEt⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso eBaseIso
    have hBaseEq : @firstChernChowOperation ℂ _ M hM (stackFiniteLocallyFree_toEtale (χM 1)) iχ1 y.1 y.2 =
        Λ y.1 y.2 :=
      (LinearMap.congr_fun
        (@firstChernChowOperation_iso ℂ _ M hM N_M (stackFiniteLocallyFree_toEtale (χM 1))
          iN iχ1 eBaseEt y.1) y.2).symm
    have hterm2 : @firstChernChowOperation ℂ _ M hM (stackFiniteLocallyFree_toEtale A2) iA2 y.1 y.2 =
        -((r.2 : ℚ) • Λ y.1 y.2) := by
      rw [LinearMap.congr_fun (@firstChernChowOperation_iso ℂ _ M hM _ _ iA2 iχNeg e2Et y.1) y.2]
      have hsc : @firstChernChowOperation ℂ _ M hM (stackFiniteLocallyFree_toEtale (χM (-r.2))) iχNeg y.1 y.2 =
          ((-r.2 : ℤ) : ℚ) • @firstChernChowOperation ℂ _ M hM (stackFiniteLocallyFree_toEtale (χM 1)) iχ1 y.1 y.2 :=
        @firstChernChowOperation_torusCharacterLine_pullback ℂ _ B cB M hM bM (-r.2) iχNeg iχ1 y.1 y.2
      rw [hsc, hBaseEq, Int.cast_neg, neg_smul]
    rw [hterm1, hterm2]
    exact (sub_eq_add_neg _ _).symm
  have hfeq : ∀ u : List ({m : ℕ // 0 < m} × ℤ), u.foldr stepOp p = u.foldr (fun r x =>
      let Mr := stackFiniteLocallyFree_pullback g (L r)
      letI := etaleModuleHasRank_one_isInvertible _
        (stackFiniteLocallyFree_toEtale_hasRank hM.1 Mr 1
          (stackFiniteLocallyFree_pullback_rank g (L r) 1
            (stackFiniteLocallyFree_tensor_rank_one _ _ 1
              (stackLineNatPow_rank_one P_line hP_rank r.1.1)
              (stackFiniteLocallyFree_pullback_rank q _ 1
                (torusCharacterLine_rank (k := ℂ) (r := 1) (Finsupp.single ⟨0⟩ (-r.2)))))))
      ⟨x.1 - 1, firstChernChowOperation M hM (stackFiniteLocallyFree_toEtale Mr) x.1 x.2⟩) p := by
    intro u
    induction u with
    | nil => rfl
    | cons r rest ih =>
      simp only [List.foldr_cons]
      rw [ih]
      exact (hcap_eq r _).symm
  rw [hfeq w]
  exact hw p

/-- Turning an annihilating word of commuting operators `ψ` and `Λ = c₁(ev^* E_P)` on a cycle
`baseCycle` into the homogeneous relation of Borel-lambda powers times `cohomologyInvTotal` of
the virtual Borel pushforwards of `ψ^[j] baseCycle`. -/
theorem IsGeometricStableMapBorelStage.stage_relation_from_word_fold
    (s dP : ℕ)
    [hHaus : T2Space (borelApproximation PUnit.{1} s)]
    [hCharts : ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit.{1} s)]
    [hComp : CompactSpace (borelApproximation PUnit.{1} s)]
    (o : TauCeti.HomologicalOrientation (borelApproximation PUnit.{1} s) (Fin (2 * s) → ℝ) (2 * s))
    (P_sch : Over S)
    [hInt : AlgebraicGeometry.IsIntegral P_sch.left]
    [hNoeth : IsLocallyNoetherian P_sch.left]
    [hProj : IsProjective P_sch.hom]
    [hFT : LocallyOfFiniteType P_sch.hom]
    [hPsmooth : SmoothOfRelativeDimension dP P_sch.hom]
    [hPt2 : T2Space (ComplexPoint P_sch)]
    [hPsc : SecondCountableTopology (ComplexPoint P_sch)]
    (hP : IsSeparatedDMFiniteType
      (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map P_sch.hom))))
    (E_P : StackFiniteLocallyFreeModule
      (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map P_sch.hom))).X)
    (hE_P_rank : ∀ (x : (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map P_sch.hom))).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E_P.pullback x).rank t = 1)
    [iE_P : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map P_sch.hom))).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale E_P)]
    (L_P : InvertibleSheaf P_sch.left)
    (eP_iso : (E_P.pullback ⟨P_sch.left, ⟨⟨𝟙 P_sch.left⟩⟩⟩).obj ≅ L_P.obj)
    (M : StackOver S) (hM : IsSeparatedDMFiniteType M)
    (ev : StackOver.Hom M
      (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map P_sch.hom))))
    (hev : IsProperMorphismDMStacks hM hP ev)
    [iN_M : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ev.left E_P))]
    (pTop : TopCat.of (ComplexPoint P_sch) ⟶ borelApproximation PUnit.{1} s)
    (hl :
      let lamB : (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
          (borelApproximation PUnit.{1} s) 2 : Type) :=
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} s)) 2).hom (weightOneChernClass s)
      complexIntegralClass (TopCat.of (ComplexPoint P_sch)) 2
        (algebraicLineBundleFirstChernClass P_sch dP L_P) =
        (TopCat.singularCohomologyMap pTop 2).hom lamB)
    (insProd : DirectSum ℕ (fun l => ↥(TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) (TopCat.of (ComplexPoint P_sch)) l)))
    (ψ : ∀ t : ℤ, rationalChowGroup M.X t →ₗ[ℚ] rationalChowGroup M.X (t - 1))
    (hcomm : ∀ (t : ℤ) (x : rationalChowGroup M.X t),
      ψ (t - 1) (firstChernChowOperation M hM
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ev.left E_P)) t x) =
      firstChernChowOperation M hM
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ev.left E_P)) (t - 1) (ψ t x))
    (w : List ({m : ℕ // 0 < m} × ℤ))
    (c : ℕ → ℚ)
    (hcExp : ∀ {M' : ℤ → Type 1} [∀ t, AddCommGroup (M' t)] [∀ t, Module ℚ (M' t)]
      (ψ' Λ' : ∀ t : ℤ, M' t →ₗ[ℚ] M' (t - 1))
      (_hcomm' : ∀ (t : ℤ) (x : M' t), ψ' (t - 1) (Λ' t x) = Λ' (t - 1) (ψ' t x))
      (t : ℤ) (x : M' t),
      let stepψ : (Σ t, M' t) → (Σ t, M' t) := fun p => ⟨p.1 - 1, ψ' p.1 p.2⟩
      let stepΛ : (Σ t, M' t) → (Σ t, M' t) := fun p => ⟨p.1 - 1, Λ' p.1 p.2⟩
      let stepOp : ({m : ℕ // 0 < m} × ℤ) → (Σ t, M' t) → (Σ t, M' t) :=
        fun r p => ⟨p.1 - 1, (r.1.1 : ℚ) • ψ' p.1 p.2 - (r.2 : ℚ) • Λ' p.1 p.2⟩
      (w.foldr stepOp ⟨t, x⟩).2 = 0 →
        ∑ j ∈ Finset.range (w.length + 1),
          c j • (DirectSum.of M' (stepΛ^[w.length - j] (stepψ^[j] ⟨t, x⟩)).1
            (stepΛ^[w.length - j] (stepψ^[j] ⟨t, x⟩)).2) = 0)
    (baseCycle : Σ t : ℤ, rationalChowGroup M.X t)
    (hfold_zero :
      let Λ : ∀ t : ℤ, rationalChowGroup M.X t →ₗ[ℚ] rationalChowGroup M.X (t - 1) :=
        fun t => firstChernChowOperation M hM
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ev.left E_P)) t
      let stepOp : ({m : ℕ // 0 < m} × ℤ) → (Σ t : ℤ, rationalChowGroup M.X t) →
          (Σ t : ℤ, rationalChowGroup M.X t) :=
        fun r p => ⟨p.1 - 1, (r.1.1 : ℚ) • ψ p.1 p.2 - (r.2 : ℚ) • Λ p.1 p.2⟩
      (w.foldr stepOp baseCycle).2 = 0) :
    letI : P_sch.left.Over S := ⟨P_sch.hom⟩
    letI : LocallyOfFiniteType (P_sch.left ↘ S) := hFT
    let stepψ : (Σ t : ℤ, rationalChowGroup M.X t) → (Σ t : ℤ, rationalChowGroup M.X t) :=
      fun p => ⟨p.1 - 1, ψ p.1 p.2⟩
    let Xtop := TopCat.of (ComplexPoint P_sch)
    let cl := fun t : ℕ =>
      (show TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup P_sch.left (t : ℤ)) →ₗ[ℚ]
          Homology ℚ Xtop (2 * t) from projectiveCycleClass P_sch (t : ℤ)).comp
        ((exists_addEquiv_chowGroup_schemeStack ℂ P_sch.left (t : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ)
    ∑ j ∈ Finset.range (w.length + 1), (c j : ℂ) •
      ((borelStageRestriction PUnit.{1} s (borelLambda PUnit.{1} ℂ)) ^ (w.length - j) *
        cohomologyInvTotal
          (if ht : 0 ≤ (stepψ^[j] baseCycle).1 then
            virtualBorelPushforward ℂ (2 * s) (2 * (stepψ^[j] baseCycle).1.toNat) o pTop
              (qToCHomology Xtop (2 * (stepψ^[j] baseCycle).1.toNat)
                (cl (stepψ^[j] baseCycle).1.toNat
                  (chowProperPushforward ℂ ((stepψ^[j] baseCycle).1.toNat : ℤ) hM hP ev hev
                    ((Int.toNat_of_nonneg ht).symm ▸ (stepψ^[j] baseCycle).2))))
              insProd
          else 0)) = 0 := by
  intro stepψ Xtop cl
  let Λ : ∀ t : ℤ, rationalChowGroup M.X t →ₗ[ℚ] rationalChowGroup M.X (t - 1) :=
    fun t => firstChernChowOperation M hM
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ev.left E_P)) t
  let stepΛ : (Σ t : ℤ, rationalChowGroup M.X t) → (Σ t : ℤ, rationalChowGroup M.X t) :=
    fun p => ⟨p.1 - 1, Λ p.1 p.2⟩
  let lamB : (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
      (borelApproximation PUnit.{1} s) 2 : Type) :=
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} s)) 2).hom (weightOneChernClass s)
  have hstepψ_deg : ∀ (m : ℕ) (p : Σ t : ℤ, rationalChowGroup M.X t),
      (stepψ^[m] p).1 = p.1 - m := by
    intro m
    induction m with
    | zero => intro p; simp
    | succ m ih =>
      intro p
      rw [Function.iterate_succ_apply']
      dsimp only [stepψ]
      rw [ih]
      push_cast; ring
  have hstepΛ_deg : ∀ (m : ℕ) (p : Σ t : ℤ, rationalChowGroup M.X t),
      (stepΛ^[m] p).1 = p.1 - m := by
    intro m
    induction m with
    | zero => intro p; simp
    | succ m ih =>
      intro p
      rw [Function.iterate_succ_apply']
      dsimp only [stepΛ]
      rw [ih]
      push_cast; ring
  by_cases hge : (w.length : ℤ) ≤ baseCycle.1
  · let m₀ : ℕ := (baseCycle.1 - w.length).toNat
    have hm₀ : (m₀ : ℤ) = baseCycle.1 - w.length := Int.toNat_of_nonneg (sub_nonneg.mpr hge)
    let xGrid : ℕ → ∀ i : ℕ, rationalChowGroup M.X ((m₀ + i : ℕ) : ℤ) := fun j i =>
      if hj : j ≤ w.length ∧ i ≤ w.length - j then
        let p := stepΛ^[w.length - j - i] (stepψ^[j] baseCycle)
        have hp : p.1 = ((m₀ + i : ℕ) : ℤ) := by
          dsimp only [p]
          rw [hstepΛ_deg, hstepψ_deg]
          clear * - hm₀ hj
          omega
        rationalChowReindex hp p.2
      else 0
    have hx_step : ∀ j ∈ Finset.range (w.length + 1), ∀ i < w.length - j,
        xGrid j i = rationalChowReindex
          (by push_cast; ring : ((m₀ + (i + 1) : ℕ) : ℤ) - 1 = ((m₀ + i : ℕ) : ℤ))
          (Λ _ (xGrid j (i + 1))) := by
      intro j hj i hi
      have hjle : j ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp only [xGrid]
      rw [dite_eq_left ⟨hjle, Nat.le_of_lt hi⟩, dite_eq_left ⟨hjle, Nat.succ_le_of_lt hi⟩]
      have hstep : w.length - j - i = (w.length - j - (i + 1)) + 1 := by clear * - hi; omega
      let p1 := stepΛ^[w.length - j - (i + 1)] (stepψ^[j] baseCycle)
      have hp1 : p1.1 = ((m₀ + (i + 1) : ℕ) : ℤ) := by
        dsimp only [p1]; rw [hstepΛ_deg, hstepψ_deg]; clear * - hm₀ hjle hi; omega
      have hcomp : ∀ (a b : ℤ) (hab : a = b) (h1 : a - 1 = ((m₀ + i : ℕ) : ℤ))
          (h2 : b - 1 = ((m₀ + i : ℕ) : ℤ)) (z : rationalChowGroup M.X a),
          rationalChowReindex h1 (Λ a z) =
            rationalChowReindex h2 (Λ b (rationalChowReindex hab z)) := by
        rintro a _ rfl h1 h2 z
        rw [rationalChowReindex_rfl]
      have hiter : ∀ (k1 k2 : ℕ) (hk : k1 = k2 + 1)
          (h1 : (stepΛ^[k1] (stepψ^[j] baseCycle)).1 = ((m₀ + i : ℕ) : ℤ))
          (h2 : (stepΛ^[k2] (stepψ^[j] baseCycle)).1 - 1 = ((m₀ + i : ℕ) : ℤ)),
          rationalChowReindex h1 (stepΛ^[k1] (stepψ^[j] baseCycle)).2 =
            rationalChowReindex h2 (Λ (stepΛ^[k2] (stepψ^[j] baseCycle)).1
              (stepΛ^[k2] (stepψ^[j] baseCycle)).2) := by
        rintro _ k2 rfl h1 h2
        have hstep2 : stepΛ^[k2 + 1] (stepψ^[j] baseCycle) =
            stepΛ (stepΛ^[k2] (stepψ^[j] baseCycle)) :=
          Function.iterate_succ_apply' stepΛ k2 (stepψ^[j] baseCycle)
        have haux2 : ∀ (q1 q2 : Σ t : ℤ, rationalChowGroup M.X t) (hq : q1 = q2)
            (ha : q1.1 = ((m₀ + i : ℕ) : ℤ)) (hb : q2.1 = ((m₀ + i : ℕ) : ℤ)),
            rationalChowReindex ha q1.2 = rationalChowReindex hb q2.2 := by
          rintro _ _ rfl ha hb
          rfl
        exact haux2 _ _ hstep2 h1 h2
      have hp1_sub : p1.1 - 1 = ((m₀ + i : ℕ) : ℤ) := by rw [hp1]; push_cast; ring
      exact (hiter _ _ hstep _ hp1_sub).trans
        (hcomp p1.1 _ hp1 hp1_sub (by push_cast; ring) p1.2)
    have hsum0 : ∑ j ∈ Finset.range (w.length + 1), c j • xGrid j 0 = 0 := by
      have hexp := hcExp ψ Λ hcomm baseCycle.1 baseCycle.2 hfold_zero
      have hev := congrArg (fun f : DirectSum ℤ (rationalChowGroup M.X) => f (m₀ : ℤ)) hexp
      rw [DFinsupp.finsetSum_apply, DirectSum.zero_apply] at hev
      rw [← hev]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [DirectSum.smul_apply]
      congr 1
      dsimp only [xGrid]
      rw [dite_eq_left ⟨hjle, Nat.zero_le _⟩]
      have hof : ∀ (t : ℤ) (y : rationalChowGroup M.X t) (ht : t = (m₀ : ℤ)),
          rationalChowReindex ht y = DirectSum.of (rationalChowGroup M.X) t y (m₀ : ℤ) := by
        intro t y ht
        subst ht
        rw [DirectSum.of_eq_same, rationalChowReindex_rfl]
      have hzero_sub : ∀ (k0 : ℕ) (hk0 : k0 = w.length - j)
          (hp : (stepΛ^[k0] (stepψ^[j] baseCycle)).1 = ((m₀ + 0 : ℕ) : ℤ)),
          rationalChowReindex hp (stepΛ^[k0] (stepψ^[j] baseCycle)).2 =
            DirectSum.of (rationalChowGroup M.X) (stepΛ^[w.length - j] (stepψ^[j] baseCycle)).1
              (stepΛ^[w.length - j] (stepψ^[j] baseCycle)).2 (m₀ : ℤ) := by
        rintro _ rfl hp
        exact hof _ _ (by simpa only [Nat.add_zero] using hp)
      exact hzero_sub (w.length - j - 0) (Nat.sub_zero _) _
    let push := fun k0 : ℕ => chowProperPushforward ℂ (k0 : ℤ) hM hP ev hev
    have hcap_step : ∀ j ∈ Finset.range (w.length + 1), ∀ i < w.length - j,
        cl (m₀ + i) (push (m₀ + i) (xGrid j i)) =
          rationalCapTwo Xtop (m₀ + i) (algebraicLineBundleFirstChernClass P_sch dP L_P)
            (cl (m₀ + (i + 1)) (push (m₀ + (i + 1)) (xGrid j (i + 1)))) := by
      intro j hj i hi
      dsimp only [push]
      rw [hx_step j hj i hi, chowProperPushforward_reindex]
      have hpp := (@firstChernChowOperation_pushforward_toEtale ℂ _ M _ hM hP ev
        hev E_P iE_P iN_M ((m₀ + (i + 1) : ℕ) : ℤ) (xGrid j (i + 1))).symm
      refine (congrArg (fun y => cl (m₀ + i) (rationalChowReindex (by push_cast; ring) y)) hpp).trans ?_
      exact @projectiveCycleClass_stack_firstChern P_sch hInt hNoeth hProj hFT dP (m₀ + i)
        hPsmooth hPt2 hPsc hP E_P hE_P_rank iE_P L_P eP_iso _
    have hcap_sum0 : ∑ j ∈ Finset.range (w.length + 1),
        c j • cl (m₀ + 0) (push (m₀ + 0) (xGrid j 0)) = 0 := by
      let G : rationalChowGroup M.X ((m₀ + 0 : ℕ) : ℤ) →+
          Homology ℚ Xtop (2 * (m₀ + 0)) :=
        { toFun := fun y => cl (m₀ + 0) (push (m₀ + 0) y)
          map_zero' := (congrArg (cl (m₀ + 0)) (push (m₀ + 0)).map_zero).trans
            (cl (m₀ + 0)).map_zero
          map_add' := fun u1 u2 => (congrArg (cl (m₀ + 0)) ((push (m₀ + 0)).map_add u1 u2)).trans
            ((cl (m₀ + 0)).map_add _ _) }
      have hG (t0 : ℚ) (y : rationalChowGroup M.X ((m₀ + 0 : ℕ) : ℤ)) :
          t0 • G y = G (t0 • y) :=
        ((congrArg (cl (m₀ + 0)) ((push (m₀ + 0)).map_smul t0 y)).trans
          ((cl (m₀ + 0)).map_smul t0 _)).symm
      exact (Finset.sum_congr rfl fun j _ => hG (c j) (xGrid j 0)).trans
        ((map_sum G _ _).symm.trans ((congrArg G hsum0).trans G.map_zero))
    have hrel := @virtualBorelPushforward_cap_relation Xtop (borelApproximation PUnit.{1} s)
      inferInstance hHaus (2 * s) hCharts hComp o pTop
      lamB (algebraicLineBundleFirstChernClass P_sch dP L_P) hl insProd m₀ ℕ
      (Finset.range (w.length + 1)) (fun j => w.length - j) c
      (fun j i => cl (m₀ + i) (push (m₀ + i) (xGrid j i))) hcap_step hcap_sum0
    have hrel' := congrArg cohomologyInvTotal hrel
    rw [map_sum, map_zero] at hrel'
    rw [← hrel']
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [map_smul, cohomologyInvTotal_iter_cupL_eq_pow_mul]
    apply congrArg ((c j : ℂ) • ·)
    apply congrArg ((borelStageRestriction PUnit.{1} s (borelLambda PUnit.{1} ℂ)) ^ (w.length - j) * ·)
    apply congrArg cohomologyInvTotal
    have hdeg_j : (stepψ^[j] baseCycle).1 = ((m₀ + (w.length - j) : ℕ) : ℤ) := by
      rw [hstepψ_deg]; clear * - hm₀ hjle; omega
    have hnn : 0 ≤ (stepψ^[j] baseCycle).1 := hdeg_j ▸ Int.natCast_nonneg _
    rw [dite_eq_left hnn]
    have htoNat : (stepψ^[j] baseCycle).1.toNat = m₀ + (w.length - j) := by
      rw [hdeg_j, Int.toNat_natCast]
    have hgrid_top : xGrid j (w.length - j) =
        rationalChowReindex hdeg_j (stepψ^[j] baseCycle).2 := by
      dsimp only [xGrid]
      rw [dite_eq_left ⟨hjle, le_rfl⟩]
      have hsub : w.length - j - (w.length - j) = 0 := Nat.sub_self _
      have haux : ∀ (k0 : ℕ) (hk0 : k0 = 0)
          (hp : (stepΛ^[k0] (stepψ^[j] baseCycle)).1 = ((m₀ + (w.length - j) : ℕ) : ℤ)),
          rationalChowReindex hp (stepΛ^[k0] (stepψ^[j] baseCycle)).2 =
            rationalChowReindex hdeg_j (stepψ^[j] baseCycle).2 := by
        rintro _ rfl hp
        rfl
      exact haux _ hsub _
    rw [hgrid_top]
    have hmatch : ∀ (t0 : ℕ) (ht0 : t0 = m₀ + (w.length - j))
        (h1 : (t0 : ℤ) = (stepψ^[j] baseCycle).1)
        (h2 : (stepψ^[j] baseCycle).1 = ((m₀ + (w.length - j) : ℕ) : ℤ)),
        virtualBorelPushforward ℂ (2 * s) (2 * t0) o pTop
          (qToCHomology Xtop (2 * t0) (cl t0
            (chowProperPushforward ℂ (t0 : ℤ) hM hP ev hev
              (h1.symm ▸ (stepψ^[j] baseCycle).2)))) insProd =
        virtualBorelPushforward ℂ (2 * s) (2 * (m₀ + (w.length - j))) o pTop
          (qToCHomology Xtop (2 * (m₀ + (w.length - j))) (cl (m₀ + (w.length - j))
            (chowProperPushforward ℂ ((m₀ + (w.length - j) : ℕ) : ℤ) hM hP ev hev
              (rationalChowReindex h2 (stepψ^[j] baseCycle).2)))) insProd := by
      rintro t0 rfl h1 h2
      have hcast_eq : ∀ (a1 : ℤ) (ha1 : ((m₀ + (w.length - j) : ℕ) : ℤ) = a1)
          (y : rationalChowGroup M.X a1),
          (ha1.symm ▸ y : rationalChowGroup M.X ((m₀ + (w.length - j) : ℕ) : ℤ)) =
            rationalChowReindex ha1.symm y := by
        rintro _ rfl y
        exact (rationalChowReindex_rfl y).symm
      exact congrArg (fun z =>
        virtualBorelPushforward ℂ (2 * s) (2 * (m₀ + (w.length - j))) o pTop
          (qToCHomology Xtop (2 * (m₀ + (w.length - j))) (cl (m₀ + (w.length - j))
            (chowProperPushforward ℂ ((m₀ + (w.length - j) : ℕ) : ℤ) hM hP ev hev z))) insProd)
        (hcast_eq _ h1 (stepψ^[j] baseCycle).2)
    exact hmatch _ htoNat (Int.toNat_of_nonneg hnn) hdeg_j
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hjle : j ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hnn : 0 ≤ (stepψ^[j] baseCycle).1
    · rw [dite_eq_left hnn, ← cohomologyInvTotal_iter_cupL_eq_pow_mul]
      have hlt : 2 * (stepψ^[j] baseCycle).1.toNat < 2 * (w.length - j) := by
        rw [hstepψ_deg] at hnn ⊢
        clear * - hge hjle hnn
        omega
      have hzero := @virtualBorelPushforward_iter_cupL_eq_zero_of_lt Xtop
        (borelApproximation PUnit.{1} s) inferInstance hHaus (2 * s)
        (2 * (stepψ^[j] baseCycle).1.toNat) (w.length - j) hlt hCharts hComp o pTop
        (qToCHomology Xtop (2 * (stepψ^[j] baseCycle).1.toNat)
          (cl (stepψ^[j] baseCycle).1.toNat
            (chowProperPushforward ℂ ((stepψ^[j] baseCycle).1.toNat : ℤ) hM hP ev hev
              ((Int.toNat_of_nonneg hnn).symm ▸ (stepψ^[j] baseCycle).2))))
        lamB insProd
      rw [hzero, map_zero, smul_zero]
    · rw [dite_eq_right hnn, map_zero, mul_zero, smul_zero]

end HodgeAtoms
