module

public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.quotient_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.uniform_chern
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.unique
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.tensor_additivity

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open CartesianMonoidalCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

namespace Stack

universe u

/-- If two rank-one locally free modules on a stack `Z` induce the same first Chern Chow
operation after pullback along `g : Y.X ⟶ Z`, then so do `(P^m) ⊗ C` and `(P₀^m) ⊗ C` for any
natural power `m` and any rank-one module `C` on `Z`. -/
theorem firstChernChowOperation_stackLineNatPow_tensor_eq {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    {Z : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y.X Z)
    (P P₀ C : StackFiniteLocallyFreeModule Z)
    (hP : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (t : z.base), (P.pullback z).rank t = 1)
    (hP₀ : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (t : z.base), (P₀.pullback z).rank t = 1)
    (hC : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (t : z.base), (C.pullback z).rank t = 1)
    (m : ℕ) (d : ℤ) (x : rationalChowGroup Y.X d)
    [iP : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g P))]
    [iP₀ : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g P₀))]
    [iPC : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g
        (stackFiniteLocallyFree_tensor (stackLineNatPow P m) C)))]
    [iP₀C : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g
        (stackFiniteLocallyFree_tensor (stackLineNatPow P₀ m) C)))]
    (hPeq : firstChernChowOperation Y hY
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g P)) d =
      firstChernChowOperation Y hY
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g P₀)) d) :
    firstChernChowOperation Y hY
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g
        (stackFiniteLocallyFree_tensor (stackLineNatPow P m) C))) d x =
    firstChernChowOperation Y hY
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g
        (stackFiniteLocallyFree_tensor (stackLineNatPow P₀ m) C))) d x := by
  let toComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom
  let fromComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv
  have hTensorAdd : ∀ (A B : StackFiniteLocallyFreeModule Z)
      [iAB : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g
          (stackFiniteLocallyFree_tensor A B)))]
      [iA : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g A))]
      [iB : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g B))],
      @firstChernChowOperation K _ Y hY
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g
          (stackFiniteLocallyFree_tensor A B))) iAB d x =
      @firstChernChowOperation K _ Y hY
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g A)) iA d x +
      @firstChernChowOperation K _ Y hY
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g B)) iB d x := by
    intro A B iAB iA iB
    obtain ⟨ePT⟩ := stackFiniteLocallyFree_pullback_tensor_carrierIso g A B
    obtain ⟨eEt⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso ePT
    obtain ⟨eTen⟩ := stackFiniteLocallyFree_toEtale_tensor hY.1
      (stackFiniteLocallyFree_pullback g A) (stackFiniteLocallyFree_pullback g B)
    have : TauCeti.SheafOfModules.IsInvertible
        (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor))
        (toComm.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g A))) :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).hom _ (hM := iA)
    have : TauCeti.SheafOfModules.IsInvertible
        (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor))
        (toComm.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g B))) :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).hom _ (hM := iB)
    have hTen : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
        (fromComm.obj (TauCeti.SheafOfModules.tensorProduct
          (structureSheafCommRing Y.X.toSchPseudofunctor)
          (toComm.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g A)))
          (toComm.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g B))))) :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).inv _
        (hM := TauCeti.SheafOfModules.IsInvertible.tensorProduct
          (R := structureSheafCommRing Y.X.toSchPseudofunctor)
          (M := toComm.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g A)))
          (N := toComm.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g B))))
    rw [LinearMap.congr_fun (@firstChernChowOperation_iso K _ Y hY _ _ iAB hTen (eEt ≪≫ eTen) d) x]
    exact LinearMap.congr_fun
      (@firstChernChowOperation_tensor_additivity K _ Y hY
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g A))
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g B)) iA iB d) x
  have iPm := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hY.1 _ 1
      (stackFiniteLocallyFree_pullback_rank g _ 1 (stackLineNatPow_rank_one P hP m)))
  have iP₀m := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hY.1 _ 1
      (stackFiniteLocallyFree_pullback_rank g _ 1 (stackLineNatPow_rank_one P₀ hP₀ m)))
  have iC := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hY.1 _ 1
      (stackFiniteLocallyFree_pullback_rank g C 1 hC))
  have h1 := @hTensorAdd (stackLineNatPow P m) C iPC iPm iC
  have h2 := @hTensorAdd (stackLineNatPow P₀ m) C iP₀C iP₀m iC
  have h3 : @firstChernChowOperation K _ Y hY
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g (stackLineNatPow P m)))
      iPm d x =
    @firstChernChowOperation K _ Y hY
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g (stackLineNatPow P₀ m)))
      iP₀m d x := by
    rw [@firstChernChowOperation_stackLineNatPow K _ Y hY Z g P hP m iP iPm d x,
        @firstChernChowOperation_stackLineNatPow K _ Y hY Z g P₀ hP₀ m iP₀ iP₀m d x,
        LinearMap.congr_fun hPeq x]
  exact h1.trans ((congrArg (· + _) h3).trans h2.symm)

/-- Replacing a rank-one module `P₀` by an isomorphic rank-one module `P` preserves vanishing
of any iterated first Chern Chow operation word built from `P^m ⊗ C(a)`. -/
theorem foldr_firstChern_stackLineNatPow_tensor_eq_zero {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    {Z : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y.X Z)
    (P P₀ : StackFiniteLocallyFreeModule Z) (C : ℤ → StackFiniteLocallyFreeModule Z)
    (hP : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (t : z.base), (P.pullback z).rank t = 1)
    (hP₀ : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (t : z.base), (P₀.pullback z).rank t = 1)
    (hC : ∀ a (z : Z.toSchPseudofunctor.CoGrothendieck) (t : z.base), ((C a).pullback z).rank t = 1)
    (eP : P.carrier ≅ P₀.carrier)
    (w : List ({m : ℕ // 0 < m} × ℤ))
    (x : Σ m : ℤ, rationalChowGroup Y.X m)
    (hzero :
      let L₀ : {m : ℕ // 0 < m} × ℤ → StackFiniteLocallyFreeModule Z := fun r =>
        stackFiniteLocallyFree_tensor (stackLineNatPow P₀ r.1.1) (C r.2)
      let cap₀ := fun (r : {m : ℕ // 0 < m} × ℤ) (y : Σ m : ℤ, rationalChowGroup Y.X m) =>
        let M₀ := stackFiniteLocallyFree_pullback g (L₀ r)
        letI := etaleModuleHasRank_one_isInvertible _
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 M₀ 1
            (stackFiniteLocallyFree_pullback_rank g (L₀ r) 1
              (stackFiniteLocallyFree_tensor_rank_one _ _ 1
                (stackLineNatPow_rank_one P₀ hP₀ r.1.1) (hC r.2))))
        (⟨y.1 - 1, firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale M₀) y.1 y.2⟩ :
          Σ m : ℤ, rationalChowGroup Y.X m)
      (w.foldr cap₀ x).2 = 0) :
    let L : {m : ℕ // 0 < m} × ℤ → StackFiniteLocallyFreeModule Z := fun r =>
      stackFiniteLocallyFree_tensor (stackLineNatPow P r.1.1) (C r.2)
    let cap := fun (r : {m : ℕ // 0 < m} × ℤ) (y : Σ m : ℤ, rationalChowGroup Y.X m) =>
      let M := stackFiniteLocallyFree_pullback g (L r)
      letI := etaleModuleHasRank_one_isInvertible _
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 M 1
          (stackFiniteLocallyFree_pullback_rank g (L r) 1
            (stackFiniteLocallyFree_tensor_rank_one _ _ 1
              (stackLineNatPow_rank_one P hP r.1.1) (hC r.2))))
      (⟨y.1 - 1, firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale M) y.1 y.2⟩ :
        Σ m : ℤ, rationalChowGroup Y.X m)
    (w.foldr cap x).2 = 0 := by
  intro L cap
  let L₀ : {m : ℕ // 0 < m} × ℤ → StackFiniteLocallyFreeModule Z := fun r =>
    stackFiniteLocallyFree_tensor (stackLineNatPow P₀ r.1.1) (C r.2)
  let cap₀ := fun (r : {m : ℕ // 0 < m} × ℤ) (y : Σ m : ℤ, rationalChowGroup Y.X m) =>
    let M₀ := stackFiniteLocallyFree_pullback g (L₀ r)
    letI := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 M₀ 1
        (stackFiniteLocallyFree_pullback_rank g (L₀ r) 1
          (stackFiniteLocallyFree_tensor_rank_one _ _ 1
            (stackLineNatPow_rank_one P₀ hP₀ r.1.1) (hC r.2))))
    (⟨y.1 - 1, firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale M₀) y.1 y.2⟩ :
      Σ m : ℤ, rationalChowGroup Y.X m)
  obtain ⟨eEt⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso
    (stackFiniteLocallyFree_pullbackCarrierIso g eP)
  have iP1 := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hY.1 _ 1 (stackFiniteLocallyFree_pullback_rank g P 1 hP))
  have iP2 := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hY.1 _ 1 (stackFiniteLocallyFree_pullback_rank g P₀ 1 hP₀))
  have hcap : cap = cap₀ := by
    funext r y
    refine Sigma.ext rfl (heq_of_eq ?_)
    have iL1 := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 (stackFiniteLocallyFree_pullback g (L r)) 1
        (stackFiniteLocallyFree_pullback_rank g (L r) 1
          (stackFiniteLocallyFree_tensor_rank_one _ _ 1
            (stackLineNatPow_rank_one P hP r.1.1) (hC r.2))))
    have iL2 := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 (stackFiniteLocallyFree_pullback g (L₀ r)) 1
        (stackFiniteLocallyFree_pullback_rank g (L₀ r) 1
          (stackFiniteLocallyFree_tensor_rank_one _ _ 1
            (stackLineNatPow_rank_one P₀ hP₀ r.1.1) (hC r.2))))
    have hmarkEq : @firstChernChowOperation K _ Y hY
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g P)) iP1 y.1 =
      @firstChernChowOperation K _ Y hY
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g P₀)) iP2 y.1 :=
      @firstChernChowOperation_iso K _ Y hY _ _ iP1 iP2 eEt y.1
    exact @firstChernChowOperation_stackLineNatPow_tensor_eq K _ Y hY Z g P P₀ (C r.2)
      hP hP₀ (hC r.2) r.1.1 y.1 y.2 iP1 iP2 iL1 iL2 hmarkEq
  rw [hcap]
  exact hzero

end Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Given generic trivialization on integral closed subtests of mixed cotangent and character
lines `P^m ⊗ χ^{-a}` over the torus quotient of `n`-marked stable maps of class `β`, there is a
single finite word in these mixed lines whose iterated first Chern operation kills every rational
Chow group of every DM finite-type test over the quotient, for every realization `P` of the last
marked cotangent line. -/
theorem exists_stage_chern_word_of_generic_lines
    (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over]
    (n : ℕ) (hn : 0 < n)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let hT : IsSplitTorusOver T :=
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let split := (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm
    let X₀ := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let Q := (stackActionQuotient T X₀.stack X₀.action).X
    let q := stackActionQuotientForget T X₀.stack X₀.action
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Q) :=
      dmFiniteTypeProperStacks.pointsTopology Q
    (∀ (P : StackFiniteLocallyFreeModule Q),
      IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T)
        ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ P →
      let L : {m : ℕ // 0 < m} × ℤ → StackFiniteLocallyFreeModule Q := fun r =>
        stackFiniteLocallyFree_tensor (stackLineNatPow P r.1.1)
          (stackFiniteLocallyFree_pullback q.left
            (torusCharacterLine split (Finsupp.single ⟨0⟩ (-r.2))))
      ∀ C : Set (dmFiniteTypeProperStacks.points Q), IsClosed C → IsIrreducible C →
        ∃ (Z : Set (dmFiniteTypeProperStacks.points Q)) (r : {m : ℕ // 0 < m} × ℤ),
          IsClosed Z ∧ Z ⊂ C ∧
          ∀ (X : StackOver S) (g : StackInGroupoids.Hom X.X Q),
            Set.range (stackPointsMap g) ⊆ C \ Z →
            ∀ W : IntegralSubstack.IntegralClosedSubstack X,
              Nonempty ((stackFiniteLocallyFree_pullback (W.W.inclusionOver X).left
                (stackFiniteLocallyFree_pullback g (L r))).carrier ≅
                (stackFiniteLocallyFree_unit (W.W.toStackOver X).X).carrier)) →
    ∃ w : List ({m : ℕ // 0 < m} × ℤ),
      ∀ (P : StackFiniteLocallyFreeModule Q)
        (hPL : IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T)
          ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ P),
        let L : {m : ℕ // 0 < m} × ℤ → StackFiniteLocallyFreeModule Q := fun r =>
          stackFiniteLocallyFree_tensor (stackLineNatPow P r.1.1)
            (stackFiniteLocallyFree_pullback q.left
              (torusCharacterLine split (Finsupp.single ⟨0⟩ (-r.2))))
        let cap := fun (X : StackOver S) (hX : IsSeparatedDMFiniteType X)
            (g : StackInGroupoids.Hom X.X Q) (r : {m : ℕ // 0 < m} × ℤ)
            (x : Σ m : ℤ, rationalChowGroup X.X m) =>
          let M := stackFiniteLocallyFree_pullback g (L r)
          letI := etaleModuleHasRank_one_isInvertible _
            (stackFiniteLocallyFree_toEtale_hasRank hX.1 M 1
              (stackFiniteLocallyFree_pullback_rank g (L r) 1
                (stackFiniteLocallyFree_tensor_rank_one _ _ 1
                  (stackLineNatPow_rank_one P
                    (isStableMapQuotientMarkedLine_rank_one Y T hT n β (𝟙 T) _ P hPL) r.1.1)
                  (stackFiniteLocallyFree_pullback_rank q.left _ 1
                    (torusCharacterLine_rank (k := ℂ) (r := 1) (Finsupp.single ⟨0⟩ (-r.2)))))))
          (⟨x.1 - 1, firstChernChowOperation X hX (stackFiniteLocallyFree_toEtale M) x.1 x.2⟩ :
            Σ m : ℤ, rationalChowGroup X.X m)
        ∀ (X : StackOver S) (hX : IsSeparatedDMFiniteType X)
          (g : StackInGroupoids.Hom X.X Q) (x : Σ m : ℤ, rationalChowGroup X.X m),
          (w.foldr (cap X hX g) x).2 = 0 := by
  intro hT split X₀ Q q hgen
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Q) :=
    dmFiniteTypeProperStacks.pointsTopology Q
  let _ := splitTorus_isAffineHom (K := ℂ) 1
  let _ := splitTorus_flat (K := ℂ) 1
  let _ := splitTorus_locallyOfFinitePresentation (K := ℂ) 1
  let _ := splitTorus_smooth (k := ℂ) 1
  by_cases hEx : ∃ P : StackFiniteLocallyFreeModule Q,
      IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T)
        ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ P
  · obtain ⟨P₀, hP₀⟩ := hEx
    have hnoeth : TopologicalSpace.NoetherianSpace (dmFiniteTypeProperStacks.points Q) :=
      stackActionQuotient_points_noetherian T X₀.stack X₀.action X₀.isDM.1 X₀.isDM.2.2
    have hP₀rk : ∀ (z : Q.toSchPseudofunctor.CoGrothendieck) (t : z.base),
        (P₀.pullback z).rank t = 1 :=
      isStableMapQuotientMarkedLine_rank_one Y T hT n β (𝟙 T) _ P₀ hP₀
    let C : ℤ → StackFiniteLocallyFreeModule Q := fun a =>
      stackFiniteLocallyFree_pullback q.left
        (torusCharacterLine split (Finsupp.single ⟨0⟩ (-a)))
    have hCrk : ∀ a (z : Q.toSchPseudofunctor.CoGrothendieck) (t : z.base),
        ((C a).pullback z).rank t = 1 := fun a =>
      stackFiniteLocallyFree_pullback_rank q.left _ 1
        (torusCharacterLine_rank (k := ℂ) (r := 1) (Finsupp.single ⟨0⟩ (-a)))
    let L₀ : {m : ℕ // 0 < m} × ℤ → StackFiniteLocallyFreeModule Q := fun r =>
      stackFiniteLocallyFree_tensor (stackLineNatPow P₀ r.1.1) (C r.2)
    have hL₀_rank : ∀ r (x : Q.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((L₀ r).pullback x).rank t = 1 := fun r =>
      stackFiniteLocallyFree_tensor_rank_one _ _ 1
        (stackLineNatPow_rank_one P₀ hP₀rk r.1.1) (hCrk r.2)
    obtain ⟨w, hw⟩ := exists_uniform_chern_word ℂ Q L₀ hL₀_rank hnoeth (hgen P₀ hP₀)
    refine ⟨w, ?_⟩
    intro P hPL L cap X hX g x
    obtain ⟨eP⟩ := isStableMapQuotientMarkedLine_unique Y T hT n β (𝟙 T)
      ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ hPL hP₀
    exact foldr_firstChern_stackLineNatPow_tensor_eq_zero X hX g P P₀ C
      (isStableMapQuotientMarkedLine_rank_one Y T hT n β (𝟙 T) _ P hPL) hP₀rk hCrk
      eP w x (hw X hX g x)
  · exact ⟨[], fun P hPL => (hEx ⟨P, hPL⟩).elim⟩

end HodgeAtoms
