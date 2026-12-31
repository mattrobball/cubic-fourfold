module

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».stack_layer.first_chern_pullback_trivial
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.stack_finite_locally_free_to_etale_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.first_chern_chow_operation_unit_eq_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.tensor_additivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_dual_to_etale_of_carrier_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_marked_curve_chart.stable_locus
import HodgeAtoms.Nodes.«def».chow.torus_character_line.tensor_iso
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine.api
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.slot_lambda.api
import HodgeAtoms.Nodes.change.virtual_borel_pushforward_linear
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_cap_relation
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Limits MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

namespace Stack

universe u

/-- The first Chern operation of the pullback of the `m`-fold tensor power of a rank-one module
scales the first Chern operation of the pullback by `m`. -/
theorem firstChernChowOperation_stackLineNatPow {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    {Z : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y.X Z)
    (L : StackFiniteLocallyFreeModule Z)
    (hL : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base), (L.pullback x).rank t = 1)
    (m : ℕ)
    [iL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g L))]
    [iLm : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g (stackLineNatPow L m)))]
    (d : ℤ) (x : rationalChowGroup Y.X d) :
    firstChernChowOperation Y hY
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g (stackLineNatPow L m))) d x =
      (m : ℚ) • firstChernChowOperation Y hY
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g L)) d x := by
  have instInv : ∀ k : ℕ, TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g (stackLineNatPow L k))) :=
    fun k => etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 _ 1
        (stackFiniteLocallyFree_pullback_rank g _ 1 (stackLineNatPow_rank_one L hL k)))
  have hmain : ∀ k : ℕ,
      @firstChernChowOperation K _ Y hY
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g (stackLineNatPow L k)))
        (instInv k) d x =
      (k : ℚ) • firstChernChowOperation Y hY
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g L)) d x := by
    intro k
    induction k with
    | zero =>
      have h0 : stackLineNatPow L 0 = stackFiniteLocallyFree_unit Z := stackLineNatPow_zero L
      obtain ⟨eU⟩ := stackFiniteLocallyFree_pullback_iso_unit g (stackFiniteLocallyFree_unit Z)
        (Iso.refl _)
      obtain ⟨eUEt⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso
        (eqToIso (congrArg (fun W => (stackFiniteLocallyFree_pullback g W).carrier) h0) ≪≫ eU)
      obtain ⟨eUnit⟩ := stackFiniteLocallyFree_toEtale_unit_iso (Y := Y.X)
      have he : stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_pullback g (stackLineNatPow L 0)) ≅
          SheafOfModules.unit (structureSheaf Y.X.toSchPseudofunctor) := eUEt ≪≫ eUnit
      have hinv : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
          (SheafOfModules.unit (structureSheaf Y.X.toSchPseudofunctor)) :=
        TauCeti.SheafOfModules.IsInvertible.of_iso
          (M := stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_pullback g (stackLineNatPow L 0))) he
      rw [LinearMap.congr_fun (@firstChernChowOperation_iso K _ Y hY _ _ (instInv 0) hinv he d) x,
        firstChernChowOperation_unit_eq_zero Y hY d x, Nat.cast_zero, zero_smul]
    | succ k ih =>
      have iPrev := instInv k
      have hsucc : stackLineNatPow L (k + 1) =
          stackFiniteLocallyFree_tensor (stackLineNatPow L k) L :=
        stackLineNatPow_succ L k
      obtain ⟨ePT⟩ := stackFiniteLocallyFree_pullback_tensor_carrierIso g (stackLineNatPow L k) L
      obtain ⟨eEt⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso
        (eqToIso (congrArg (fun W => (stackFiniteLocallyFree_pullback g W).carrier) hsucc) ≪≫ ePT)
      obtain ⟨et⟩ := stackFiniteLocallyFree_toEtale_tensor hY.1
        (stackFiniteLocallyFree_pullback g (stackLineNatPow L k))
        (stackFiniteLocallyFree_pullback g L)
      let toComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom
      let fromComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv
      have : TauCeti.SheafOfModules.IsInvertible
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor))
          (toComm.obj (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_pullback g (stackLineNatPow L k)))) :=
        isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).hom _ (hM := iPrev)
      have : TauCeti.SheafOfModules.IsInvertible
          (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor))
          (toComm.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g L))) :=
        isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).hom _ (hM := iL)
      have hTen : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
          (fromComm.obj (TauCeti.SheafOfModules.tensorProduct
            (structureSheafCommRing Y.X.toSchPseudofunctor)
            (toComm.obj (stackFiniteLocallyFree_toEtale
              (stackFiniteLocallyFree_pullback g (stackLineNatPow L k))))
            (toComm.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g L))))) :=
        isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).inv _
          (hM := TauCeti.SheafOfModules.IsInvertible.tensorProduct
            (R := structureSheafCommRing Y.X.toSchPseudofunctor)
            (M := toComm.obj (stackFiniteLocallyFree_toEtale
              (stackFiniteLocallyFree_pullback g (stackLineNatPow L k))))
            (N := toComm.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g L))))
      have he := eEt ≪≫ et
      rw [LinearMap.congr_fun (@firstChernChowOperation_iso K _ Y hY _ _ (instInv (k + 1)) hTen he d) x]
      have hadd := @firstChernChowOperation_tensor_additivity K _ Y hY
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g (stackLineNatPow L k)))
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g L)) iPrev iL d
      rw [LinearMap.congr_fun hadd x, LinearMap.add_apply, ih, Nat.cast_succ, add_smul, one_smul]
  exact (LinearMap.congr_fun
    (@firstChernChowOperation_iso K _ Y hY _ _ iLm (instInv m) (Iso.refl _) d) x).trans (hmain m)

/-- For a morphism from a DM stack through a scheme stack into `BT`, the first Chern operation
of the weight-`a` character line is `a` times the first Chern operation of the weight-one line. -/
theorem firstChernChowOperation_torusCharacterLine_pullback {K : Type u} [Field K]
    (B : Scheme.{u})
    (c : StackInGroupoids.Hom (schemeStack B)
      (quotientStackOver (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin 1))).X
        (Over.mk (𝟙 (Spec (CommRingCat.of K))))).X)
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    (f : StackInGroupoids.Hom Y.X (schemeStack B)) (a : ℤ) :
    let split := (splitTorusOverSpecIso K (ULift.{u} (Fin 1))).symm
    let χ : ℤ → StackFiniteLocallyFreeModule Y.X := fun k =>
      stackFiniteLocallyFree_pullback f
        (stackFiniteLocallyFree_pullback c (torusCharacterLine split (Finsupp.single ⟨0⟩ k)))
    ∀ [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (χ a))]
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (χ 1))]
      (d : ℤ) (x : rationalChowGroup Y.X d),
      firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale (χ a)) d x =
        (a : ℚ) • firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale (χ 1)) d x := by
  intro split χ iA i1 d x
  let _ := splitTorus_isAffineHom (K := K) 1
  let _ := splitTorus_flat (K := K) 1
  let _ := splitTorus_locallyOfFinitePresentation (K := K) 1
  have hrank : ∀ k : ℤ, ∀ (z : Y.X.toSchPseudofunctor.CoGrothendieck) (t : z.base),
      ((χ k).pullback z).rank t = 1 := fun k =>
    stackFiniteLocallyFree_pullback_rank f _ 1
      (stackFiniteLocallyFree_pullback_rank c _ 1
        (torusCharacterLine_rank (k := K) (r := 1) (Finsupp.single ⟨0⟩ k)))
  have instInv : ∀ k : ℤ, TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Y.X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale (χ k)) :=
    fun k => etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 (χ k) 1 (hrank k))
  let op : ℤ → rationalChowGroup Y.X (d - 1) := fun k =>
    @firstChernChowOperation K _ Y hY (stackFiniteLocallyFree_toEtale (χ k)) (instInv k) d x
  have hadd : ∀ u v : ℤ, op (u + v) = op u + op v := by
    intro u v
    let iU := instInv u
    let iV := instInv v
    let iUV := instInv (u + v)
    obtain ⟨eSch⟩ := torusCharacterLine_scheme_tensor_carrierIso split
      (Finsupp.single ⟨0⟩ u) (Finsupp.single ⟨0⟩ v) c
    have eSch' : (stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback c (torusCharacterLine split (Finsupp.single ⟨0⟩ u)))
        (stackFiniteLocallyFree_pullback c (torusCharacterLine split (Finsupp.single ⟨0⟩ v)))).carrier ≅
        (stackFiniteLocallyFree_pullback c
          (torusCharacterLine split (Finsupp.single ⟨0⟩ (u + v)))).carrier := by
      simpa only [Finsupp.single_add] using eSch
    have ePull : (stackFiniteLocallyFree_pullback f (stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback c (torusCharacterLine split (Finsupp.single ⟨0⟩ u)))
        (stackFiniteLocallyFree_pullback c (torusCharacterLine split (Finsupp.single ⟨0⟩ v))))).carrier ≅
        (χ (u + v)).carrier :=
      stackFiniteLocallyFree_pullbackCarrierIso f eSch'
    obtain ⟨ePT⟩ := stackFiniteLocallyFree_pullback_tensor_carrierIso f
      (stackFiniteLocallyFree_pullback c (torusCharacterLine split (Finsupp.single ⟨0⟩ u)))
      (stackFiniteLocallyFree_pullback c (torusCharacterLine split (Finsupp.single ⟨0⟩ v)))
    obtain ⟨eEt⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso (ePull.symm ≪≫ ePT)
    obtain ⟨eTen⟩ := stackFiniteLocallyFree_toEtale_tensor hY.1 (χ u) (χ v)
    let toComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom
    let fromComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv
    have : TauCeti.SheafOfModules.IsInvertible
        (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor))
        (toComm.obj (stackFiniteLocallyFree_toEtale (χ u))) :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).hom _ (hM := iU)
    have : TauCeti.SheafOfModules.IsInvertible
        (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor))
        (toComm.obj (stackFiniteLocallyFree_toEtale (χ v))) :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).hom _ (hM := iV)
    have hTen : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
        (fromComm.obj (TauCeti.SheafOfModules.tensorProduct
          (structureSheafCommRing Y.X.toSchPseudofunctor)
          (toComm.obj (stackFiniteLocallyFree_toEtale (χ u)))
          (toComm.obj (stackFiniteLocallyFree_toEtale (χ v))))) :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).inv _
        (hM := TauCeti.SheafOfModules.IsInvertible.tensorProduct
          (R := structureSheafCommRing Y.X.toSchPseudofunctor)
          (M := toComm.obj (stackFiniteLocallyFree_toEtale (χ u)))
          (N := toComm.obj (stackFiniteLocallyFree_toEtale (χ v))))
    dsimp only [op]
    rw [LinearMap.congr_fun (@firstChernChowOperation_iso K _ Y hY _ _ iUV hTen (eEt ≪≫ eTen) d) x]
    have ht := @firstChernChowOperation_tensor_additivity K _ Y hY
      (stackFiniteLocallyFree_toEtale (χ u)) (stackFiniteLocallyFree_toEtale (χ v)) iU iV d
    exact LinearMap.congr_fun ht x
  have hzero : op 0 = 0 := by
    have h0 := hadd 0 0
    rw [add_zero] at h0
    have h1 := congrArg (· - op 0) h0
    simp only [sub_self, add_sub_cancel_right] at h1
    exact h1.symm
  have hneg : ∀ u : ℤ, op (-u) = -op u := by
    intro u
    have h0 : op u + op (-u) = 0 := by rw [← hadd, add_neg_cancel, hzero]
    exact eq_neg_of_add_eq_zero_right h0
  have hnat : ∀ n : ℕ, op (n : ℤ) = (n : ℚ) • op 1 := by
    intro n
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      rw [Nat.cast_succ, hadd, ih, Nat.cast_succ, add_smul, one_smul]
  have hint : op a = (a : ℚ) • op 1 := by
    cases a with
    | ofNat n => exact hnat n
    | negSucc n =>
      rw [Int.negSucc_eq, hneg, ← Nat.cast_succ, hnat (n + 1), Int.cast_neg, neg_smul,
        Int.cast_natCast]
  have heqA : firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale (χ a)) d x = op a :=
    LinearMap.congr_fun (@firstChernChowOperation_iso K _ Y hY _ _ iA (instInv a) (Iso.refl _) d) x
  have heq1 : firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale (χ 1)) d x = op 1 :=
    LinearMap.congr_fun (@firstChernChowOperation_iso K _ Y hY _ _ i1 (instInv 1) (Iso.refl _) d) x
  rw [heqA, heq1]
  exact hint

/-- Any quotient marked cotangent line has constant rank one everywhere. -/
theorem isStableMapQuotientMarkedLine_rank_one
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (i : Fin n)
    (L : StackFiniteLocallyFreeModule
      (stackActionQuotient (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)))
        (stableMapEquivariantChowStack Y T hT n β ρ).stack
        (stableMapEquivariantChowStack Y T hT n β ρ).action).X)
    (hL : IsStableMapQuotientMarkedLine Y T hT n β ρ i L)
    (x : (stackActionQuotient (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)))
      (stableMapEquivariantChowStack Y T hT n β ρ).stack
      (stableMapEquivariantChowStack Y T hT n β ρ).action).X.toSchPseudofunctor.CoGrothendieck)
    (t : x.base) :
    (L.pullback x).rank t = 1 := by
  obtain ⟨_, _, _, _, _, b, curveLine, _, _, _, hrep, ⟨e⟩⟩ :=
    (isStableMapQuotientMarkedLine_iff Y T hT n β ρ i L).mp hL
  obtain ⟨φ, -⟩ := stackFiniteLocallyFree_pullbackIso_of_carrier_iso e
  rw [FiniteLocallyFreeSheaf.rank_eq_of_iso ((ObjectProperty.ι _).mapIso (φ x))]
  exact stackFiniteLocallyFree_pullback_rank b curveLine 1 hrep.rank_eq_one x t

end Stack

/-- The `n`-fold fibre product over `B` of a smooth scheme of relative dimension `m` over `B`
is smooth of relative dimension `n * m` over `B`. -/
theorem smoothOfRelativeDimension_pi_over {B : Scheme.{u}} (Y : Over B) (m : ℕ)
    [SmoothOfRelativeDimension m Y.hom] (n : ℕ) :
    SmoothOfRelativeDimension (n * m) (∏ᶜ fun _ : Fin n => Y).hom := by
  induction n with
  | zero =>
    have hT : IsTerminal (∏ᶜ fun _ : Fin 0 => Y) :=
      IsTerminal.ofUniqueHom (fun Z => Pi.lift fun i => i.elim0)
        (fun Z f => Pi.hom_ext _ _ fun i => i.elim0)
    have : IsIso (∏ᶜ fun _ : Fin 0 => Y).hom := Stack.isIso_hom_of_isTerminal_over hT
    simpa only [Nat.zero_mul] using
      (inferInstance : SmoothOfRelativeDimension 0 (∏ᶜ fun _ : Fin 0 => Y).hom)
  | succ n ih =>
    let _ : SmoothOfRelativeDimension (n * m) (∏ᶜ fun _ : Fin n => Y).hom := ih
    let Pn := ∏ᶜ fun _ : Fin n => Y
    let Pn1 := ∏ᶜ fun _ : Fin (n + 1) => Y
    let Q := pullback Pn.hom Y.hom
    let proj : Pn1 ⟶ Pn := Pi.lift fun i : Fin n => Pi.π (fun _ : Fin (n + 1) => Y) i.castSucc
    let lastP : Pn1 ⟶ Y := Pi.π (fun _ : Fin (n + 1) => Y) (Fin.last n)
    let toQ : Pn1.left ⟶ Q :=
      pullback.lift proj.left lastP.left (by rw [proj.w, lastP.w])
    let fromQ_over : Over.mk (pullback.fst Pn.hom Y.hom ≫ Pn.hom) ⟶ Pn1 :=
      Pi.lift (Fin.lastCases
        (Over.homMk (pullback.snd Pn.hom Y.hom) (by simp [pullback.condition]))
        (fun i => Over.homMk (pullback.fst Pn.hom Y.hom ≫ (Pi.π (fun _ : Fin n => Y) i).left)
          (by rw [Category.assoc, (Pi.π (fun _ : Fin n => Y) i).w]; rfl)))
    have hfrom_last : fromQ_over.left ≫ lastP.left = pullback.snd Pn.hom Y.hom := by
      change (fromQ_over ≫ lastP).left = pullback.snd Pn.hom Y.hom
      dsimp only [fromQ_over, lastP]
      rw [Pi.lift_comp_π]
      simp
    have hfrom_cast : ∀ j : Fin n,
        fromQ_over.left ≫ (Pi.π (fun _ : Fin (n + 1) => Y) j.castSucc).left =
          pullback.fst Pn.hom Y.hom ≫ (Pi.π (fun _ : Fin n => Y) j).left := by
      intro j
      change (fromQ_over ≫ Pi.π (fun _ : Fin (n + 1) => Y) j.castSucc).left = _
      dsimp only [fromQ_over]
      rw [Pi.lift_comp_π]
      simp
    have hproj_cast : ∀ j : Fin n,
        proj.left ≫ (Pi.π (fun _ : Fin n => Y) j).left =
          (Pi.π (fun _ : Fin (n + 1) => Y) j.castSucc).left := by
      intro j
      change (proj ≫ Pi.π (fun _ : Fin n => Y) j).left = _
      dsimp only [proj]
      rw [Pi.lift_comp_π]
    let e : Pn1.left ≅ Q :=
      { hom := toQ
        inv := fromQ_over.left
        hom_inv_id := by
          have heq : Over.homMk (toQ ≫ fromQ_over.left)
              (by rw [Category.assoc, fromQ_over.w]; simp [toQ, proj.w]) = (𝟙 Pn1 : Pn1 ⟶ Pn1) := by
            apply Pi.hom_ext
            intro i
            refine Fin.lastCases ?_ ?_ i
            · apply Over.OverMorphism.ext
              change (toQ ≫ fromQ_over.left) ≫ lastP.left = 𝟙 Pn1.left ≫ lastP.left
              rw [Category.assoc, hfrom_last, Category.id_comp]
              exact pullback.lift_snd _ _ _
            · intro j
              apply Over.OverMorphism.ext
              change (toQ ≫ fromQ_over.left) ≫ (Pi.π (fun _ : Fin (n + 1) => Y) j.castSucc).left =
                𝟙 Pn1.left ≫ (Pi.π (fun _ : Fin (n + 1) => Y) j.castSucc).left
              rw [Category.assoc, hfrom_cast j, Category.id_comp, ← Category.assoc,
                pullback.lift_fst, hproj_cast j]
          exact congrArg Over.Hom.left heq
        inv_hom_id := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
            have h1 : Over.homMk (fromQ_over.left ≫ proj.left)
                (by rw [Category.assoc, proj.w, fromQ_over.w]) =
                Over.homMk (pullback.fst Pn.hom Y.hom) rfl := by
              apply Pi.hom_ext
              intro j
              apply Over.OverMorphism.ext
              change (fromQ_over.left ≫ proj.left) ≫ (Pi.π (fun _ : Fin n => Y) j).left =
                pullback.fst Pn.hom Y.hom ≫ (Pi.π (fun _ : Fin n => Y) j).left
              rw [Category.assoc, hproj_cast j, hfrom_cast j]
            exact congrArg Over.Hom.left h1
          · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
            exact hfrom_last }
    have hcomp : e.hom ≫ (pullback.fst Pn.hom Y.hom ≫ Pn.hom) = Pn1.hom := by
      simp [e, toQ, proj.w]
    have : IsIso e.hom := Iso.isIso_hom e
    have hsm : SmoothOfRelativeDimension (0 + (m + n * m))
        (e.hom ≫ (pullback.fst Pn.hom Y.hom ≫ Pn.hom)) := inferInstance
    rw [hcomp, show 0 + (m + n * m) = (n + 1) * m by ring] at hsm
    exact hsm

local notation "Hβ(" X ")" =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- Iterating multiplication by a degree-two base class more than half the homological degree
times annihilates any virtual Borel pushforward. -/
theorem virtualBorelPushforward_iter_cupL_eq_zero_of_lt
    {X : TopCat} {B : Type} [TopologicalSpace B] [T2Space B]
    (b v d : ℕ) (hvd : v < 2 * d)
    [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (o : TauCeti.HomologicalOrientation B (Fin b → ℝ) b) (p : X ⟶ TopCat.of B)
    (z : Homology ℂ X v) (l : Hβ(TopCat.of B) 2) (α : DirectSum ℕ (Hβ(X))) :
    (cohomologyFunTotal.comp (cupL l))^[d] (virtualBorelPushforward ℂ b v o p z α) = 0 := by
  have hiter : ∀ (k : ℕ) (β : DirectSum ℕ (Hβ(X))),
      (cohomologyFunTotal.comp (cupL l))^[k] (virtualBorelPushforward ℂ b v o p z β) =
        virtualBorelPushforward ℂ b v o p z ((cupIn p l)^[k] β) := by
    intro k
    induction k with
    | zero => intro β; rfl
    | succ k ih =>
      intro β
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      change cohomologyFunTotal (cupL l (virtualBorelPushforward ℂ b v o p z _)) = _
      rw [← virtualBorelPushforward_cup_degree_two b v o p z l _, cohomologyFunTotal_comp]
  rw [hiter d α]
  have hcup : ∀ (k i : ℕ) (x : Hβ(X) i),
      ∃ y : Hβ(X) (i + 2 * k), (cupIn p l)^[k] (DirectSum.of (Hβ(X)) i x) =
        DirectSum.of (Hβ(X)) (i + 2 * k) y := by
    intro k
    induction k with
    | zero => intro i x; exact ⟨x, rfl⟩
    | succ k ih =>
      intro i x
      obtain ⟨y, hy⟩ := ih i x
      rw [Function.iterate_succ_apply', hy, cupIn_of]
      have heq : i + 2 * k + 2 = i + 2 * (k + 1) := by omega
      exact ⟨heq ▸ _, by cases heq; rfl⟩
  have hcup_zero : ∀ k : ℕ, (cupIn p l)^[k] 0 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
  have hcup_add : ∀ (k : ℕ) (β δ : DirectSum ℕ (Hβ(X))),
      (cupIn p l)^[k] (β + δ) = (cupIn p l)^[k] β + (cupIn p l)^[k] δ := by
    intro k β δ
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_add]
  induction α using DirectSum.induction_on with
  | zero =>
    obtain ⟨L, hL⟩ := virtualBorelPushforward_linear ℂ b v o p z
    rw [hcup_zero d, ← hL, map_zero]
  | of i x =>
    obtain ⟨y, hy⟩ := hcup d i x
    rw [hy, virtualBorelPushforward_of,
      dite_eq_right (show ¬ (i + 2 * d ≤ v ∧ v - (i + 2 * d) ≤ b) by omega)]
  | add β δ hβ hδ =>
    rw [hcup_add d, virtualBorelPushforward_add, hβ, hδ, add_zero]

/-- On the Borel stage of a point, iterating `cohomologyFunTotal ∘ cupL lamB` corresponds under
`cohomologyInvTotal` to multiplying by powers of the restricted equivariant parameter. -/
theorem cohomologyInvTotal_iter_cupL_eq_pow_mul (s r : ℕ)
    (y : DirectSum ℕ (fun j => ↥(Cohomology ℂ (borelApproximation PUnit.{1} s) j))) :
    let lamB : Hβ(borelApproximation PUnit.{1} s) 2 :=
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} s)) 2).hom (weightOneChernClass s)
    cohomologyInvTotal ((cohomologyFunTotal.comp (cupL lamB))^[r] y) =
      (borelStageRestriction PUnit.{1} s (borelLambda PUnit.{1} ℂ)) ^ r *
        cohomologyInvTotal y := by
  intro lamB
  have hone : ∀ w : DirectSum ℕ (fun j => ↥(Cohomology ℂ (borelApproximation PUnit.{1} s) j)),
      cupL lamB w = borelStageRestriction PUnit.{1} s (borelLambda PUnit.{1} ℂ) *
        cohomologyInvTotal w := by
    intro w
    rw [borelStageRestriction_borelLambda PUnit.{1} s]
    induction w using DirectSum.induction_on with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, mul_add, hu, hv]
    | of q u =>
      rw [cupL_of, cohomologyInvTotal_of]
      have hcomm :
          DirectSum.of (borelStageFamily PUnit.{1} s) 2 lamB *
            DirectSum.of (borelStageFamily PUnit.{1} s) q
              (cohomologyModelInvFun ℂ (borelApproximation PUnit.{1} s) q u) =
          DirectSum.of (borelStageFamily PUnit.{1} s) q
            (cohomologyModelInvFun ℂ (borelApproximation PUnit.{1} s) q u) *
          DirectSum.of (borelStageFamily PUnit.{1} s) 2 lamB :=
        (ordinaryCohomologyRing_commute_of_even
          (borelApproximation PUnit.{1} s) ⟨1, rfl⟩ lamB
          (DirectSum.of (borelStageFamily PUnit.{1} s) q
            (cohomologyModelInvFun ℂ (borelApproximation PUnit.{1} s) q u))).eq.symm
      change DirectSum.of (borelStageFamily PUnit.{1} s) (q + 2) _ =
        DirectSum.of (borelStageFamily PUnit.{1} s) 2 lamB *
          DirectSum.of (borelStageFamily PUnit.{1} s) q
            (cohomologyModelInvFun ℂ (borelApproximation PUnit.{1} s) q u)
      rw [hcomm]
      exact ((singularCohomologyCupAlgebra (borelApproximation PUnit.{1} s) ℂ).1 q 2
        (cohomologyModelInvFun ℂ (borelApproximation PUnit.{1} s) q u) lamB).symm
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', LinearMap.comp_apply, cohomologyInvTotal_comp, hone, ih,
      pow_succ', mul_assoc]

end HodgeAtoms
