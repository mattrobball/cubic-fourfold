module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cleared_fiber.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.capped_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_ratio
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.descendant_word.geometric.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_line.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.single_cycle.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.cycle_dimension.api
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.Concepts.borel_stage_unfold.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional.capped.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas
public noncomputable section
open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- On a geometric stage, the original marked word on the virtual class
evaluates under any stage-law functional to the finite descendant
coefficient. -/
theorem bigJFixed_stage_value (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y.over] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (hd : d ≠ 0 ∨ 3 ≤ n)
    (j : representedStableMapNumericalFiber Y d) [orig : ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (k : Fin n → ℕ) (s : ℕ)
    (D : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s))
    (hD : IsGeometricStableMapBorelStage Y n j.val.2 s D) :
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X0 := stableMapEquivariantChowStack Y T hT n j.val.2 (𝟙 T)
    let p : List (Fin n) := (List.ofFn fun i => List.replicate (k i) i).flatten
    ∀ (hX : Nonempty (GeometricPoint X0.toStackOver.X))
      (Φ : equivariantChowTotalModule X0 →+
        OrdinaryCohomologyRing (borelApproximation PUnit.{1} s) ℂ),
      bigJFixed_stage_law D (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) X0 hX Φ →
      ∀ (w0 : EquivariantChowGroup X0 (gwVirtualDimension Y n j.val.2))
        (hstage : ∀ hc : X0.toStackOver.chowDimension - gwVirtualDimension Y n j.val.2 <
            ((s + 1 : ℕ) : ℤ),
          HEq ((Equiv.ofBijective _ (D.homotopy PUnit.unit)).symm (D.cone PUnit.unit))
            (w0.val (mkStandardStablePair (k := ℂ) (r := 1) (gwVirtualDimension Y n j.val.2)
              X0.toStackOver.chowDimension (s + 1) hc)))
        (hc0 : X0.toStackOver.chowDimension - gwVirtualDimension Y n j.val.2 < ((s + 1 : ℕ) : ℤ))
        (ht : X0.toStackOver.chowDimension -
            (gwVirtualDimension Y n j.val.2 - ∑ i, (k i : ℤ)) < ((s + 1 : ℕ) : ℤ))
        (hnonneg : 0 ≤ gwVirtualDimension Y n j.val.2 - ∑ i, (k i : ℤ) + (s : ℤ)),
      ∃ (L0 : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X0.stack X0.action).X),
        (∀ i, IsStableMapQuotientMarkedLine Y T hT n j.val.2 (𝟙 T) i (L0 i)) ∧
        ∃ z0 : EquivariantChowGroup X0 (gwVirtualDimension Y n j.val.2 - ∑ i, (k i : ℤ)),
          let c := fun i => (⟨(equivariantChowChernClass X0 (L0 i) 1).val,
            equivariantOperationalChowClass_mem_ring X0 (1 : ℤ)
              (equivariantChowChernClass X0 (L0 i) 1)⟩ : equivariantOperationalChowRing X0)
          equivariantOpCap X0 (p.reverse.map c).prod
            (DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup X0 l)
              (gwVirtualDimension Y n j.val.2) w0) =
            DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup X0 l)
              (gwVirtualDimension Y n j.val.2 - ∑ i, (k i : ℤ)) z0 ∧
          Φ (equivariantOpCap X0 (p.reverse.map c).prod
              (DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup X0 l)
                (gwVirtualDimension Y n j.val.2) w0)) =
            cohomologyInvTotal (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
              (fun _ => d) (fun _ => True) (by intro u; simp) (D.reindex Subtype.val)
              (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) k) := by
  intro hT X0 p hX Φ hΦ w0 hstage hc0 ht hnonneg
  obtain ⟨_, _, _, _, t₁, t₀, B, _, _, _, hdim, _, hsize, sm, W, _, hst⟩ :=
    IsGeometricStableMapBorelStage.unfold Y n j.val.2 s D hD
  let a_dim := mkStandardStablePair (k := ℂ) (r := 1) (X0.toStackOver.chowDimension + 1)
    X0.toStackOver.chowDimension (s + 1) (by omega)
  obtain ⟨hM, hvstage, hlines⟩ := bigJFixed_stage_line Y T hT (𝟙 T) n j.val.2 a_dim s D _ _ sm
    (B.diagram.stage a_dim) (B.stage a_dim) t₁ t₀ W hst
  choose L0 hL0m inv hψ using hlines
  have hmix_eq : (mkStandardStablePair (k := ℂ) (r := 1)
        (gwVirtualDimension Y n j.val.2 - ∑ i, (k i : ℤ)) X0.toStackOver.chowDimension (s + 1) ht).mixed
        (stackActionQuotientForget T X0.stack X0.action) = D.M PUnit.unit := by
    rw [hM]
    rfl
  let bpar := mkStandardStablePair (k := ℂ) (r := 1) (gwVirtualDimension Y n j.val.2)
    X0.toStackOver.chowDimension (s + 1) hc0
  have hvir : HEq ((Equiv.ofBijective _ (D.homotopy PUnit.unit)).symm (D.cone PUnit.unit))
      (equivariantChowEval X0 (gwVirtualDimension Y n j.val.2) hX bpar w0) := by
    rw [equivariantChowEval_apply]
    exact hstage hc0
  have rank := fun i => isStableMapQuotientMarkedLine_rank_one Y T hT n j.val.2 (𝟙 T) i (L0 i) (hL0m i)
  have hlen : p.length = ∑ i, k i := by
    unfold p
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => List.length_replicate
  have hl : gwVirtualDimension Y n j.val.2 - (p.length : ℤ) =
      gwVirtualDimension Y n j.val.2 - ∑ i, (k i : ℤ) := by
    rw [hlen, Nat.cast_sum]
  obtain ⟨z0, hzcap, hefold⟩ := bigJFixed_descendant_word X0 hX L0 rank bpar (_inv := inv) p
    (gwVirtualDimension Y n j.val.2) (gwVirtualDimension Y n j.val.2 - ∑ i, (k i : ℤ)) hc0 ht hl w0
  have hzeval : HEq (stageCappedCycle D PUnit.unit k).2
      (z0.val (mkStandardStablePair (k := ℂ) (r := 1)
        (gwVirtualDimension Y n j.val.2 - ∑ i, (k i : ℤ)) X0.toStackOver.chowDimension (s + 1) ht)) := by
    let q := stackActionQuotientForget T X0.stack X0.action
    let dpar : EdidinGrahamStablePair (K := ℂ) 1
        (gwVirtualDimension Y n j.val.2 - ∑ i, (k i : ℤ)) X0.toStackOver.chowDimension :=
      ⟨bpar.codim, ht, bpar.pair, bpar.classifying, bpar.classifies⟩
    have de : D.v PUnit.unit + (s : ℤ) =
        gwVirtualDimension Y n j.val.2 + (bpar.pair.dimension : ℤ) - 1 := by
      change bpar.pair.dimension = s + 1 at hsize
      change (t₀ : ℤ) - t₁ = gwVirtualDimension Y n j.val.2 at hdim
      rw [hvstage, hdim, hsize, Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]
    refine HEq.trans ?_ (equivariantChowEval_apply X0 _ hX dpar z0).heq
    let N := fun i => stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_pullback (bpar.toQuotient q).left (L0 i))
    let ψ := fun i => @firstChernChowOperation ℂ _ (bpar.mixed q)
      ((X0.comparisons (gwVirtualDimension Y n j.val.2)).mixedDM bpar) (N i) (inv i)
    exact bigJFixed_stage_word D PUnit.unit (bpar.mixed q) hM ψ hψ _
      (equivariantChowEval X0 (gwVirtualDimension Y n j.val.2) hX bpar w0) de hvir k _
      (equivariantChowEval X0 _ hX dpar z0) hefold
  have hrw : (stageCappedCycle D PUnit.unit k).1 =
      ((gwVirtualDimension Y n j.val.2 - ∑ i, (k i : ℤ) + (s : ℤ)).toNat : ℤ) := by
    rw [stageCappedCycle_dimension, IsGeometricStableMapBorelStage.v_eq hD PUnit.unit]
    omega
  have hdimpair : (mkStandardStablePair (k := ℂ) (r := 1)
        (gwVirtualDimension Y n j.val.2 - ∑ i, (k i : ℤ)) X0.toStackOver.chowDimension (s + 1) ht).pair.dimension =
      s + 1 := mkStandardStablePair_rankOne_dimension _ _ _ _
  have hr_eq : gwVirtualDimension Y n j.val.2 - ∑ i, (k i : ℤ) +
        (mkStandardStablePair (k := ℂ) (r := 1) (gwVirtualDimension Y n j.val.2 - ∑ i, (k i : ℤ))
          X0.toStackOver.chowDimension (s + 1) ht).pair.dimension - 1 =
      (((gwVirtualDimension Y n j.val.2 - ∑ i, (k i : ℤ) + (s : ℤ)).toNat : ℕ) : ℤ) := by
    rw [hdimpair]
    omega
  let zeval : rationalChowGroup (D.M PUnit.unit).X
      (((gwVirtualDimension Y n j.val.2 - ∑ i, (k i : ℤ) + (s : ℤ)).toNat : ℕ) : ℤ) :=
    rationalChowReindex hrw (stageCappedCycle D PUnit.unit k).2
  have heval : HEq (equivariantChowEval X0 (gwVirtualDimension Y n j.val.2 - ∑ i, (k i : ℤ)) hX
        (mkStandardStablePair (k := ℂ) (r := 1) (gwVirtualDimension Y n j.val.2 - ∑ i, (k i : ℤ))
          X0.toStackOver.chowDimension (s + 1) ht) z0) zeval := by
    rw [equivariantChowEval_apply]
    exact hzeval.symm.trans (rationalChowReindex_heq hrw _).symm
  have hsnot : ¬ (d = 0 ∧ n < 3) := by
    rintro ⟨h1, h2⟩
    cases hd with
    | inl hne => exact hne h1
    | inr h3 => omega
  letI := D.integral
  letI := D.noetherian
  letI := D.projective
  letI := D.finiteType
  have hρ : Φ (DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup X0 l)
        (gwVirtualDimension Y n j.val.2 - ∑ i, (k i : ℤ)) z0) =
      cohomologyInvTotal (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
        (fun _ => d) (fun _ => True) (by intro u; simp) (D.reindex Subtype.val)
        (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) k) := by
    rw [(bigJFixed_stage_law_eq D _ X0 hX Φ).mp hΦ _ ht hmix_eq _ hr_eq z0 zeval heval]
    exact bigJFixed_mixed_integral_capped d hsnot D _ k _ hrw
  have hfinal : Φ (equivariantOpCap X0 (p.reverse.map
        (fun i => (⟨(equivariantChowChernClass X0 (L0 i) 1).val,
          equivariantOperationalChowClass_mem_ring X0 (1 : ℤ)
            (equivariantChowChernClass X0 (L0 i) 1)⟩ :
              equivariantOperationalChowRing X0))).prod
        (DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup X0 l)
          (gwVirtualDimension Y n j.val.2) w0)) =
      cohomologyInvTotal (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
        (fun _ => d) (fun _ => True) (by intro u; simp) (D.reindex Subtype.val)
        (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) k) :=
    (congrArg Φ hzcap).trans hρ
  exact Exists.intro L0 (And.intro hL0m (Exists.intro z0 (And.intro hzcap hfinal)))

end HodgeAtoms
