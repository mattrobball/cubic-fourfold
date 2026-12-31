module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.families.api
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class_public.tequivariantVirtualFundamentalClass
import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class_public.tequivariantVirtualFundamentalClass.api
import HodgeAtoms.Nodes.Concepts.borel_stage_unfold.api
import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory.api
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.virtual_class_unique
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_marked_lines
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas
import all HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import all HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.borel_comparison.naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.borel_comparison.associated_cycle.api
import all HodgeAtoms.Nodes.Concepts.good_pair_principal_cover
import all HodgeAtoms.Nodes.Concepts.good_pair_principal_projection

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.borel_comparison.api

import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_formula
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.descendant_word.api
public import HodgeAtoms.Nodes.«def».iritani.borel_marking_symmetry.value_perm.api
import all HodgeAtoms.Nodes.«def».iritani.borel_marking_symmetry.value_perm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_line.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj MonoidalCategory Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S0" => Spec (CommRingCat.of ℂ)

local notation "T1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Compare an arbitrary stage descendant cycle with the ordered fold of
the identified cotangent operators on the mixed stack. -/
theorem bigJFixed_stage_word {C : Type*} {n a b : ℕ} {Y B : TopCat}
    (D : FiniteBorelDescendantStage C n a b Y B) (x : C)
    (Z : StackOver S0) (e : D.M x = Z)
    (ψ : Fin n → ∀ t : ℤ, rationalChowGroup Z.X t →ₗ[ℚ] rationalChowGroup Z.X (t - 1))
    (hψ : ∀ i, HEq (D.psi x i) (ψ i))
    (l : ℤ) (y : rationalChowGroup Z.X l) (hd : D.v x + a = l)
    (hy : HEq ((Equiv.ofBijective _ (D.homotopy x)).symm (D.cone x)) y)
    (k : Fin n → ℕ) (t : ℤ) (z : rationalChowGroup Z.X t)
    (h : (List.ofFn fun i => List.replicate (k i) i).flatten.foldl
      (fun (w : Σ j : ℤ, rationalChowGroup Z.X j) i => ⟨w.1 - 1, ψ i w.1 w.2⟩)
      ⟨l, y⟩ = ⟨t, z⟩) :
    HEq (stageCappedCycle D x k).2 z := by
  subst Z
  have hh : stageCappedCycle D x k = ⟨t, z⟩ :=
    (foldl_psi_eq_of_eq (D.psi x) ψ (fun i t => congrFun (eq_of_heq (hψ i)) t)
      (List.ofFn fun i => List.replicate (k i) i).flatten
      ⟨D.v x + a, (Equiv.ofBijective _ (D.homotopy x)).symm (D.cone x)⟩ ⟨l, y⟩
      (Sigma.ext hd hy)).trans h
  rw [hh]

/-- All cotangent powers on a geometric Borel stage are evaluations
of homogeneous equivariant caps of the virtual class at the standard pair. -/
theorem bigJFixed_all_descendants
    (Y : SmoothProjectiveComplexVariety) [ModObj (T1).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) (s : ℕ)
    (stage : FiniteBorelDescendantStage PUnit n s (2 * s) (borelApproximation (ComplexPoint Y.over) s)
      (borelApproximation PUnit s))
    (h : IsGeometricStableMapBorelStage Y n β s stage) :
    let hT : IsSplitTorusOver T1 := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X := stableMapEquivariantChowStack Y T1 hT n β (𝟙 T1)
    let M := X.toStackOver
    let _q := stackActionQuotientForget T1 X.stack X.action
    let v := gwVirtualDimension Y n β
    ∀ (hc : M.chowDimension - v < (↑(s+1) : ℤ))
      (_hX : Nonempty (GeometricPoint X.toStackOver.X)) (w : EquivariantChowGroup X v),
      HEq ((Equiv.ofBijective _ (stage.homotopy PUnit.unit)).symm (stage.cone PUnit.unit))
        (w.val (mkStandardStablePair (k := ℂ) (r := 1) v M.chowDimension (s+1) hc)) →
      ∃ L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T1 X.stack X.action).X,
        (∀ i, IsStableMapQuotientMarkedLine Y T1 hT n β (𝟙 T1) i (L i)) ∧
        ∀ k : Fin n → ℕ,
        let p := (List.ofFn fun i => List.replicate (k i) i).flatten
        let c := fun i => (⟨(equivariantChowChernClass X (L i) 1).val,
          equivariantOperationalChowClass_mem_ring X (1 : ℤ)
            (equivariantChowChernClass X (L i) 1)⟩ : equivariantOperationalChowRing X)
        let t := v - ∑ i, (k i : ℤ)
        ∀ ht : M.chowDimension - t < (↑(s+1) : ℤ),
        ∃ z : EquivariantChowGroup X t,
          equivariantOpCap X (p.reverse.map c).prod
            (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) v w) =
            DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) t z ∧
          HEq (stageCappedCycle stage PUnit.unit k).2
            (z.val (mkStandardStablePair (k := ℂ) (r := 1) t M.chowDimension (s+1) ht)) := by
  intro hT X M q v hc hX w hvir
  let b := mkStandardStablePair (k := ℂ) (r := 1) v M.chowDimension (s+1) hc
  rw [← equivariantChowEval_apply X v hX] at hvir
  let j := M.chowDimension + 1
  let a := mkStandardStablePair (k := ℂ) (r := 1) j M.chowDimension (s+1) (by dsimp [j]; omega)
  obtain ⟨_, _, _, _, t₁, t₀, B, _, _, _, hdim, _, hsize, sm, W, _, hst⟩ :=
    IsGeometricStableMapBorelStage.unfold Y n β s stage h
  obtain ⟨hM, hv, hlines⟩ := bigJFixed_stage_line Y T1 hT (𝟙 T1) n β a s stage _
    _ sm (B.diagram.stage a) (B.stage a) t₁ t₀ W hst
  choose L hL inv hψ using hlines
  have de : stage.v PUnit.unit + s = v + b.pair.dimension - 1 := by
    change b.pair.dimension = s + 1 at hsize
    change (t₀ : ℤ) - t₁ = v at hdim
    rw [hv, hdim, hsize, Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]
  have rank := fun i => isStableMapQuotientMarkedLine_rank_one Y T1 hT n β (𝟙 T1) i (L i) (hL i)
  refine ⟨L, hL, ?_⟩
  intro k p c t ht
  have hlen : p.length = ∑ i, k i := by
    unfold p
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => List.length_replicate
  have hl : v - p.length = t := by rw [hlen, Nat.cast_sum]
  obtain ⟨z, hz, he⟩ := bigJFixed_descendant_word X hX L rank b ( _inv := inv) p v t hc ht hl w
  refine ⟨z, hz, ?_⟩
  let d : EdidinGrahamStablePair (K := ℂ) 1 t M.chowDimension :=
    ⟨b.codim, ht, b.pair, b.classifying, b.classifies⟩
  refine HEq.trans ?_ (equivariantChowEval_apply X t hX d z).heq
  let N := fun i => stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (b.toQuotient q).left (L i))
  let ψ := fun i => @firstChernChowOperation ℂ _ (b.mixed q) ((X.comparisons v).mixedDM b)
    (N i) (inv i)
  exact bigJFixed_stage_word stage PUnit.unit (b.mixed q) hM ψ hψ _ (equivariantChowEval X v hX b w)
    de hvir k _ (equivariantChowEval X t hX d z) he

end HodgeAtoms
