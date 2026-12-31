module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.coefficient_map.api
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».chow.equivariant_operational_chow_class_mem_ring
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_cap_commutes_character
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_chern_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.carrier_iso
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.class
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- An extension and the split extension have identical equivariant Chern
classes. Exactness is required only after passage to DM test stacks. -/
theorem bigJFixed_whitney (X : AffineEquivariantDMStack k r)
    (A E B : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X)
    (m n : ℕ)
    (ha₀ : ∀ x, ∀ t : x.base, (A.pullback x).rank t = m)
    (hb₀ : ∀ x, ∀ t : x.base, (B.pullback x).rank t = n)
    (he₀ : ∀ x, ∀ t : x.base, (E.pullback x).rank t = m + n)
    (hex : ∀ (Y : StackOver (Spec (CommRingCat.of k))) (_ : IsSeparatedDMFiniteType Y)
        (p : StackInGroupoids.Hom Y.X (stackActionQuotient Tgrp X.stack X.action).X),
      let P := stackFiniteLocallyFree_pullback p A
      let Q := stackFiniteLocallyFree_pullback p E
      let R := stackFiniteLocallyFree_pullback p B
      ∃ (f : stackFiniteLocallyFree_toEtale P ⟶ stackFiniteLocallyFree_toEtale Q)
        (g : stackFiniteLocallyFree_toEtale Q ⟶ stackFiniteLocallyFree_toEtale R)
        (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact)
    (j : ℕ) : equivariantChowChernClass X E j =
      equivariantChowChernClass X (stackFiniteLocallyFree_biprod A B) j := by
  let E' := stackFiniteLocallyFree_biprod A B
  classical
  apply Subtype.ext
  funext a
  apply equivariantChowEnd_ext a.source
  intro i x
  change ((equivariantChowChernClass X E j).val a)
      ((DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup a.source v) i) x) =
    ((equivariantChowChernClass X E' j).val a)
      ((DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup a.source v) i) x)
  by_cases ha : Nonempty (GeometricPoint a.source.toStackOver.X)
  · let b := chosenStablePair a.source j i
    have hb := chosenStablePair_spec a.source j i
    rw [equivariantChowChernClass_eq_choose X E j,
      equivariantChowChernClass_eq_choose X E' j]
    have hL := Classical.choose_spec (equivariantChowChernClass_exists X E j)
      a i ha b hb x
    have hR := Classical.choose_spec (equivariantChowChernClass_exists X E' j)
      a i ha b hb x
    rw [hL, hR]
    let qforget := stackActionQuotientForget Tgrp a.source.stack a.source.action
    let qg := stackActionQuotientMap Tgrp a.source.stack X.stack a.source.action X.action a.hom
    let p := (b.toQuotient qforget).left.vcomp qg.left
    let F1 := stackFiniteLocallyFree_pullback p E
    let F2 := stackFiniteLocallyFree_pullback p E'
    let Y := b.mixed qforget
    have hM := (a.source.comparisons i).mixedDM b
    have rank (D : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X)
        (l : ℕ) (hl : ∀ x, ∀ t : x.base, (D.pullback x).rank t = l) :
        ∀ x, ∀ t : x.base, ((stackFiniteLocallyFree_pullback p D).pullback x).rank t = l := by
      intro x t
      exact (congrArg (fun V => V.rank t) (stackFiniteLocallyFree_pullback_pullback p D x)).trans
        (hl ((Pseudofunctor.CoGrothendieck.map p).obj x) t)
    have h1 := rank E _ he₀
    have h2 := rank E' _ (stackFiniteLocallyFree_biprod_rank A B m n ha₀ hb₀)
    have hA := rank A _ ha₀
    have hB := rank B _ hb₀
    obtain ⟨f,g,w,hseq⟩ := hex Y hM p
    obtain ⟨f',g',w',hseq'⟩ := toEtale_biprod_shortExact p A B
    have hsame := (((chernOperations_whitney Y hM).2 _ F1 _ m (m+n) n hA h1 hB f g w hseq).1 j).trans
      (((chernOperations_whitney Y hM).2 _ F2 _ m (m+n) n hA h2 hB f' g' w' hseq').1 j).symm
    let v := i + (b.pair.dimension : ℤ) - (r : ℤ)
    let z := equivariantChowEval a.source i ha b x
    have happ := DFunLike.congr_fun hsame (DirectSum.lof ℚ ℤ (fun l => rationalChowGroup Y.X l) v z)
    have heq := (chernOperationTotal_lof Y hM F1 (m+n) h1 j v z).symm.trans
      (happ.trans (chernOperationTotal_lof Y hM F2 (m+n) h2 j v z))
    have hcompat := (Classical.choose_spec (equivariantChernOperations_compatible (K := k))).1
    have hord := (LinearMap.congr_fun (hcompat Y hM F1 j v (m+n) h1) z).trans
      ((lof_rationalChowGroup_injective (X := Y.X) _ heq).trans
        (LinearMap.congr_fun (hcompat Y hM F2 j v (m+n) h2) z).symm)
    exact congrArg (fun y => inc[a.source, i - (j : ℤ)]
      ((equivariantChowEval a.source (i - (j : ℤ)) ha
        ⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩).symm
        (rationalChowReindex (by
          show i + (b.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
            i - (j : ℤ) + (b.pair.dimension : ℤ) - (r : ℤ)
          omega) y))) hord
  · have : ∀ i, Subsingleton (EquivariantChowGroup a.source i) := fun i =>
      equivariantChowGroup_subsingleton a.source i ha
    have : Subsingleton (equivariantChowTotalModule a.source : Type _) := by
      constructor
      intro x y
      apply DFinsupp.ext
      intro i
      exact Subsingleton.elim _ _
    exact Subsingleton.elim _ _

end HodgeAtoms.Stack
