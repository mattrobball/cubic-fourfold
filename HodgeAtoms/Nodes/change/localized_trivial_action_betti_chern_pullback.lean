module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.pair_exists
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport_factor
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.class
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.carrier

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- Pullback of the equivariant Chern class of a bundle along an equivariant morphism is the
equivariant Chern class of the pulled-back bundle. -/
theorem equivariantOpPullback_equivariantChowChernClass
    (X X' : AffineEquivariantDMStack k r)
    (f : X'.action.action ⟶ X.action.action)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X) (j : ℕ) :
    equivariantOpPullback f
        ⟨(equivariantChowChernClass X E j).val,
          Algebra.subset_adjoin (Set.mem_iUnion_of_mem (j : ℤ)
            (SetLike.mem_coe.mpr (equivariantChowChernClass X E j).property))⟩ =
      ⟨(equivariantChowChernClass X'
          (stackFiniteLocallyFree_pullback
            (stackActionQuotientMap Tgrp X'.stack X.stack X'.action X.action f).left E) j).val,
        Algebra.subset_adjoin (Set.mem_iUnion_of_mem (j : ℤ)
          (SetLike.mem_coe.mpr (equivariantChowChernClass X'
            (stackFiniteLocallyFree_pullback
              (stackActionQuotientMap Tgrp X'.stack X.stack X'.action X.action f).left E) j).property))⟩ := by
  apply Subtype.ext
  funext a
  apply DirectSum.linearMap_ext ℚ
  intro i
  apply LinearMap.ext
  intro x
  set E' := stackFiniteLocallyFree_pullback
    (stackActionQuotientMap Tgrp X'.stack X.stack X'.action X.action f).left E
  change (equivariantChowChernClass X E j).val
      (EquivariantChowTest.mk a.source (a.hom ≫ f)) (inc[a.source, i] x) =
    (equivariantChowChernClass X' E' j).val a (inc[a.source, i] x)
  by_cases ha : Nonempty (GeometricPoint a.source.toStackOver.X)
  · rw [equivariantChowChernClass_eq_choose X E j, equivariantChowChernClass_eq_choose X' E' j]
    let b := chosenStablePair a.source j i
    have hb : a.source.toStackOver.chowDimension - (i - (j : ℤ)) < (b.codim : ℤ) :=
      chosenStablePair_spec a.source j i
    have hL' := Classical.choose_spec (equivariantChowChernClass_exists X E j)
      (EquivariantChowTest.mk a.source (a.hom ≫ f)) i ha b hb x
    have hR' := Classical.choose_spec (equivariantChowChernClass_exists X' E' j)
      a i ha b hb x
    rw [hL', hR']
    have hcarrier : Nonempty
        ((stackFiniteLocallyFree_pullback
            ((b.toQuotient (stackActionQuotientForget Tgrp a.source.stack
              a.source.action)).left.vcomp
              (stackActionQuotientMap Tgrp a.source.stack X.stack a.source.action
                X.action (a.hom ≫ f)).left) E).carrier ≅
          (stackFiniteLocallyFree_pullback
            ((b.toQuotient (stackActionQuotientForget Tgrp a.source.stack
              a.source.action)).left.vcomp
              (stackActionQuotientMap Tgrp a.source.stack X'.stack a.source.action
                X'.action a.hom).left) E').carrier) := by
      exact pullback_factor_carrier_iso
        (b.toQuotient (stackActionQuotientForget Tgrp a.source.stack a.source.action)).left
        (stackActionQuotientMap Tgrp a.source.stack X.stack a.source.action X.action
          (a.hom ≫ f)).left
        (stackActionQuotientMap Tgrp a.source.stack X'.stack a.source.action X'.action a.hom).left
        (stackActionQuotientMap Tgrp X'.stack X.stack X'.action X.action f).left
        (stackActionQuotientMap_comp Tgrp a.source.stack X'.stack X.stack a.source.action
          X'.action X.action a.hom f) E
    have hM := (a.source.comparisons i).mixedDM b
    have hord := LinearMap.congr_fun
      ((Classical.choose_spec (equivariantChernOperations_compatible (K := k))).2.2.2.2
        (b.mixed (stackActionQuotientForget Tgrp a.source.stack a.source.action)) hM
        (stackFiniteLocallyFree_pullback
          ((b.toQuotient (stackActionQuotientForget Tgrp a.source.stack
            a.source.action)).left.vcomp
            (stackActionQuotientMap Tgrp a.source.stack X.stack a.source.action
              X.action (a.hom ≫ f)).left) E)
        (stackFiniteLocallyFree_pullback
          ((b.toQuotient (stackActionQuotientForget Tgrp a.source.stack
            a.source.action)).left.vcomp
            (stackActionQuotientMap Tgrp a.source.stack X'.stack a.source.action
              X'.action a.hom).left) E')
        j _ hcarrier)
      (equivariantChowEval a.source i ha b x)
    exact congrArg (fun y => inc[a.source, i - (j : ℤ)]
      ((equivariantChowEval a.source (i - (j : ℤ)) ha
        ⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩).symm
        (rationalChowReindex _ y))) hord
  · have hsub : Subsingleton (EquivariantChowGroup a.source i) :=
      equivariantChowGroup_subsingleton a.source i ha
    have hx : x = 0 := Subsingleton.elim _ _
    subst hx
    simp only [map_zero]
    have h1 : (equivariantChowChernClass X E j).val
        (EquivariantChowTest.mk a.source (a.hom ≫ f))
        (0 : (equivariantChowTotalModule a.source : Type _)) = 0 := map_zero _
    have h2 : (equivariantChowChernClass X' E' j).val a
        (0 : (equivariantChowTotalModule a.source : Type _)) = 0 := map_zero _
    exact h1.trans h2.symm

end HodgeAtoms.Stack

