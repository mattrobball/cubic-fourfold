module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homogeneous_operation
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.class
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- The value of a first Chern class on a homogeneous class at a test, computed at a stable
pair, is the ordinary first Chern operation of the pulled-back bundle on the mixed space. -/
theorem equivariantChowChernClass_apply_lof_of_rank_one
    {X : AffineEquivariantDMStack k r}
    (E : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X)
    (t : EquivariantChowTest X) (j0 : ℤ)
    (ha : Nonempty (GeometricPoint t.source.toStackOver.X))
    (b0j : EdidinGrahamStablePair (K := k) r j0 t.source.toStackOver.chowDimension)
    (hb0j : t.source.toStackOver.chowDimension - (j0 - ((1 : ℕ) : ℤ)) < (b0j.codim : ℤ))
    (x0 : EquivariantChowGroup t.source j0) :
    (equivariantChowChernClass X E 1).val t (inc[t.source, j0] x0) =
      inc[t.source, j0 - ((1 : ℕ) : ℤ)]
        ((equivariantChowEval t.source (j0 - ((1 : ℕ) : ℤ)) ha
            ⟨b0j.codim, hb0j, b0j.pair, b0j.classifying, b0j.classifies⟩).symm
          (rationalChowReindex
            (by omega : j0 + (b0j.pair.dimension : ℤ) - (r : ℤ) - ((1 : ℕ) : ℤ) =
              (j0 - ((1 : ℕ) : ℤ)) + (b0j.pair.dimension : ℤ) - (r : ℤ))
            ((Classical.choose (equivariantChernOperations_compatible (K := k)))
              (b0j.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action))
              ((t.source.comparisons j0).mixedDM b0j)
              (stackFiniteLocallyFree_pullback
                ((b0j.toQuotient (stackActionQuotientForget Tgrp t.source.stack
                      t.source.action)).left.vcomp
                  (stackActionQuotientMap Tgrp t.source.stack X.stack t.source.action
                    X.action t.hom).left) E)
              1 (j0 + (b0j.pair.dimension : ℤ) - (r : ℤ))
              (equivariantChowEval t.source j0 ha b0j x0)))) := by
  rw [equivariantChowChernClass_eq_choose]
  have hspec := Classical.choose_spec (equivariantChowChernClass_exists X E 1)
    t j0 ha b0j hb0j x0
  dsimp only at hspec
  exact hspec


/-- The ordinary first Chern operations of two rank-one bundles commute. -/
theorem equivariantChernOperations_one_commute
    {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsSeparatedDMFiniteType Y)
    (F G : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = 1)
    (hG : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (G.pullback x).rank t = 1)
    (m : ℤ) (z : rationalChowGroup Y.X m) :
    (Classical.choose (equivariantChernOperations_compatible (K := K))) Y hY F 1
        (m - ((1 : ℕ) : ℤ))
        ((Classical.choose (equivariantChernOperations_compatible (K := K))) Y hY G 1 m z) =
      (Classical.choose (equivariantChernOperations_compatible (K := K))) Y hY G 1
        (m - ((1 : ℕ) : ℤ))
        ((Classical.choose (equivariantChernOperations_compatible (K := K))) Y hY F 1 m z) := by
  have hCspec := (Classical.choose_spec
    (equivariantChernOperations_compatible (K := K))).1
  rw [hCspec Y hY F 1 (m - ((1 : ℕ) : ℤ)) 1 hF, hCspec Y hY G 1 m 1 hG,
    hCspec Y hY G 1 (m - ((1 : ℕ) : ℤ)) 1 hG, hCspec Y hY F 1 m 1 hF]
  have hY' : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y := hY
  have hc := chernOperationTotal_commute Y hY' F G 1 1 hF hG 1 1
  have happ := LinearMap.congr_fun hc.eq
    (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m z)
  simp only [Module.End.mul_apply] at happ
  rw [chernOperationTotal_lof, chernOperationTotal_lof, chernOperationTotal_lof,
    chernOperationTotal_lof] at happ
  have h2 := congrArg (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d)
    (m - ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))) happ
  rw [DirectSum.component.of, DirectSum.component.of, dif_pos rfl, dif_pos rfl] at h2
  exact h2


/-- The first Chern classes of two character lines commute in the operational Chow ring of the
equivariant point. -/
theorem equivariantChowChernCharacter_mul_comm
    (χ ψ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    equivariantChowHomogeneousOperation (equivariantChowPoint (k := k) r) 1
        (equivariantChowChernClass (equivariantChowPoint (k := k) r)
          (stackFiniteLocallyFree_pullback
            (stackActionQuotientForget _ (equivariantChowPoint (k := k) r).stack
              (equivariantChowPoint (k := k) r).action).left
            (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ)) 1) *
      equivariantChowHomogeneousOperation (equivariantChowPoint (k := k) r) 1
        (equivariantChowChernClass (equivariantChowPoint (k := k) r)
          (stackFiniteLocallyFree_pullback
            (stackActionQuotientForget _ (equivariantChowPoint (k := k) r).stack
              (equivariantChowPoint (k := k) r).action).left
            (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm ψ)) 1) =
    equivariantChowHomogeneousOperation (equivariantChowPoint (k := k) r) 1
        (equivariantChowChernClass (equivariantChowPoint (k := k) r)
          (stackFiniteLocallyFree_pullback
            (stackActionQuotientForget _ (equivariantChowPoint (k := k) r).stack
              (equivariantChowPoint (k := k) r).action).left
            (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm ψ)) 1) *
      equivariantChowHomogeneousOperation (equivariantChowPoint (k := k) r) 1
        (equivariantChowChernClass (equivariantChowPoint (k := k) r)
          (stackFiniteLocallyFree_pullback
            (stackActionQuotientForget _ (equivariantChowPoint (k := k) r).stack
              (equivariantChowPoint (k := k) r).action).left
            (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ)) 1) := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, equivariantChowHomogeneousOperation_coe]
  funext t
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro x
  set Eχ := stackFiniteLocallyFree_pullback
    (stackActionQuotientForget Tgrp (equivariantChowPoint (k := k) r).stack
      (equivariantChowPoint (k := k) r).action).left
    (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ) with hEχdef
  set Eψ := stackFiniteLocallyFree_pullback
    (stackActionQuotientForget Tgrp (equivariantChowPoint (k := k) r).stack
      (equivariantChowPoint (k := k) r).action).left
    (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm ψ) with hEψdef
  simp only [Pi.mul_apply]
  show (equivariantChowChernClass (equivariantChowPoint (k := k) r) Eχ 1).val t
      ((equivariantChowChernClass (equivariantChowPoint (k := k) r) Eψ 1).val t
        (inc[t.source, i] x)) =
    (equivariantChowChernClass (equivariantChowPoint (k := k) r) Eψ 1).val t
      ((equivariantChowChernClass (equivariantChowPoint (k := k) r) Eχ 1).val t
        (inc[t.source, i] x))
  by_cases ha : Nonempty (GeometricPoint t.source.toStackOver.X)
  · -- The evaluation computation for a Chern class at one test, degree and stable pair.
    have hEχ : ∀ (y : (stackActionQuotient Tgrp (equivariantChowPoint (k := k) r).stack
          (equivariantChowPoint (k := k) r).action).X.toSchPseudofunctor.CoGrothendieck)
        (s : y.base), (Eχ.pullback y).rank s = 1 := by
      intro y s
      obtain ⟨D, ⟨e⟩⟩ := torusCharacterLine_cocycleLine
        (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ
        ((Pseudofunctor.CoGrothendieck.map
          (stackActionQuotientForget Tgrp (equivariantChowPoint (k := k) r).stack
            (equivariantChowPoint (k := k) r).action).left).obj y)
      exact (congrArg (fun f => f s) (FiniteLocallyFreeSheaf.rank_eq_of_iso e)).trans (D.rank s)
    have hEψ : ∀ (y : (stackActionQuotient Tgrp (equivariantChowPoint (k := k) r).stack
          (equivariantChowPoint (k := k) r).action).X.toSchPseudofunctor.CoGrothendieck)
        (s : y.base), (Eψ.pullback y).rank s = 1 := by
      intro y s
      obtain ⟨D, ⟨e⟩⟩ := torusCharacterLine_cocycleLine
        (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm ψ
        ((Pseudofunctor.CoGrothendieck.map
          (stackActionQuotientForget Tgrp (equivariantChowPoint (k := k) r).stack
            (equivariantChowPoint (k := k) r).action).left).obj y)
      exact (congrArg (fun f => f s) (FiniteLocallyFreeSheaf.rank_eq_of_iso e)).trans (D.rank s)
    set b0 := chosenStablePair t.source 2 i with hb0def
    have h2 : t.source.toStackOver.chowDimension - (i - ((2 : ℕ) : ℤ)) < (b0.codim : ℤ) :=
      chosenStablePair_spec t.source 2 i
    have hb1 : t.source.toStackOver.chowDimension - (i - ((1 : ℕ) : ℤ)) < (b0.codim : ℤ) := by
      omega
    have hb0₁ : t.source.toStackOver.chowDimension - ((i - ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) <
        (b0.codim : ℤ) := by omega
    have hFχ0 : ∀ (y : (b0.mixed (stackActionQuotientForget Tgrp t.source.stack
          t.source.action)).X.toSchPseudofunctor.CoGrothendieck) (s : y.base),
        ((stackFiniteLocallyFree_pullback
          ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack
                t.source.action)).left.vcomp
            (stackActionQuotientMap Tgrp t.source.stack
              (equivariantChowPoint (k := k) r).stack t.source.action
              (equivariantChowPoint (k := k) r).action t.hom).left) Eχ).pullback y).rank s = 1 :=
      fun y s => stackFiniteLocallyFree_pullback_rank _ Eχ 1 hEχ y s
    have hFψ0 : ∀ (y : (b0.mixed (stackActionQuotientForget Tgrp t.source.stack
          t.source.action)).X.toSchPseudofunctor.CoGrothendieck) (s : y.base),
        ((stackFiniteLocallyFree_pullback
          ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack
                t.source.action)).left.vcomp
            (stackActionQuotientMap Tgrp t.source.stack
              (equivariantChowPoint (k := k) r).stack t.source.action
              (equivariantChowPoint (k := k) r).action t.hom).left) Eψ).pullback y).rank s = 1 :=
      fun y s => stackFiniteLocallyFree_pullback_rank _ Eψ 1 hEψ y s
    set b1 : EdidinGrahamStablePair (K := k) r (i - ((1 : ℕ) : ℤ))
        t.source.toStackOver.chowDimension :=
      ⟨b0.codim, hb1, b0.pair, b0.classifying, b0.classifies⟩ with hb1def
    have hFχ1 : ∀ (y : (b1.mixed (stackActionQuotientForget Tgrp t.source.stack
          t.source.action)).X.toSchPseudofunctor.CoGrothendieck) (s : y.base),
        ((stackFiniteLocallyFree_pullback
          ((b1.toQuotient (stackActionQuotientForget Tgrp t.source.stack
                t.source.action)).left.vcomp
            (stackActionQuotientMap Tgrp t.source.stack
              (equivariantChowPoint (k := k) r).stack t.source.action
              (equivariantChowPoint (k := k) r).action t.hom).left) Eχ).pullback y).rank s = 1 :=
      fun y s => stackFiniteLocallyFree_pullback_rank _ Eχ 1 hEχ y s
    have hFψ1 : ∀ (y : (b1.mixed (stackActionQuotientForget Tgrp t.source.stack
          t.source.action)).X.toSchPseudofunctor.CoGrothendieck) (s : y.base),
        ((stackFiniteLocallyFree_pullback
          ((b1.toQuotient (stackActionQuotientForget Tgrp t.source.stack
                t.source.action)).left.vcomp
            (stackActionQuotientMap Tgrp t.source.stack
              (equivariantChowPoint (k := k) r).stack t.source.action
              (equivariantChowPoint (k := k) r).action t.hom).left) Eψ).pullback y).rank s = 1 :=
      fun y s => stackFiniteLocallyFree_pullback_rank _ Eψ 1 hEψ y s
    set yψ : EquivariantChowGroup t.source (i - ((1 : ℕ) : ℤ)) :=
      (equivariantChowEval t.source (i - ((1 : ℕ) : ℤ)) ha b1).symm
        (rationalChowReindex
          (by omega : (i + (b0.pair.dimension : ℤ) - (r : ℤ)) - ((1 : ℕ) : ℤ) =
            (i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ))
          ((Classical.choose (equivariantChernOperations_compatible (K := k)))
            (b0.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action))
            ((t.source.comparisons i).mixedDM b0)
            (stackFiniteLocallyFree_pullback
              ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack
                    t.source.action)).left.vcomp
                (stackActionQuotientMap Tgrp t.source.stack
                  (equivariantChowPoint (k := k) r).stack t.source.action
                  (equivariantChowPoint (k := k) r).action t.hom).left) Eψ)
            1 (i + (b0.pair.dimension : ℤ) - (r : ℤ))
            (equivariantChowEval t.source i ha b0 x))) with hyψdef
    set yχ : EquivariantChowGroup t.source (i - ((1 : ℕ) : ℤ)) :=
      (equivariantChowEval t.source (i - ((1 : ℕ) : ℤ)) ha b1).symm
        (rationalChowReindex
          (by omega : (i + (b0.pair.dimension : ℤ) - (r : ℤ)) - ((1 : ℕ) : ℤ) =
            (i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ))
          ((Classical.choose (equivariantChernOperations_compatible (K := k)))
            (b0.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action))
            ((t.source.comparisons i).mixedDM b0)
            (stackFiniteLocallyFree_pullback
              ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack
                    t.source.action)).left.vcomp
                (stackActionQuotientMap Tgrp t.source.stack
                  (equivariantChowPoint (k := k) r).stack t.source.action
                  (equivariantChowPoint (k := k) r).action t.hom).left) Eχ)
            1 (i + (b0.pair.dimension : ℤ) - (r : ℤ))
            (equivariantChowEval t.source i ha b0 x))) with hyχdef
    have hevalψ : equivariantChowEval t.source (i - ((1 : ℕ) : ℤ)) ha b1 yψ =
        rationalChowReindex
          (by omega : (i + (b0.pair.dimension : ℤ) - (r : ℤ)) - ((1 : ℕ) : ℤ) =
            (i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ))
          ((Classical.choose (equivariantChernOperations_compatible (K := k)))
            (b0.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action))
            ((t.source.comparisons i).mixedDM b0)
            (stackFiniteLocallyFree_pullback
              ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack
                    t.source.action)).left.vcomp
                (stackActionQuotientMap Tgrp t.source.stack
                  (equivariantChowPoint (k := k) r).stack t.source.action
                  (equivariantChowPoint (k := k) r).action t.hom).left) Eψ)
            1 (i + (b0.pair.dimension : ℤ) - (r : ℤ))
            (equivariantChowEval t.source i ha b0 x)) :=
      LinearEquiv.apply_symm_apply _ _
    have hevalχ : equivariantChowEval t.source (i - ((1 : ℕ) : ℤ)) ha b1 yχ =
        rationalChowReindex
          (by omega : (i + (b0.pair.dimension : ℤ) - (r : ℤ)) - ((1 : ℕ) : ℤ) =
            (i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ))
          ((Classical.choose (equivariantChernOperations_compatible (K := k)))
            (b0.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action))
            ((t.source.comparisons i).mixedDM b0)
            (stackFiniteLocallyFree_pullback
              ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack
                    t.source.action)).left.vcomp
                (stackActionQuotientMap Tgrp t.source.stack
                  (equivariantChowPoint (k := k) r).stack t.source.action
                  (equivariantChowPoint (k := k) r).action t.hom).left) Eχ)
            1 (i + (b0.pair.dimension : ℤ) - (r : ℤ))
            (equivariantChowEval t.source i ha b0 x)) :=
      LinearEquiv.apply_symm_apply _ _
    have hχ01 : (Classical.choose (equivariantChernOperations_compatible (K := k)))
          (b1.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action))
          ((t.source.comparisons (i - ((1 : ℕ) : ℤ))).mixedDM b1)
          (stackFiniteLocallyFree_pullback
            ((b1.toQuotient (stackActionQuotientForget Tgrp t.source.stack
                  t.source.action)).left.vcomp
              (stackActionQuotientMap Tgrp t.source.stack
                (equivariantChowPoint (k := k) r).stack t.source.action
                (equivariantChowPoint (k := k) r).action t.hom).left) Eχ)
          1 ((i - ((1 : ℕ) : ℤ)) + (b1.pair.dimension : ℤ) - (r : ℤ)) =
        (Classical.choose (equivariantChernOperations_compatible (K := k)))
          (b0.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action))
          ((t.source.comparisons i).mixedDM b0)
          (stackFiniteLocallyFree_pullback
            ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack
                  t.source.action)).left.vcomp
              (stackActionQuotientMap Tgrp t.source.stack
                (equivariantChowPoint (k := k) r).stack t.source.action
                (equivariantChowPoint (k := k) r).action t.hom).left) Eχ)
          1 ((i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ)) := rfl
    have hψ01 : (Classical.choose (equivariantChernOperations_compatible (K := k)))
          (b1.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action))
          ((t.source.comparisons (i - ((1 : ℕ) : ℤ))).mixedDM b1)
          (stackFiniteLocallyFree_pullback
            ((b1.toQuotient (stackActionQuotientForget Tgrp t.source.stack
                  t.source.action)).left.vcomp
              (stackActionQuotientMap Tgrp t.source.stack
                (equivariantChowPoint (k := k) r).stack t.source.action
                (equivariantChowPoint (k := k) r).action t.hom).left) Eψ)
          1 ((i - ((1 : ℕ) : ℤ)) + (b1.pair.dimension : ℤ) - (r : ℤ)) =
        (Classical.choose (equivariantChernOperations_compatible (K := k)))
          (b0.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action))
          ((t.source.comparisons i).mixedDM b0)
          (stackFiniteLocallyFree_pullback
            ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack
                  t.source.action)).left.vcomp
                (stackActionQuotientMap Tgrp t.source.stack
                  (equivariantChowPoint (k := k) r).stack t.source.action
                  (equivariantChowPoint (k := k) r).action t.hom).left) Eψ)
          1 ((i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ)) := rfl
    have hfinal : rationalChowReindex
          (by omega : ((i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ)) -
              ((1 : ℕ) : ℤ) =
            ((i - ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ))
          ((Classical.choose (equivariantChernOperations_compatible (K := k)))
            (b1.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action))
            ((t.source.comparisons (i - ((1 : ℕ) : ℤ))).mixedDM b1)
            (stackFiniteLocallyFree_pullback
              ((b1.toQuotient (stackActionQuotientForget Tgrp t.source.stack
                    t.source.action)).left.vcomp
                (stackActionQuotientMap Tgrp t.source.stack
                  (equivariantChowPoint (k := k) r).stack t.source.action
                  (equivariantChowPoint (k := k) r).action t.hom).left) Eχ)
            1 ((i - ((1 : ℕ) : ℤ)) + (b1.pair.dimension : ℤ) - (r : ℤ))
            (rationalChowReindex
              (by omega : (i + (b0.pair.dimension : ℤ) - (r : ℤ)) - ((1 : ℕ) : ℤ) =
                (i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ))
              ((Classical.choose (equivariantChernOperations_compatible (K := k)))
                (b0.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action))
                ((t.source.comparisons i).mixedDM b0)
                (stackFiniteLocallyFree_pullback
                  ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack
                        t.source.action)).left.vcomp
                    (stackActionQuotientMap Tgrp t.source.stack
                      (equivariantChowPoint (k := k) r).stack t.source.action
                      (equivariantChowPoint (k := k) r).action t.hom).left) Eψ)
                1 (i + (b0.pair.dimension : ℤ) - (r : ℤ))
                (equivariantChowEval t.source i ha b0 x)))) =
        rationalChowReindex
          (by omega : ((i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ)) -
              ((1 : ℕ) : ℤ) =
            ((i - ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ))
          ((Classical.choose (equivariantChernOperations_compatible (K := k)))
            (b1.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action))
            ((t.source.comparisons (i - ((1 : ℕ) : ℤ))).mixedDM b1)
            (stackFiniteLocallyFree_pullback
              ((b1.toQuotient (stackActionQuotientForget Tgrp t.source.stack
                    t.source.action)).left.vcomp
                (stackActionQuotientMap Tgrp t.source.stack
                  (equivariantChowPoint (k := k) r).stack t.source.action
                  (equivariantChowPoint (k := k) r).action t.hom).left) Eψ)
            1 ((i - ((1 : ℕ) : ℤ)) + (b1.pair.dimension : ℤ) - (r : ℤ))
            (rationalChowReindex
              (by omega : (i + (b0.pair.dimension : ℤ) - (r : ℤ)) - ((1 : ℕ) : ℤ) =
                (i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ))
              ((Classical.choose (equivariantChernOperations_compatible (K := k)))
                (b0.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action))
                ((t.source.comparisons i).mixedDM b0)
                (stackFiniteLocallyFree_pullback
                  ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack
                        t.source.action)).left.vcomp
                    (stackActionQuotientMap Tgrp t.source.stack
                      (equivariantChowPoint (k := k) r).stack t.source.action
                      (equivariantChowPoint (k := k) r).action t.hom).left) Eχ)
                1 (i + (b0.pair.dimension : ℤ) - (r : ℤ))
                (equivariantChowEval t.source i ha b0 x)))) := by
      have step1 : ((Classical.choose (equivariantChernOperations_compatible (K := k))) (b0.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action)) ((t.source.comparisons i).mixedDM b0) (stackFiniteLocallyFree_pullback ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack t.source.action)).left.vcomp (stackActionQuotientMap Tgrp t.source.stack (equivariantChowPoint (k := k) r).stack t.source.action (equivariantChowPoint (k := k) r).action t.hom).left) Eχ) 1 ((i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ)) (rationalChowReindex (by omega : (i + (b0.pair.dimension : ℤ) - (r : ℤ)) - ((1 : ℕ) : ℤ) = (i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ)) ((Classical.choose (equivariantChernOperations_compatible (K := k))) (b0.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action)) ((t.source.comparisons i).mixedDM b0) (stackFiniteLocallyFree_pullback ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack t.source.action)).left.vcomp (stackActionQuotientMap Tgrp t.source.stack (equivariantChowPoint (k := k) r).stack t.source.action (equivariantChowPoint (k := k) r).action t.hom).left) Eψ) 1 (i + (b0.pair.dimension : ℤ) - (r : ℤ)) (equivariantChowEval t.source i ha b0 x)))) =
          (rationalChowReindex (congrArg (· - ((1 : ℕ) : ℤ)) (by omega : (i + (b0.pair.dimension : ℤ) - (r : ℤ)) - ((1 : ℕ) : ℤ) = (i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ))) ((Classical.choose (equivariantChernOperations_compatible (K := k))) (b0.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action)) ((t.source.comparisons i).mixedDM b0) (stackFiniteLocallyFree_pullback ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack t.source.action)).left.vcomp (stackActionQuotientMap Tgrp t.source.stack (equivariantChowPoint (k := k) r).stack t.source.action (equivariantChowPoint (k := k) r).action t.hom).left) Eχ) 1 ((i + (b0.pair.dimension : ℤ) - (r : ℤ)) - ((1 : ℕ) : ℤ)) ((Classical.choose (equivariantChernOperations_compatible (K := k))) (b0.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action)) ((t.source.comparisons i).mixedDM b0) (stackFiniteLocallyFree_pullback ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack t.source.action)).left.vcomp (stackActionQuotientMap Tgrp t.source.stack (equivariantChowPoint (k := k) r).stack t.source.action (equivariantChowPoint (k := k) r).action t.hom).left) Eψ) 1 (i + (b0.pair.dimension : ℤ) - (r : ℤ)) (equivariantChowEval t.source i ha b0 x)))) :=
        ordinaryChernFamily_reindex _ _ 1 _ _
      have step2 : ((Classical.choose (equivariantChernOperations_compatible (K := k))) (b0.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action)) ((t.source.comparisons i).mixedDM b0) (stackFiniteLocallyFree_pullback ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack t.source.action)).left.vcomp (stackActionQuotientMap Tgrp t.source.stack (equivariantChowPoint (k := k) r).stack t.source.action (equivariantChowPoint (k := k) r).action t.hom).left) Eψ) 1 ((i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ)) (rationalChowReindex (by omega : (i + (b0.pair.dimension : ℤ) - (r : ℤ)) - ((1 : ℕ) : ℤ) = (i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ)) ((Classical.choose (equivariantChernOperations_compatible (K := k))) (b0.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action)) ((t.source.comparisons i).mixedDM b0) (stackFiniteLocallyFree_pullback ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack t.source.action)).left.vcomp (stackActionQuotientMap Tgrp t.source.stack (equivariantChowPoint (k := k) r).stack t.source.action (equivariantChowPoint (k := k) r).action t.hom).left) Eχ) 1 (i + (b0.pair.dimension : ℤ) - (r : ℤ)) (equivariantChowEval t.source i ha b0 x)))) =
          (rationalChowReindex (congrArg (· - ((1 : ℕ) : ℤ)) (by omega : (i + (b0.pair.dimension : ℤ) - (r : ℤ)) - ((1 : ℕ) : ℤ) = (i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ))) ((Classical.choose (equivariantChernOperations_compatible (K := k))) (b0.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action)) ((t.source.comparisons i).mixedDM b0) (stackFiniteLocallyFree_pullback ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack t.source.action)).left.vcomp (stackActionQuotientMap Tgrp t.source.stack (equivariantChowPoint (k := k) r).stack t.source.action (equivariantChowPoint (k := k) r).action t.hom).left) Eψ) 1 ((i + (b0.pair.dimension : ℤ) - (r : ℤ)) - ((1 : ℕ) : ℤ)) ((Classical.choose (equivariantChernOperations_compatible (K := k))) (b0.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action)) ((t.source.comparisons i).mixedDM b0) (stackFiniteLocallyFree_pullback ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack t.source.action)).left.vcomp (stackActionQuotientMap Tgrp t.source.stack (equivariantChowPoint (k := k) r).stack t.source.action (equivariantChowPoint (k := k) r).action t.hom).left) Eχ) 1 (i + (b0.pair.dimension : ℤ) - (r : ℤ)) (equivariantChowEval t.source i ha b0 x)))) :=
        ordinaryChernFamily_reindex _ _ 1 _ _
      refine Eq.trans (congrArg (fun φ => rationalChowReindex (by omega : ((i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ)) - ((1 : ℕ) : ℤ) = ((i - ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ)) (φ (rationalChowReindex (by omega : (i + (b0.pair.dimension : ℤ) - (r : ℤ)) - ((1 : ℕ) : ℤ) = (i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ)) ((Classical.choose (equivariantChernOperations_compatible (K := k))) (b0.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action)) ((t.source.comparisons i).mixedDM b0) (stackFiniteLocallyFree_pullback ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack t.source.action)).left.vcomp (stackActionQuotientMap Tgrp t.source.stack (equivariantChowPoint (k := k) r).stack t.source.action (equivariantChowPoint (k := k) r).action t.hom).left) Eψ) 1 (i + (b0.pair.dimension : ℤ) - (r : ℤ)) (equivariantChowEval t.source i ha b0 x))))) hχ01) ?_
      refine Eq.trans (congrArg _ step1) ?_
      refine Eq.trans (rationalChowReindex_trans_apply (congrArg (· - ((1 : ℕ) : ℤ)) (by omega : (i + (b0.pair.dimension : ℤ) - (r : ℤ)) - ((1 : ℕ) : ℤ) = (i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ))) (by omega : ((i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ)) - ((1 : ℕ) : ℤ) = ((i - ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ)) _) ?_
      refine Eq.trans (congrArg _ (equivariantChernOperations_one_commute _ _ _ _ hFχ0 hFψ0 _ _)) ?_
      refine Eq.trans (rationalChowReindex_trans_apply (congrArg (· - ((1 : ℕ) : ℤ)) (by omega : (i + (b0.pair.dimension : ℤ) - (r : ℤ)) - ((1 : ℕ) : ℤ) = (i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ))) (by omega : ((i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ)) - ((1 : ℕ) : ℤ) = ((i - ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ)) _).symm ?_
      refine Eq.trans (congrArg _ step2.symm) ?_
      exact congrArg (fun φ => rationalChowReindex (by omega : ((i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ)) - ((1 : ℕ) : ℤ) = ((i - ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ)) (φ (rationalChowReindex (by omega : (i + (b0.pair.dimension : ℤ) - (r : ℤ)) - ((1 : ℕ) : ℤ) = (i - ((1 : ℕ) : ℤ)) + (b0.pair.dimension : ℤ) - (r : ℤ)) ((Classical.choose (equivariantChernOperations_compatible (K := k))) (b0.mixed (stackActionQuotientForget Tgrp t.source.stack t.source.action)) ((t.source.comparisons i).mixedDM b0) (stackFiniteLocallyFree_pullback ((b0.toQuotient (stackActionQuotientForget Tgrp t.source.stack t.source.action)).left.vcomp (stackActionQuotientMap Tgrp t.source.stack (equivariantChowPoint (k := k) r).stack t.source.action (equivariantChowPoint (k := k) r).action t.hom).left) Eχ) 1 (i + (b0.pair.dimension : ℤ) - (r : ℤ)) (equivariantChowEval t.source i ha b0 x))))) hψ01.symm
    have stepψ := equivariantChowChernClass_apply_lof_of_rank_one Eψ t i ha b0 hb1 x
    have stepχ := equivariantChowChernClass_apply_lof_of_rank_one Eχ t (i - ((1 : ℕ) : ℤ)) ha b1 hb0₁ yψ
    have stepχ' := equivariantChowChernClass_apply_lof_of_rank_one Eχ t i ha b0 hb1 x
    have stepψ' := equivariantChowChernClass_apply_lof_of_rank_one Eψ t (i - ((1 : ℕ) : ℤ)) ha b1 hb0₁ yχ
    rw [stepψ, stepχ, stepχ', stepψ', hevalψ, hevalχ]
    exact congrArg (fun w => inc[t.source, (i - ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)]
      ((equivariantChowEval t.source ((i - ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) ha
          ⟨b1.codim, hb0₁, b1.pair, b1.classifying, b1.classifies⟩).symm w)) hfinal
  · haveI := equivariantChowGroup_subsingleton t.source i ha
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx, map_zero (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup t.source v) i)]
    refine Eq.trans (congrArg _ (map_zero ((equivariantChowChernClass (equivariantChowPoint (k := k) r) Eψ 1).val t))) ?_
    refine Eq.trans (map_zero ((equivariantChowChernClass (equivariantChowPoint (k := k) r) Eχ 1).val t)) ?_
    refine Eq.trans (map_zero ((equivariantChowChernClass (equivariantChowPoint (k := k) r) Eψ 1).val t)).symm ?_
    exact (congrArg _ (map_zero ((equivariantChowChernClass (equivariantChowPoint (k := k) r) Eχ 1).val t))).symm

end HodgeAtoms.Stack
