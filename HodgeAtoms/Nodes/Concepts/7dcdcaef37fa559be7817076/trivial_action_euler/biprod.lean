module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod.transport
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.api
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_a_zero_identity
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

/-- Localized cap is multiplicative in the operational class. -/
theorem localizedEquivariantChowCap_mul (X : AffineEquivariantDMStack k r)
    (a b : equivariantOperationalChowRing X) :
    localizedEquivariantChowCap X (a * b) =
      localizedEquivariantChowCap X a * localizedEquivariantChowCap X b := by
  apply LinearMap.ext
  intro z
  induction z using LocalizedEquivariantChow.inductionOn with
  | tmul coeff x =>
    rw [localizedEquivariantChowCap_tmul]
    simp only [Module.End.mul_apply, localizedEquivariantChowCap_tmul]
    congr 1
  | add z₁ z₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]

/-- Degree-zero equivariant Chern cap of a constant-rank bundle is the identity. -/
theorem localizedEquivariantChernCap_zero (X : AffineEquivariantDMStack k r)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X) (n : ℕ)
    (hE : ∀ x, ∀ t : x.base, (E.pullback x).rank t = n) :
    localizedEquivariantChernCap X E 0 = 1 := by
  apply LinearMap.ext
  intro z
  induction z using LocalizedEquivariantChow.inductionOn with
  | tmul coeff x =>
    rw [localizedEquivariantChernCap_eq, localizedEquivariantChowCap_tmul]
    simp only [Module.End.one_apply]
    congr 1
    have hcap : equivariantOpCap X ⟨_, equivariantOperationalChowClass_mem_ring X
          ((0 : ℕ) : ℤ) (equivariantChowChernClass X E 0)⟩ x =
        (equivariantChowChernClass X E 0).val
          (EquivariantChowTest.mk X (𝟙 X.action.action)) x := rfl
    rw [hcap]
    clear hcap
    induction x using DirectSum.induction_on with
    | zero =>
      exact map_zero _
    | of i γ =>
      by_cases hX : Nonempty (GeometricPoint X.toStackOver.X)
      · let d := X.toStackOver.chowDimension
        let c : ℕ := (d - i + 1).toNat
        have hc0 : d - i < (c : ℤ) := by omega
        let bp : EdidinGrahamStablePair (K := k) r i d := mkStandardStablePair i d c hc0
        have hbp : d - (i - ((0 : ℕ) : ℤ)) < (bp.codim : ℤ) := by
          change d - (i - ((0 : ℕ) : ℤ)) < (c : ℤ); omega
        let idTest : EquivariantChowTest X := EquivariantChowTest.mk X (𝟙 X.action.action)
        have hspec := Classical.choose_spec (equivariantChowChernClass_exists X E 0)
          idTest i hX bp hbp γ
        simp only [equivariantChowChernClass_eq_choose]
        erw [hspec]
        have hrankF : ∀ (y : (bp.mixed (stackActionQuotientForget _ X.stack
              X.action)).X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
            ((stackFiniteLocallyFree_pullback
              ((bp.toQuotient (stackActionQuotientForget _ X.stack X.action)).left.vcomp
                (stackActionQuotientMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
                  X.stack X.stack X.action X.action (𝟙 X.action.action)).left) E).pullback
              y).rank t = n :=
          fun y t => stackFiniteLocallyFree_pullback_rank _ _ _ hE y t
        have hord' := (Classical.choose_spec
            (equivariantChernOperations_compatible (K := k))).1
          (bp.mixed (stackActionQuotientForget _ X.stack X.action))
          ((X.comparisons i).mixedDM bp)
          (stackFiniteLocallyFree_pullback
            ((bp.toQuotient (stackActionQuotientForget _ X.stack X.action)).left.vcomp
              (stackActionQuotientMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
                X.stack X.stack X.action X.action (𝟙 X.action.action)).left) E)
          0 (i + (bp.pair.dimension : ℤ) - (r : ℤ)) n hrankF
        erw [hord']
        have hz := chernOperationsPart3AZeroIdentity
          (bp.mixed (stackActionQuotientForget _ X.stack X.action))
          ((X.comparisons i).mixedDM bp)
          (stackFiniteLocallyFree_pullback
            ((bp.toQuotient (stackActionQuotientForget _ X.stack X.action)).left.vcomp
              (stackActionQuotientMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
                X.stack X.stack X.action X.action (𝟙 X.action.action)).left) E)
          n hrankF (i + (bp.pair.dimension : ℤ) - (r : ℤ))
          (equivariantChowEval X i hX bp γ)
        have eproof : rationalChowGroup
              (bp.mixed (stackActionQuotientForget _ X.stack X.action)).X
              ((i - ((0 : ℕ) : ℤ)) + (bp.pair.dimension : ℤ) - (r : ℤ)) =
            rationalChowGroup
              (bp.mixed (stackActionQuotientForget _ X.stack X.action)).X
              (i + (bp.pair.dimension : ℤ) - (r : ℤ)) :=
          congrArg _ (by omega)
        erw [inc_eval_symm_cast_of_codim X hX (show i = i - ((0 : ℕ) : ℤ) by simp)
          ⟨bp.codim, by change d - i < (c : ℤ); omega, bp.pair, bp.classifying,
            bp.classifies⟩
          ⟨bp.codim, hbp, bp.pair, bp.classifying, bp.classifies⟩
          rfl HEq.rfl HEq.rfl eproof]
        erw [cast_rationalChowReindex_of_eq eproof _
          (show (i + (bp.pair.dimension : ℤ) - (r : ℤ)) - ((0 : ℕ) : ℤ) =
            i + (bp.pair.dimension : ℤ) - (r : ℤ) by omega)]
        have hcast : rationalChowReindex (X :=
              (bp.mixed (stackActionQuotientForget _ X.stack X.action)).X)
              (show (i + (bp.pair.dimension : ℤ) - (r : ℤ)) - ((0 : ℕ) : ℤ) =
                i + (bp.pair.dimension : ℤ) - (r : ℤ) by omega)
              (chernOperationsDMStacks
                (bp.mixed (stackActionQuotientForget _ X.stack X.action))
                ((X.comparisons i).mixedDM bp)
                (stackFiniteLocallyFree_pullback
                  ((bp.toQuotient (stackActionQuotientForget _ X.stack X.action)).left.vcomp
                    (stackActionQuotientMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
                      X.stack X.stack X.action X.action (𝟙 X.action.action)).left) E)
                n hrankF 0 (i + (bp.pair.dimension : ℤ) - (r : ℤ))
                (equivariantChowEval X i hX bp γ)) =
            equivariantChowEval X i hX bp γ := by
          have hDM : chernOperationsDMStacks
                (bp.mixed (stackActionQuotientForget _ X.stack X.action))
                ((X.comparisons i).mixedDM bp)
                (stackFiniteLocallyFree_pullback
                  ((bp.toQuotient (stackActionQuotientForget _ X.stack X.action)).left.vcomp
                    (stackActionQuotientMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
                      X.stack X.stack X.action X.action (𝟙 X.action.action)).left) E)
                n hrankF 0 (i + (bp.pair.dimension : ℤ) - (r : ℤ))
                (equivariantChowEval X i hX bp γ) =
              cast (congrArg _
                (show (i + (bp.pair.dimension : ℤ) - (r : ℤ)) =
                  (i + (bp.pair.dimension : ℤ) - (r : ℤ)) - ((0 : ℕ) : ℤ) by omega))
                (equivariantChowEval X i hX bp γ) :=
            eq_cast_iff_heq.mpr (cast_eq_iff_heq.mp hz)
          rw [hDM, rationalChowReindex_eq_rec]
          have key : ∀ {a b : ℤ} (h1 : a = b) (h2 : b = a)
              (y : rationalChowGroup
                (bp.mixed (stackActionQuotientForget _ X.stack X.action)).X b),
              h1 ▸ cast (congrArg _ h2) y = y := by
            intro a b h1 h2 y
            subst h1
            rfl
          exact key _ (show (i + (bp.pair.dimension : ℤ) - (r : ℤ)) =
            (i + (bp.pair.dimension : ℤ) - (r : ℤ)) - ((0 : ℕ) : ℤ) by omega) _
        have hfinal : (equivariantChowEval X i hX ⟨bp.codim, by
              change d - i < (c : ℤ); omega, bp.pair, bp.classifying, bp.classifies⟩).symm
              (rationalChowReindex (X :=
                (bp.mixed (stackActionQuotientForget _ X.stack X.action)).X)
                (show (i + (bp.pair.dimension : ℤ) - (r : ℤ)) - ((0 : ℕ) : ℤ) =
                  i + (bp.pair.dimension : ℤ) - (r : ℤ) by omega)
                (chernOperationsDMStacks
                  (bp.mixed (stackActionQuotientForget _ X.stack X.action))
                  ((X.comparisons i).mixedDM bp)
                  (stackFiniteLocallyFree_pullback
                    ((bp.toQuotient (stackActionQuotientForget _ X.stack X.action)).left.vcomp
                      (stackActionQuotientMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
                        X.stack X.stack X.action X.action (𝟙 X.action.action)).left) E)
                  n hrankF 0 (i + (bp.pair.dimension : ℤ) - (r : ℤ))
                  (equivariantChowEval X i hX bp γ))) = γ := by
          rw [hcast, LinearEquiv.symm_apply_apply]
        exact congrArg _ hfinal
      · have hγ : γ = 0 := by
          have hbot : EquivariantChowGroup X i = ⊥ := by
            simp [EquivariantChowGroup, hX]
          exact Subtype.ext ((Submodule.eq_bot_iff _).mp hbot γ.val γ.2)
        subst hγ
        erw [show ((DirectSum.of (fun i => ↥(EquivariantChowGroup X i)) i)
            (0 : ↥(EquivariantChowGroup X i))) = 0 from DFinsupp.single_zero i, map_zero]
        rfl
    | add x y ihx ihy =>
      exact (map_add _ x y).trans (congrArg₂ _ ihx ihy)
  | add z₁ z₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]

/-- Top Chern cap of a foldr direct sum is the foldr product of the top caps. -/
theorem localizedTopChernCap_foldr_biprod (X : AffineEquivariantDMStack k r)
    (L : List (StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X × ℕ))
    (hrank : ∀ q ∈ L, ∀ x, ∀ t : x.base, (q.1.pullback x).rank t = q.2) :
    localizedEquivariantChernCap X
        ((L.map Prod.fst).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _))
        (L.map Prod.snd).sum =
      (L.map (fun q => localizedEquivariantChernCap X q.1 q.2)).foldr (· * ·) 1 := by
  have rank_key : ∀ L : List (StackFiniteLocallyFreeModule (stackActionQuotient
        (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X × ℕ),
      (∀ q ∈ L, ∀ x, ∀ t : x.base, (q.1.pullback x).rank t = q.2) →
      ∀ x, ∀ t : x.base,
        ((((L.map Prod.fst).foldr stackFiniteLocallyFree_biprod
          (stackFiniteLocallyFree_zero _))).pullback x).rank t = (L.map Prod.snd).sum := by
    intro L
    induction L with
    | nil =>
      intro _ x t
      simp only [List.map_nil, List.foldr_nil, List.sum_nil]
      exact (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mp
        (stackFiniteLocallyFree_zero_pullback_obj_isZero x) t
    | cons q L ih =>
      intro hq x t
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      change ((q.1.pullback x) ⊞
        ((((L.map Prod.fst).foldr stackFiniteLocallyFree_biprod
          (stackFiniteLocallyFree_zero _))).pullback x)).rank t =
        q.2 + (L.map Prod.snd).sum
      rw [FiniteLocallyFreeSheaf.rank_biprod_apply,
        hq q List.mem_cons_self x t,
        ih (fun q' hq' => hq q' (List.mem_cons_of_mem q hq')) x t]
  induction L with
  | nil =>
    simp only [List.map_nil, List.foldr_nil, List.sum_nil]
    exact localizedEquivariantChernCap_zero X _ 0
      (fun x t => (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mp
        (stackFiniteLocallyFree_zero_pullback_obj_isZero x) t)
  | cons q L ih =>
    have hq : ∀ x, ∀ t : x.base, (q.1.pullback x).rank t = q.2 :=
      fun x t => hrank q (List.mem_cons_self) x t
    have hL : ∀ q' ∈ L, ∀ x, ∀ t : x.base, (q'.1.pullback x).rank t = q'.2 :=
      fun q' hq' => hrank q' (List.mem_cons_of_mem q hq')
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rw [localizedTopChernCap_biprod X q.1 _ q.2 _ hq
      (rank_key L hL), ih hL]

end HodgeAtoms.Stack
