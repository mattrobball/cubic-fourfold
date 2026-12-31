module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.finite_splitting
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.chow_splitting
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.open_quotient
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.mixed_proper

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonObj Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

universe u
variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Sum the open restrictions of a Chow class along proper open immersions presenting a finite clopen partition. -/
theorem rationalChow_eq_sum_open {J : Type} [Fintype J]
    {X : StackOver (Spec (CommRingCat.of k))} (hX : IsSeparatedDMFiniteType X)
    (part : ConePresentationPartition X J) (Z : J → StackOver (Spec (CommRingCat.of k)))
    (hZ : ∀ i, IsSeparatedDMFiniteType (Z i)) (f : ∀ i, StackOver.Hom (Z i) X)
    (hff : ∀ i b, ((f i).left.app b).toFunctor.Full ∧ ((f i).left.app b).toFunctor.Faithful)
    (hi : ∀ i, representableOpenImmersion X.X.toSchPseudofunctor (Z i).X.toSchPseudofunctor
      (f i).left)
    (hp : ∀ i, IsProperMorphismDMStacks (hZ i) hX (f i))
    (hmem : ∀ (i : J) (T : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      (∃ w, Nonempty (((f i).left.app ⟨op T⟩).toFunctor.obj w ≅ x)) ↔
        (part.piece i).objects.prop ⟨op T⟩ x) (d : ℤ) (x : rationalChowGroup X.X d) :
    x = ∑ i, chowProperPushforward k d (hZ i) hX (f i) (hp i)
      (openChowRestriction (hZ i) hX (f i) (hi i) d x) := by
  classical
  have hW : ∀ i, IsSeparatedDMFiniteType ((part.piece i).toStackOver X) :=
    fun i => isSeparatedDMFiniteType_closedSubstack X hX _
  have hq : ∀ i, IsProperMorphismDMStacks (hW i) hX ((part.piece i).inclusionOver X) :=
    fun i => closedSubstack_inclusionOver_isProper hX _ (hW i)
  have hl : ∀ i (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : (Z i).X.toSchPseudofunctor.obj T),
      (part.piece i).objects.prop T (((f i).left.app T).toFunctor.obj w) :=
    fun i T w => (hmem i T.as.unop _).mp ⟨w, ⟨Iso.refl _⟩⟩
  let e : ∀ i, StackOver.Hom (Z i) ((part.piece i).toStackOver X) :=
    fun i => (part.piece i).liftOverStack (f i) (hl i)
  have he : ∀ i, (e i).left.IsFiberwiseEquiv := fun i =>
    (part.piece i).liftOverStack_isFiberwiseEquiv (f i) (hl i) (fun T => (hff i T).1)
      (fun T => (hff i T).2) (fun T x hx => (hmem i T.as.unop x).mpr hx)
  have hE := fun i => equiv_isProper_flat_pureDimensionZero (hZ i) (hW i) (e i) (he i)
  have hcomp : ∀ i z, chowProperPushforward k d (hZ i) hX (f i) (hp i) z =
      chowProperPushforward k d (hW i) hX ((part.piece i).inclusionOver X) (hq i)
        (chowProperPushforward k d (hZ i) (hW i) (e i) (hE i).1 z) := fun i z =>
    chowProperPushforward_of_comp_eq (hZ i) (hW i) hX d (e i) ((part.piece i).inclusionOver X) (f i)
      (CategoryTheory.Over.OverMorphism.ext
        (ClosedSubstack.liftOverStack_comp (part.piece i) (f i) (hl i))) _ _ _ z
  refine (rationalChow_eq_sum_partition hX part hW hq d x).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [hcomp]
  apply congrArg
  have a := representableOpenImmersion_flat_pure_zero _ (part.isOpen i)
  have b := representableOpenImmersion_flat_pure_zero _ (hi i)
  rw [openChowRestriction_apply, openChowRestriction_apply, chowProperPushforward_reindex]
  exact congrArg (rationalChowReindex (Int.add_zero d))
    (rationalChowFlatPullback_eq_pushforward_of_equiv (hZ i) (hW i) hX (e i) (he i) (hE i).1
      ((part.piece i).inclusionOver X) (f i)
      ⟨eqToIso (ClosedSubstack.liftOverStack_comp (part.piece i) (f i) (hl i))⟩ a.1 b.1 0 a.2 b.2 d x)

/-- Equality with open restrictions at a common stable pair gives a decomposition by equivariant pushforwards. -/
theorem equivariantChow_eq_sum_open
    {I : Type} [DecidableEq I] [Fintype I] (F : AffineEquivariantDMStack k r)
    (Z : I → AffineEquivariantDMStack k r) (f : ∀ s, (Z s).action.action ⟶ F.action.action)
    (hf : ∀ s, IsProperMorphismDMStacks (Z s).isDM F.isDM
      (coherentActionUnderlyingMap Tgrp (Z s).stack (Z s).action F.stack F.action (f s)))
    (ho : ∀ s, representableOpenImmersion _ _
      (coherentActionUnderlyingMap Tgrp (Z s).stack (Z s).action F.stack F.action (f s)).left)
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (hZ : ∀ s, Nonempty (GeometricPoint (Z s).toStackOver.X))
    (i : ℤ) (x : EquivariantChowGroup F i) (y : ∀ s, EquivariantChowGroup (Z s) i)
    (hpart : ∀ (a : EdidinGrahamStablePair (K := k) r i F.toStackOver.chowDimension),
      let X := a.mixed (stackActionQuotientForget Tgrp F.stack F.action)
      ∃ part : ConePresentationPartition X I, ∀ (s : I) (T : Scheme.{u})
        (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
        (∃ w, Nonempty (((stackActionMixedQuotientMapAlong Tgrp (Z s).stack (Z s).action
          a.classifying F.stack F.action (f s)).left.app ⟨op T⟩).toFunctor.obj w ≅ x)) ↔
          (part.piece s).objects.prop ⟨op T⟩ x) :
    ∀ (_hres : ∀ (a : EdidinGrahamStablePair (K := k) r i F.toStackOver.chowDimension)
        (s : I) (hs : (Z s).toStackOver.chowDimension - i < (a.codim : ℤ)),
        let b : EdidinGrahamStablePair (K := k) r i (Z s).toStackOver.chowDimension :=
          ⟨a.codim, hs, a.pair, a.classifying, a.classifies⟩
        let m := stackActionMixedQuotientMapAlong Tgrp (Z s).stack (Z s).action a.classifying
          F.stack F.action (f s)
        ∀ hi : representableOpenImmersion _ _ m.left,
          openChowRestriction (((Z s).comparisons i).mixedDM b) ((F.comparisons i).mixedDM a)
            m hi _ (x.val a) = (y s).val b),
      x = ∑ s, equivariantChowPushforward (Z s) F (f s) (hf s) i (y s) := by
  intro hres
  let bound := fun s => ((Z s).toStackOver.chowDimension - i).toNat
  obtain ⟨a, ha⟩ := exists_stablePair_codim_gt (k := k) (r := r) i F.toStackOver.chowDimension
    ((Finset.univ.sup bound : ℕ) : ℤ)
  have hb : ∀ s, (Z s).toStackOver.chowDimension - i < (a.codim : ℤ) := by
    intro s
    have h : ((Z s).toStackOver.chowDimension - i).toNat ≤ Finset.univ.sup bound :=
      Finset.le_sup (f := bound) (Finset.mem_univ s)
    omega
  let b : ∀ s, EdidinGrahamStablePair (K := k) r i (Z s).toStackOver.chowDimension :=
    fun s => ⟨a.codim, hb s, a.pair, a.classifying, a.classifies⟩
  let X := a.mixed (stackActionQuotientForget Tgrp F.stack F.action)
  let Y := fun s => (b s).mixed (stackActionQuotientForget Tgrp (Z s).stack (Z s).action)
  let m : ∀ s, StackOver.Hom (Y s) X := fun s =>
    stackActionMixedQuotientMapAlong Tgrp (Z s).stack (Z s).action a.classifying F.stack F.action (f s)
  have hX : IsSeparatedDMFiniteType X := (F.comparisons i).mixedDM a
  have hY : ∀ s, IsSeparatedDMFiniteType (Y s) := fun s => ((Z s).comparisons i).mixedDM (b s)
  have hm : ∀ s, IsProperMorphismDMStacks (hY s) hX (m s) := fun s =>
    isProperMorphismDMStacks_stackActionMixedQuotientMapAlong Tgrp (Z s).stack (Z s).action
      a.classifying F.stack F.action (f s) (Z s).isDM F.isDM (hY s) hX (hf s)
  have hi : ∀ s, representableOpenImmersion X.X.toSchPseudofunctor
      (Y s).X.toSchPseudofunctor (m s).left := fun s =>
    representableOpenImmersion_of_twoCartesian
      (isTwoCartesian_swap (mixedQuotientMap_isTwoCartesian (Z s) F (f s) a))
      (representableOpenImmersion_equivariantQuotientMap (f s) (ho s))
  have hff : ∀ s t, ((m s).left.app t).toFunctor.Full ∧ ((m s).left.app t).toFunctor.Faithful :=
    fun s t => (representableOpenImmersion_fibre_fullyFaithful (m s).left (hi s) t.as.unop).symm
  let d := i + a.pair.dimension - r
  obtain ⟨part, hmem⟩ := hpart a
  let E : EquivariantChowGroup F i ≃ₗ[ℚ] rationalChowGroup X.X d := equivariantChowEval F i hF a
  let U : ∀ s, EquivariantChowGroup (Z s) i ≃ₗ[ℚ] rationalChowGroup (Y s).X d :=
    fun s => equivariantChowEval (Z s) i (hZ s) (b s)
  have he : ∀ s z, E (equivariantChowPushforward (Z s) F (f s) (hf s) i z) =
      chowProperPushforward k d (hY s) hX (m s) (hm s) (U s z) := by
    intro s z
    have hstable : F.toStackOver.chowDimension - i < ((b s).codim : ℤ) := a.stableRange
    rw [equivariantChowPushforward_atAnyStablePair (Z s) F (f s) (hf s) i (hZ s) hF (b s) hstable]
    exact equivariantChowPushforwardAtStablePair_eval (Z s) F (f s) (hf s) i (hZ s) hF (b s)
      hstable (hY s) hX (hm s) z
  apply E.injective
  rw [map_sum]
  refine (rationalChow_eq_sum_open hX part Y hY m hff hi hm hmem d (E x)).trans
    (Finset.sum_congr rfl fun s _ => ?_)
  rw [he]
  exact congrArg (chowProperPushforward k d (hY s) hX (m s) (hm s)) (hres a s (hb s) (hi s))

end HodgeAtoms.Stack
