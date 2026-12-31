module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.torsor_compat
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.torsor_flat
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.torsor_lift
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.stage_independence
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.chow_degree_transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.pasted
import StacksFrontier.CategoryTheory.TwoFibreProduct.Cancellation

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
set_option quotPrecheck false in
local notation "Q" W:max => stackActionQuotient Tgrp (W).stack (W).action
set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget Tgrp (W).stack (W).action

/-- Evaluation at a single stage detects equality over equal degrees. -/
theorem flatTorsorComp_heq_of_eval (Z : AffineEquivariantDMStack k r)
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X)) {a b : ℤ} (e : a = b)
    (p : EdidinGrahamStablePair (K := k) r a Z.toStackOver.chowDimension)
    (hb : Z.toStackOver.chowDimension - b < p.codim)
    (u : EquivariantChowGroup Z a) (v : EquivariantChowGroup Z b)
    (h : equivariantChowEval Z b hZ ⟨p.codim, hb, p.pair, p.classifying, p.classifies⟩ v =
      rationalChowReindex (show a + (p.pair.dimension : ℤ) - (r : ℤ) =
        b + (p.pair.dimension : ℤ) - (r : ℤ) by omega) (equivariantChowEval Z a hZ p u)) :
    HEq u v := by
  subst e
  exact heq_of_eq ((equivariantChowEval Z a hZ p).injective
    (h.trans (rationalChowReindex_self _ _))).symm

/-- The pullback along the mixed projection, followed by `f`, equals the pullback along the
mixed map of the value at `b`, up to reindexing. -/
theorem flatTorsorComp_mid (X : AffineEquivariantDMStack k r) (i : ℤ)
    (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension)
    (b : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension)
    {Z : StackOver S} (hZ : IsSeparatedDMFiniteType Z)
    {P : StackOver S} (hP : IsSeparatedDMFiniteType P)
    (f : StackOver.Hom Z (a.mixed (qMap X))) (hf : IsFlatMorphismDMStacks f.left)
    (s : ℕ) (df : IsPureRelativeDimensionDMStacks f.left s)
    (p_bW : StackOver.Hom P Z) (hpflat : IsFlatMorphismDMStacks p_bW.left)
    (hpdim : IsPureRelativeDimensionDMStacks p_bW.left b.pair.dimension)
    (mixedMap : StackOver.Hom P (b.mixed (qMap X)))
    (hmflat : IsFlatMorphismDMStacks mixedMap.left)
    (hmdim : IsPureRelativeDimensionDMStacks mixedMap.left (a.pair.dimension + s))
    (lift : StackOver.Hom P (a.common b (qMap X)))
    (cell1 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := P.X.toSchPseudofunctor) (G := (a.mixed (qMap X)).X.toSchPseudofunctor))
      (p_bW.left ≫ f.left) (lift.left ≫ (a.commonFst b (qMap X)).left))
    (cell2 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := P.X.toSchPseudofunctor) (G := (b.mixed (qMap X)).X.toSchPseudofunctor))
      (lift.left ≫ (a.commonSnd b (qMap X)).left) mixedMap.left)
    (hliftflat : IsFlatMorphismDMStacks lift.left)
    (hliftdim : IsPureRelativeDimensionDMStacks lift.left s)
    (x : EquivariantChowGroup X i) :
    rationalChowFlatPullback hP hZ p_bW hpflat b.pair.dimension hpdim
        (i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ))
        (rationalChowFlatPullback hZ ((X.comparisons i).mixedDM a) f hf s df _
          (equivariantChowEval X i hX a x)) =
      rationalChowReindex (X := P.X)
        (show (i + (b.pair.dimension : ℤ) - (r : ℤ)) + ((a.pair.dimension + s : ℕ) : ℤ) =
          (i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ)) + (b.pair.dimension : ℤ) by omega)
        (rationalChowFlatPullback hP ((X.comparisons i).mixedDM b) mixedMap hmflat
          (a.pair.dimension + s) hmdim (i + (b.pair.dimension : ℤ) - (r : ℤ))
          (equivariantChowEval X i hX b x)) := by
  set C := X.comparisons i with hCdef
  have hsqcomm := rationalChowFlatPullback_square_comm hP (C.comparisonDM a b) hZ
    (C.mixedDM a) lift p_bW (a.commonFst b (qMap X)) f cell1.symm s b.pair.dimension
    hliftflat hliftdim (C.fstFlat a b) (C.fstDim a b)
    (show IsFlatMorphismDMStacks p_bW.left from hpflat)
    (show IsPureRelativeDimensionDMStacks p_bW.left b.pair.dimension from hpdim)
    hf df (i + (a.pair.dimension : ℤ) - (r : ℤ)) (equivariantChowEval X i hX a x)
  have hevalcommon : rationalChowFlatPullback (C.comparisonDM a b) (C.mixedDM a)
        (a.commonFst b (qMap X)) (C.fstFlat a b) b.pair.dimension (C.fstDim a b) _
        (equivariantChowEval X i hX a x) =
      rationalChowReindex (by ring)
        (rationalChowFlatPullback (C.comparisonDM a b) (C.mixedDM b)
          (a.commonSnd b (qMap X)) (C.sndFlat a b) a.pair.dimension (C.sndDim a b) _
          (equivariantChowEval X i hX b x)) :=
    equivariantChowEval_common X i hX a b x
  obtain ⟨hcomp2flat, hcomp2dim, hcomp2⟩ := rationalChowFlatPullback_comp hP
    (C.comparisonDM a b) (C.mixedDM b) lift (a.commonSnd b (qMap X)) hliftflat
    (C.sndFlat a b) s a.pair.dimension hliftdim (C.sndDim a b)
    (i + (b.pair.dimension : ℤ) - (r : ℤ))
  have hiso2 : rationalChowFlatPullback hP (C.mixedDM b)
        (Over.homMk (lift.left ≫ (a.commonSnd b (qMap X)).left)
          (by rw [Category.assoc, Over.w (a.commonSnd b (qMap X)), Over.w lift]))
        hcomp2flat (a.pair.dimension + s) hcomp2dim (i + (b.pair.dimension : ℤ) - (r : ℤ))
        (equivariantChowEval X i hX b x) =
      rationalChowFlatPullback hP (C.mixedDM b) mixedMap hmflat
        (a.pair.dimension + s) hmdim (i + (b.pair.dimension : ℤ) - (r : ℤ))
        (equivariantChowEval X i hX b x) :=
    LinearMap.congr_fun (dmFlatPullbackIsoInvariance hP (C.mixedDM b) _ mixedMap cell2
      hcomp2flat hmflat (a.pair.dimension + s) hcomp2dim hmdim _) _
  have hmid : rationalChowFlatPullback hP hZ p_bW
        (show IsFlatMorphismDMStacks p_bW.left from hpflat) b.pair.dimension
        (show IsPureRelativeDimensionDMStacks p_bW.left b.pair.dimension from hpdim)
        (i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ))
        (rationalChowFlatPullback hZ (C.mixedDM a) f hf s df _
          (equivariantChowEval X i hX a x)) =
      rationalChowReindex (X := P.X)
        (show (i + (b.pair.dimension : ℤ) - (r : ℤ)) + ((a.pair.dimension + s : ℕ) : ℤ) =
          (i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ)) + (b.pair.dimension : ℤ) by omega)
        (rationalChowFlatPullback hP (C.mixedDM b) mixedMap hmflat
          (a.pair.dimension + s) hmdim _ (equivariantChowEval X i hX b x)) := by
    calc rationalChowFlatPullback hP hZ p_bW
          (show IsFlatMorphismDMStacks p_bW.left from hpflat) b.pair.dimension
          (show IsPureRelativeDimensionDMStacks p_bW.left b.pair.dimension from hpdim)
          (i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ))
          (rationalChowFlatPullback hZ (C.mixedDM a) f hf s df _
            (equivariantChowEval X i hX a x))
        = rationalChowReindex (X := P.X)
            (show ((i + (a.pair.dimension : ℤ) - (r : ℤ)) + (b.pair.dimension : ℤ)) +
                (s : ℤ) =
              (i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ)) +
                (b.pair.dimension : ℤ) by omega)
            (rationalChowFlatPullback hP (C.comparisonDM a b) lift hliftflat s hliftdim
              ((i + (a.pair.dimension : ℤ) - (r : ℤ)) + (b.pair.dimension : ℤ))
              (rationalChowFlatPullback (C.comparisonDM a b) (C.mixedDM a)
                (a.commonFst b (qMap X)) (C.fstFlat a b) b.pair.dimension (C.fstDim a b)
                (i + (a.pair.dimension : ℤ) - (r : ℤ)) (equivariantChowEval X i hX a x))) := by
          rw [hsqcomm, rationalChowReindex_trans]
          exact (rationalChowReindex_rfl _).symm.trans (rationalChowReindex_eq_proof _ _ _)
      _ = rationalChowReindex (X := P.X)
            (show ((i + (a.pair.dimension : ℤ) - (r : ℤ)) + (b.pair.dimension : ℤ)) +
                (s : ℤ) =
              (i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ)) +
                (b.pair.dimension : ℤ) by omega)
            (rationalChowFlatPullback hP (C.comparisonDM a b) lift hliftflat s hliftdim
              ((i + (a.pair.dimension : ℤ) - (r : ℤ)) + (b.pair.dimension : ℤ))
              (rationalChowReindex (by ring)
                (rationalChowFlatPullback (C.comparisonDM a b) (C.mixedDM b)
                  (a.commonSnd b (qMap X)) (C.sndFlat a b) a.pair.dimension (C.sndDim a b)
                  (i + (b.pair.dimension : ℤ) - (r : ℤ))
                  (equivariantChowEval X i hX b x)))) := by
          rw [hevalcommon]
      _ = rationalChowReindex (X := P.X)
            (show ((i + (b.pair.dimension : ℤ) - (r : ℤ)) +
                (a.pair.dimension : ℤ)) + (s : ℤ) =
              (i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ)) +
                (b.pair.dimension : ℤ) by omega)
            (rationalChowReindex (X := P.X)
              (show (i + (b.pair.dimension : ℤ) - (r : ℤ)) +
                  ((a.pair.dimension + s : ℕ) : ℤ) =
                ((i + (b.pair.dimension : ℤ) - (r : ℤ)) +
                  (a.pair.dimension : ℤ)) + (s : ℤ) by omega)
              (rationalChowFlatPullback hP (C.mixedDM b)
                (Over.homMk (lift.left ≫ (a.commonSnd b (qMap X)).left)
                  (by rw [Category.assoc, Over.w (a.commonSnd b (qMap X)), Over.w lift]))
                hcomp2flat (a.pair.dimension + s) hcomp2dim
                (i + (b.pair.dimension : ℤ) - (r : ℤ))
                (equivariantChowEval X i hX b x))) := by
          rw [rationalChowFlatPullback_reindex, ← hcomp2, rationalChowReindex_trans]
      _ = rationalChowReindex (X := P.X)
            (show (i + (b.pair.dimension : ℤ) - (r : ℤ)) +
                ((a.pair.dimension + s : ℕ) : ℤ) =
              (i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ)) +
                (b.pair.dimension : ℤ) by omega)
            (rationalChowFlatPullback hP (C.mixedDM b) mixedMap hmflat
              (a.pair.dimension + s) hmdim (i + (b.pair.dimension : ℤ) - (r : ℤ))
              (equivariantChowEval X i hX b x)) :=
          by rw [hiso2, rationalChowReindex_trans]
  exact hmid

/-- Let `Z` be the quotient of an equivariant stack `W` over `X`, and let `f` be a flat map from
`Z` to a mixed space of `X` over the map of action quotients. Then the pullback along `f` of the
value of a class corresponds to the equivariant flat pullback of the class to `W`. -/
theorem equivariantChowEval_flat_torsorComp (X : AffineEquivariantDMStack k r) (i : ℤ)
    (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension)
    (W : AffineEquivariantDMStack k r) (hW : Nonempty (GeometricPoint W.toStackOver.X))
    (π : W.action.action ⟶ X.action.action)
    {Z : StackOver S} (hZ : IsSeparatedDMFiniteType Z)
    (e : StackOver.Hom (Q W) Z)
    (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (f : StackOver.Hom Z (a.mixed (qMap X))) (hf : IsFlatMorphismDMStacks f.left)
    (s : ℕ) (df : IsPureRelativeDimensionDMStacks f.left s)
    (tri : Nonempty ((e.left ≫ f.left ≫ (a.toQuotient (qMap X)).left :
        (Q W).X.toSchPseudofunctor ⟶ (Q X).X.toSchPseudofunctor) ≅ equivariantQuotientMap W X π)) :
    ∃ (hg : IsFlatMorphismDMStacks
          (coherentActionUnderlyingMap Tgrp W.stack W.action X.stack X.action π).left)
      (dg : IsPureRelativeDimensionDMStacks
          (coherentActionUnderlyingMap Tgrp W.stack W.action X.stack X.action π).left
          (a.pair.dimension + s)),
      ∀ x : EquivariantChowGroup X i,
        HEq (torsorComp W Z hZ hW e he _
            (rationalChowFlatPullback hZ ((X.comparisons i).mixedDM a) f hf s df _
              (equivariantChowEval X i hX a x)))
          (equivariantChowFlatPullback W X π hg (a.pair.dimension + s) dg i x) := by
  obtain ⟨b, hb⟩ := exists_stablePair_codim_gt (k := k) (r := r) i X.toStackOver.chowDimension
    (max (W.toStackOver.chowDimension - (i + ((a.pair.dimension + s : ℕ) : ℤ)))
      (max (Z.chowDimension - (i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ)))
        (W.toStackOver.chowDimension -
          ((i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ)) + (r : ℤ)))))
  have hbWstable : W.toStackOver.chowDimension -
      (i + ((a.pair.dimension + s : ℕ) : ℤ)) < (b.codim : ℤ) := by omega
  have hbW0 : W.toStackOver.chowDimension -
      ((i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ)) + (r : ℤ)) < (b.codim : ℤ) := by omega
  have hbZ : Z.chowDimension - (i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ)) <
      (b.codim : ℤ) := by omega
  obtain ⟨hg, dg⟩ := torsorComp_flat_pure X i a W π hZ e he f hf s df tri
  refine ⟨hg, dg, fun x => ?_⟩
  set C := X.comparisons i with hCdef
  set bW : EdidinGrahamStablePair (K := k) r
      ((i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ)) + (r : ℤ))
      W.toStackOver.chowDimension :=
    ⟨b.codim, hbW0, b.pair, b.classifying, b.classifies⟩ with hbWdef
  set bW' : EdidinGrahamStablePair (K := k) r (i + ((a.pair.dimension + s : ℕ) : ℤ))
      W.toStackOver.chowDimension :=
    ⟨b.codim, hbWstable, b.pair, b.classifying, b.classifies⟩ with hbW'def
  set P : StackOver S := bW.mixed (qMap W) with hPdef
  let p_bW : StackOver.Hom P Z := Over.homMk ((bW.toQuotient (qMap W)).left ≫ e.left)
    (by rw [Category.assoc, Over.w e, Over.w (bW.toQuotient (qMap W))])
  let mixedMap := stackActionMixedQuotientMapAlong Tgrp W.stack W.action b.classifying X.stack X.action π
  obtain ⟨lift, ⟨cell1⟩, ⟨cell2⟩, hliftflat, hliftdim⟩ :=
    flatTorsorComp_lift_exists X i a W π e he f tri b _ hbW0 s hf df
  have hP : IsSeparatedDMFiniteType P :=
    (W.comparisons _).mixedDM bW
  obtain ⟨hpflat0, hpdim0, hpeval⟩ := torsorComp_eval W Z hZ hW e he
    (i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ)) bW (by
      show Z.chowDimension - (i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ)) < (b.codim : ℤ)
      omega)
  have hpflat : IsFlatMorphismDMStacks p_bW.left := hpflat0
  have hpdim : IsPureRelativeDimensionDMStacks p_bW.left b.pair.dimension := hpdim0
  obtain ⟨hmflat0, hmdim0⟩ :=
    (equivariantChow_mixedFunctoriality b.pair b.classifying b.classifies
      W.stack X.stack W.action X.action W.isDM X.isDM π).2.2.2.2.1
      (a.pair.dimension + s) hg dg
  have hmflat : IsFlatMorphismDMStacks mixedMap.left := hmflat0
  have hmdim : IsPureRelativeDimensionDMStacks mixedMap.left (a.pair.dimension + s) := hmdim0
  have hmid := flatTorsorComp_mid X i hX a b hZ hP f hf s df p_bW hpflat hpdim
    mixedMap hmflat hmdim lift cell1 cell2 hliftflat hliftdim x
  have hRHS : equivariantChowEval W (i + ((a.pair.dimension + s : ℕ) : ℤ)) hW bW'
        (equivariantChowFlatPullback W X π hg (a.pair.dimension + s) dg i x) =
      rationalChowReindex (X := P.X)
        (show (i + (b.pair.dimension : ℤ) - (r : ℤ)) +
            ((a.pair.dimension + s : ℕ) : ℤ) =
          (i + ((a.pair.dimension + s : ℕ) : ℤ)) + (b.pair.dimension : ℤ) - (r : ℤ) by ring)
        (rationalChowFlatPullback hP (C.mixedDM b) mixedMap hmflat
          (a.pair.dimension + s) hmdim _ (equivariantChowEval X i hX b x)) := by
    rw [equivariantChowFlatPullback_atAnyStablePair W X π hg (a.pair.dimension + s) dg i
      hX hW b hbWstable]
    exact equivariantChowFlatPullbackAtStablePair_eval W X π hg (a.pair.dimension + s) dg i
      hX hW b hbWstable ((W.comparisons _).mixedDM bW') (C.mixedDM b) hmflat hmdim x
  have hLHS : equivariantChowEval W
        ((i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ)) + (r : ℤ)) hW bW
        (torsorComp W Z hZ hW e he (i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ))
          (rationalChowFlatPullback hZ (C.mixedDM a) f hf s df _
            (equivariantChowEval X i hX a x))) =
      rationalChowReindex (X := P.X)
        (show (i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ)) + (b.pair.dimension : ℤ) =
          ((i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ)) + (r : ℤ)) +
            (b.pair.dimension : ℤ) - (r : ℤ) by omega)
        (rationalChowFlatPullback hP hZ p_bW
          (show IsFlatMorphismDMStacks p_bW.left from hpflat) b.pair.dimension
          (show IsPureRelativeDimensionDMStacks p_bW.left b.pair.dimension from hpdim)
          (i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ))
          (rationalChowFlatPullback hZ (C.mixedDM a) f hf s df _
            (equivariantChowEval X i hX a x))) :=
    hpeval _
  have hdeg : ((i + (a.pair.dimension : ℤ) - (r : ℤ) + (s : ℤ)) + (r : ℤ)) =
      i + ((a.pair.dimension + s : ℕ) : ℤ) := by omega
  refine flatTorsorComp_heq_of_eval W hW hdeg bW hbWstable _ _ ?_
  rw [hLHS, hmid, rationalChowReindex_trans, rationalChowReindex_trans]
  exact hRHS

end HodgeAtoms.Stack
