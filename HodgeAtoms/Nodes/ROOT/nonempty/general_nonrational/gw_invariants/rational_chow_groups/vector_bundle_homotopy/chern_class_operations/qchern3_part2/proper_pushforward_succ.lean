module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_pure_relative_dimension
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_projective_bundle_pullback_map_cartesian_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_projective_bundle_pullback_map_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_projective_bundle_pullback_map_twisting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_proper_base_change
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Cartesian projective-bundle pullback with properness, commutativity, twisting
identification and proper base change, stated with the pulled-back rank proof derived
from `hF`. -/
private theorem properPushforwardSuccAux
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r' : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r' + 1)
    (W : StackOver (Spec (CommRingCat.of K)))
    (hW : IsDeligneMumford W.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack W ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack W)
    (u : StackOver.Hom W Y) (hu : IsProperMorphismDMStacks hW hY u) :
    let uF := stackFiniteLocallyFree_pullback u.left F
    let huF : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (uF.pullback x).rank t = r' + 1 :=
      fun x t => hF ((Pseudofunctor.CoGrothendieck.map u.left).obj x) t
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF
    let uF_et := stackFiniteLocallyFree_toEtale uF
    let huF_et := stackFiniteLocallyFree_toEtale_hasRank hW.1 uF (r' + 1) huF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let p := (stackProjectiveBundleProj Y hY.1 F_et hF_et)
    let hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
    let P' := (stackProjectiveBundleStack W hW.1 uF_et huF_et)
    let p' := (stackProjectiveBundleProj W hW.1 uF_et huF_et)
    let hP' : IsDeligneMumford P'.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P' :=
      ⟨stackProjectiveBundle_isDeligneMumford hW.1 uF_et huF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hW.1 hW.2.1 uF_et huF_et,
        stackProjectiveBundle_isFiniteType hW.1 hW.2.2 uF_et huF_et⟩
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    let O1_et := stackFiniteLocallyFree_toEtale taut.twisting
    let taut' := stackTautologicalLineSubbundle W hW.1 uF huF
    let O1'_et := stackFiniteLocallyFree_toEtale taut'.twisting
    ∃ (uP : StackOver.Hom P' P),
      IsProperMorphismDMStacks hP' hP uP ∧
      Nonempty ((show P'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          uP.left ≫ p.left) ≅
        (show P'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          p'.left ≫ u.left)) ∧
      Nonempty (rationalSectionPullbackTarget uP.left hP'.1 hP.1 O1_et ≅ O1'_et) ∧
      IsTwoCartesian uP.left p'.left p.left u.left := by
  obtain ⟨uP, hCart, e, _, _⟩ :=
    stackProjectiveBundle_pullbackMap_cartesian_exists Y hY W hW u hu F hF
  exact ⟨uP,
    stackProjectiveBundle_pullbackMap_proper Y hY W hW u hu F hF uP hCart,
    (by
      obtain ⟨sq, hapex, hfst, hsnd⟩ := hCart
      exact ⟨(TwoCartesianSquareAt.mk sq hapex hfst hsnd).comm⟩),
    stackProjectiveBundle_pullbackMap_twisting Y hY W hW u hu F hF uP hCart ⟨e⟩,
    hCart⟩

/-- Transport of the canonical projective-bundle pullback data to arbitrary equal
projective-bundle data: from canonical Aux data, substitution gives the supplied-data
conclusion, with the Chow identity from proper base change. -/
private theorem properPushforwardSuccTransport
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r' : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r' + 1)
    (m : ℤ)
    (W : StackOver (Spec (CommRingCat.of K)))
    (hW : IsDeligneMumford W.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack W ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack W)
    (u : StackOver.Hom W Y) (hu : IsProperMorphismDMStacks hW hY u)
    (γ : rationalChowGroup W.X m) :
    let uF := stackFiniteLocallyFree_pullback u.left F
    let huF : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (uF.pullback x).rank t = r' + 1 :=
      fun x t => hF ((Pseudofunctor.CoGrothendieck.map u.left).obj x) t
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF
    let uF_et := stackFiniteLocallyFree_toEtale uF
    let huF_et := stackFiniteLocallyFree_toEtale_hasRank hW.1 uF (r' + 1) huF
    let Pcan := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let pcan := (stackProjectiveBundleProj Y hY.1 F_et hF_et)
    let hPcan : IsDeligneMumford Pcan.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack Pcan ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Pcan :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
    let hpFlatcan : IsFlatMorphismDMStacks pcan.left :=
      stackProjectiveBundle_isFlat hY.1 F_et hF_et
    let hpRelDimcan : IsPureRelativeDimensionDMStacks pcan.left r' :=
      stackProjectiveBundle_isPureRelativeDimension hY.1 F_et (Nat.succ_pos r') hF_et
    let Pcan' := (stackProjectiveBundleStack W hW.1 uF_et huF_et)
    let pcan' := (stackProjectiveBundleProj W hW.1 uF_et huF_et)
    let hPcan' : IsDeligneMumford Pcan'.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack Pcan' ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Pcan' :=
      ⟨stackProjectiveBundle_isDeligneMumford hW.1 uF_et huF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hW.1 hW.2.1 uF_et huF_et,
        stackProjectiveBundle_isFiniteType hW.1 hW.2.2 uF_et huF_et⟩
    let hpFlatcan' : IsFlatMorphismDMStacks pcan'.left :=
      stackProjectiveBundle_isFlat hW.1 uF_et huF_et
    let hpRelDimcan' : IsPureRelativeDimensionDMStacks pcan'.left r' :=
      stackProjectiveBundle_isPureRelativeDimension hW.1 uF_et (Nat.succ_pos r') huF_et
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    let O1can_et := stackFiniteLocallyFree_toEtale taut.twisting
    let taut' := stackTautologicalLineSubbundle W hW.1 uF huF
    let O1can'_et := stackFiniteLocallyFree_toEtale taut'.twisting
    ∀ (P' P : StackOver (Spec (CommRingCat.of K)))
      (p' : StackOver.Hom P' W) (p : StackOver.Hom P Y)
      (hP' : IsDeligneMumford P'.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P')
      (hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P)
      (hpFlat' : IsFlatMorphismDMStacks p'.left)
      (hpRelDim' : IsPureRelativeDimensionDMStacks p'.left r')
      (hpFlat : IsFlatMorphismDMStacks p.left)
      (hpRelDim : IsPureRelativeDimensionDMStacks p.left r')
      (O1_et : SheafOfModules (structureSheaf P.X.toSchPseudofunctor))
      (O1'_et : SheafOfModules (structureSheaf P'.X.toSchPseudofunctor))
      (hP'eq : Pcan' = P') (hPeq : Pcan = P)
      (hp'eq : HEq pcan' p') (hpeq : HEq pcan p)
      (hhP'eq : HEq hPcan' hP') (hhPeq : HEq hPcan hP)
      (hhpFlat'eq : HEq hpFlatcan' hpFlat')
      (hhpRelDim'eq : HEq hpRelDimcan' hpRelDim')
      (hhpFlateq : HEq hpFlatcan hpFlat)
      (hhpRelDimeq : HEq hpRelDimcan hpRelDim)
      (hO1eq : HEq O1can_et O1_et) (hO1'eq : HEq O1can'_et O1'_et),
      (∃ (uP : StackOver.Hom Pcan' Pcan),
        IsProperMorphismDMStacks hPcan' hPcan uP ∧
        Nonempty ((show Pcan'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            uP.left ≫ pcan.left) ≅
          (show Pcan'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            pcan'.left ≫ u.left)) ∧
        Nonempty (rationalSectionPullbackTarget uP.left hPcan'.1 hPcan.1 O1can_et ≅ O1can'_et) ∧
        IsTwoCartesian uP.left pcan'.left pcan.left u.left) →
      ∃ (uP : StackOver.Hom P' P) (huP : IsProperMorphismDMStacks hP' hP uP)
        (hcomm : Nonempty
          ((show P'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from uP.left ≫ p.left) ≅
            (show P'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p'.left ≫ u.left)))
        (hO1 : Nonempty
          (rationalSectionPullbackTarget uP.left hP'.1 hP.1 O1_et ≅ O1'_et)),
        chowProperPushforward K (m + (r' : ℤ)) hP' hP uP huP
            (rationalChowFlatPullback hP' hW p' hpFlat' r' hpRelDim' m γ) =
          rationalChowFlatPullback hP hY p hpFlat r' hpRelDim m
            (chowProperPushforward K m hW hY u hu γ) := by
  intro uF huF F_et hF_et uF_et huF_et Pcan pcan hPcan hpFlatcan hpRelDimcan Pcan' pcan'
    hPcan' hpFlatcan' hpRelDimcan' taut O1can_et taut' O1can'_et P' P p' p hP' hP hpFlat'
    hpRelDim' hpFlat hpRelDim O1_et O1'_et hP'eq hPeq hp'eq hpeq hhP'eq hhPeq hhpFlat'eq
    hhpRelDim'eq hhpFlateq hhpRelDimeq hO1eq hO1'eq hhyp
  subst hP'eq
  subst hPeq
  have e1 := eq_of_heq hp'eq
  subst e1
  have e2 := eq_of_heq hpeq
  subst e2
  have e3 := eq_of_heq hhP'eq
  subst e3
  have e4 := eq_of_heq hhPeq
  subst e4
  have e5 := eq_of_heq hhpFlat'eq
  subst e5
  have e6 := eq_of_heq hhpRelDim'eq
  subst e6
  have e7 := eq_of_heq hhpFlateq
  subst e7
  have e8 := eq_of_heq hhpRelDimeq
  subst e8
  have e9 := eq_of_heq hO1eq
  subst e9
  have e10 := eq_of_heq hO1'eq
  subst e10
  obtain ⟨uP, huP, hcomm, hO1, hCart⟩ := hhyp
  exact ⟨uP, huP, hcomm, hO1,
    projectiveBundle_properBaseChange Y hY W hW u hu F r' hF m γ uP huP hCart⟩

/-- Base-change step for the pullback projective-bundle square in positive rank: the induced
proper map `uP : P(u^*F) -> P(F)` is 2-commutative with the projections, identifies the pulled
back tautological line with `O'(1)`, and flat pullback along `p'` followed by proper pushforward
along `uP` equals proper pushforward along `u` followed by flat pullback along `p`. No first
Chern cap and no pushforward along the projections appear here; the parent Segre formula adds
those steps separately. -/
@[blueprint "properPushforward_succ"]
theorem properPushforward_succ
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r' : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r' + 1)
    (m : ℤ)
    (W : StackOver (Spec (CommRingCat.of K)))
    (hW : IsDeligneMumford W.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack W ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack W)
    (u : StackOver.Hom W Y) (hu : IsProperMorphismDMStacks hW hY u)
    (γ : rationalChowGroup W.X m)
    (huF' : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback u.left F).pullback x).rank t = r' + 1) :
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let p := (stackProjectiveBundleProj Y hY.1 F_et hF_et)
    let hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
    let hpFlat : IsFlatMorphismDMStacks p.left :=
      stackProjectiveBundle_isFlat hY.1 F_et hF_et
    let hpRelDim : IsPureRelativeDimensionDMStacks p.left r' :=
      stackProjectiveBundle_isPureRelativeDimension hY.1 F_et (Nat.succ_pos r') hF_et
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    let O1_et := stackFiniteLocallyFree_toEtale taut.twisting
    let uF_et := stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback u.left F)
    let huF_et := stackFiniteLocallyFree_toEtale_hasRank hW.1 _ (r' + 1) huF'
    let P' := (stackProjectiveBundleStack W hW.1 uF_et huF_et)
    let p' := (stackProjectiveBundleProj W hW.1 uF_et huF_et)
    let hP' : IsDeligneMumford P'.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P' :=
      ⟨stackProjectiveBundle_isDeligneMumford hW.1 uF_et huF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hW.1 hW.2.1 uF_et huF_et,
        stackProjectiveBundle_isFiniteType hW.1 hW.2.2 uF_et huF_et⟩
    let hpFlat' : IsFlatMorphismDMStacks p'.left :=
      stackProjectiveBundle_isFlat hW.1 uF_et huF_et
    let hpRelDim' : IsPureRelativeDimensionDMStacks p'.left r' :=
      stackProjectiveBundle_isPureRelativeDimension hW.1 uF_et (Nat.succ_pos r') huF_et
    let taut' := stackTautologicalLineSubbundle W hW.1 (stackFiniteLocallyFree_pullback u.left F) huF'
    let O1'_et := stackFiniteLocallyFree_toEtale taut'.twisting
    ∃ (uP : StackOver.Hom P' P) (huP : IsProperMorphismDMStacks hP' hP uP)
      (hcomm : Nonempty
        ((show P'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from uP.left ≫ p.left) ≅
          (show P'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p'.left ≫ u.left)))
      (hO1 : Nonempty
        (rationalSectionPullbackTarget uP.left hP'.1 hP.1 O1_et ≅ O1'_et)),
      chowProperPushforward K (m + (r' : ℤ)) hP' hP uP huP
          (rationalChowFlatPullback hP' hW p' hpFlat' r' hpRelDim' m γ) =
        rationalChowFlatPullback hP hY p hpFlat r' hpRelDim m
          (chowProperPushforward K m hW hY u hu γ) := by
  intro F_et hF_et P p hP hpFlat hpRelDim taut O1_et uF_et huF_et P' p' hP' hpFlat'
    hpRelDim' taut' O1'_et
  exact properPushforwardSuccTransport Y hY F r' hF m W hW u hu γ P' P p' p hP' hP
    hpFlat' hpRelDim' hpFlat hpRelDim O1_et O1'_et rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    (properPushforwardSuccAux Y hY F r' hF W hW u hu)

end HodgeAtoms.Stack
