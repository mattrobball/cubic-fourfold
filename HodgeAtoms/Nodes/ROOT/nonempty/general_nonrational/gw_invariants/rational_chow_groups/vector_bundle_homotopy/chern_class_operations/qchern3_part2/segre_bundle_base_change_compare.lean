module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_iso_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_iter_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_flat_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_pushforward_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.flat_and_pure_rel_dim_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_projective_bundle_pullback_map_cartesian_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_projective_bundle_pullback_map_twisting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_is_separated_dm_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_snd_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_fst_flat_pure_dim

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- On the standard two-fibre product, projecting the explicit lift recovers
the first arrow strictly, including its naturality cells. -/
theorem segreLiftCompFst {A B C D : SchPseudofunctor.{u}}
    (q : B ⟶ D) (p : C ⟶ D) (a : A ⟶ B) (b : A ⟶ C) (c : a ≫ q ≅ b ≫ p) :
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q p a b c ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q p = a := by
  have ext : ∀ (s t : A ⟶ B),
      s.app = t.app → HEq (@s.naturality) (@t.naturality) → s = t := by
    intro s t
    cases s
    cases t
    intro h k
    cases h
    cases eq_of_heq k
    rfl
  refine ext _ _ rfl ?_
  apply heq_of_eq
  funext U V f
  apply Iso.ext
  ext x
  change 𝟙 _ ≫ (a.naturality f).hom.toNatTrans.app x ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ =
    (a.naturality f).hom.toNatTrans.app x
  simp

/-- Transport flatness and pure relative dimension from the canonical
fibre product to the given two-Cartesian square by the comparison equivalence. -/
theorem segreCartesianFlat
    {K : Type u} [Field K] {A B C D : StackOver (Spec (CommRingCat.of K))}
    (hA : IsDeligneMumford A.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack A ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack A)
    (hB : IsDeligneMumford B.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack B ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack B)
    (hC : IsDeligneMumford C.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack C ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack C)
    (hD : IsDeligneMumford D.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack D ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack D)
    (q : StackOver.Hom B D) (p : StackOver.Hom C D)
    (a : StackOver.Hom A B) (b : StackOver.Hom A C)
    (hcart : IsTwoCartesian a.left b.left q.left p.left)
    (n : ℕ) (hflat : IsFlatMorphismDMStacks (StackOver.twoFibreProductFst q p).left)
    (hdim : IsPureRelativeDimensionDMStacks (StackOver.twoFibreProductFst q p).left n) :
    IsFlatMorphismDMStacks a.left ∧ IsPureRelativeDimensionDMStacks a.left n := by
  have hX := twoFibreProduct_isSeparatedDMFiniteType_of_isTwoCartesian hD hC hB p q
  obtain ⟨cell, hcell⟩ := hcart.exists_lift_isEquivalence
  let L : StackInGroupoids.Hom A.X (StackOver.twoFibreProduct q p).X :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q.left p.left a.left b.left cell
  let i : StackOver.Hom A (StackOver.twoFibreProduct q p) := StackOver.Hom.mk' L (by
    intro T x
    exact a.str_app T x)
  have hi : i.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff i.left).mpr fun T => hcell (Opposite.op T)
  obtain ⟨_, hiFlat, hiDim⟩ := equiv_isProper_flat_pureDimensionZero hA hX i hi
  have hcomp := flat_and_pure_rel_dim_comp hA hX hB i (StackOver.twoFibreProductFst q p)
    hiFlat hflat 0 n hiDim hdim
  have hEq : i.left ≫ (StackOver.twoFibreProductFst q p).left = a.left :=
    segreLiftCompFst q.left p.left a.left b.left cell
  rw [hEq] at hcomp
  exact hcomp

/-- Flat base change for the proper pushforward of an iterated first Chern
cap, allowing an identified model of the pulled-back line. -/
theorem segreCapBaseChange
    {K : Type u} [Field K]
    {Y Y' P P' : StackOver (Spec (CommRingCat.of K))}
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (hP' : IsDeligneMumford P'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P')
    (g : StackOver.Hom Y' Y) (p : StackOver.Hom P Y) (p' : StackOver.Hom P' Y')
    (gp : StackOver.Hom P' P) (n : ℕ)
    (hg : IsFlatMorphismDMStacks g.left) (hd : IsPureRelativeDimensionDMStacks g.left n)
    (hp : IsProperMorphismDMStacks hP hY p) (hp' : IsProperMorphismDMStacks hP' hY' p')
    (hf : IsFlatMorphismDMStacks gp.left) (hd' : IsPureRelativeDimensionDMStacks gp.left n)
    (hsq : IsTwoCartesian gp.left p'.left p.left g.left)
    (L : SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor))
    (M : SheafOfModules.{u + 1} (structureSheaf P'.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) L]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P'.X.toSchPseudofunctor) M]
    {hP'dm : IsDeligneMumford P'.X} {hPdm : IsDeligneMumford P.X}
    (θ : rationalSectionPullbackTarget gp.left hP'dm hPdm L ≅ M)
    (e : ℕ) (k : ℤ) (α : rationalChowGroup P.X k) :
    cast (congrArg (rationalChowGroup Y'.X)
        (by omega : k - (e : ℤ) + (n : ℤ) = k + (n : ℤ) - (e : ℤ)))
      (rationalChowFlatPullback hY' hY g hg n hd (k - (e : ℤ))
        (chowProperPushforward K _ hP hY p hp (firstChernChowOperationIter P hP L e k α))) =
    chowProperPushforward K _ hP' hY' p' hp'
      (firstChernChowOperationIter P' hP' M e (k + (n : ℤ))
        (rationalChowFlatPullback hP' hP gp hf n hd' k α)) := by
  let gL := rationalSectionPullbackTarget gp.left hP'.1 hP.1 L
  let _ : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P'.X.toSchPseudofunctor) gL :=
    isInvertible_rationalSectionPullbackTarget gp.left hP'.1 hP.1 L hL
  have h := openImmersionPushforward_baseChange Y Y' P P' hY hY' hP hP' g p p' gp
    n hg hd hp hp' hf hd' hsq (k - (e : ℤ)) (k + (n : ℤ) - (e : ℤ)) (by omega)
    (firstChernChowOperationIter P hP L e k α)
  rw [firstChernIterFlatPullback P hP P' hP' gp hf n hd' L e k α,
    firstChernChowOperationIter_iso_congr P' hP' gL M θ e _] at h
  exact h

/-- Compare the proper pushforwards after iterated first Chern cap on two
2-Cartesian models, with the degrees transported to the same index. -/
theorem segreCompareSquares
    {K : Type u} [Field K] {Y P QY QP : StackOver (Spec (CommRingCat.of K))}
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (hQY : IsDeligneMumford QY.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack QY ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack QY)
    (hQP : IsDeligneMumford QP.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack QP ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack QP)
    (p : StackOver.Hom P Y) (q : StackOver.Hom QY Y) (qP : StackOver.Hom QP P)
    (n r' : ℕ)
    (hpFlat : IsFlatMorphismDMStacks p.left)
    (hpDim : IsPureRelativeDimensionDMStacks p.left n)
    (hqProper : IsProperMorphismDMStacks hQY hY q)
    (hqFlat : IsFlatMorphismDMStacks q.left)
    (hqDim : IsPureRelativeDimensionDMStacks q.left r')
    (hqPproper : IsProperMorphismDMStacks hQP hP qP)
    (hqPflat : IsFlatMorphismDMStacks qP.left)
    (hqPdim : IsPureRelativeDimensionDMStacks qP.left r')
    (O1_etY : SheafOfModules.{u + 1} (structureSheaf QY.X.toSchPseudofunctor))
    (O1P : SheafOfModules.{u + 1} (structureSheaf QP.X.toSchPseudofunctor))
    [instY : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf QY.X.toSchPseudofunctor) O1_etY]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf QP.X.toSchPseudofunctor) O1P]
    {hQPdm : IsDeligneMumford QP.X} {hQYdm : IsDeligneMumford QY.X}
    (hgeom : ∃ a : StackOver.Hom QP QY, IsTwoCartesian a.left qP.left q.left p.left ∧
      Nonempty (rationalSectionPullbackTarget a.left hQPdm hQYdm O1_etY ≅ O1P))
    (e : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m) :
    let X := StackOver.twoFibreProduct q p
    let g' := StackOver.twoFibreProductFst q p
    let p' := StackOver.twoFibreProductSnd q p
    ∀ (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack X)
      (hp' : IsProperMorphismDMStacks hX hP p')
      (hg'Flat : IsFlatMorphismDMStacks g'.left)
      (hg'Dim : IsPureRelativeDimensionDMStacks g'.left n),
      let gO1 := rationalSectionPullbackTarget g'.left hX.1 hQY.1 O1_etY
      haveI : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf X.X.toSchPseudofunctor) gO1 :=
        isInvertible_rationalSectionPullbackTarget g'.left hX.1 hQY.1 O1_etY instY
      cast (congrArg (rationalChowGroup P.X)
          (by omega : m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) =
            m + (r' : ℤ) + (n : ℤ) - (e : ℤ)))
        (cast (congrArg (rationalChowGroup P.X)
            (by omega : m + (n : ℤ) + (r' : ℤ) - (e : ℤ) =
              m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)))
          (chowProperPushforward K _ hQP hP qP hqPproper
            (firstChernChowOperationIter QP hQP O1P e (m + (n : ℤ) + (r' : ℤ))
              (rationalChowFlatPullback hQP hP qP hqPflat r' hqPdim (m + (n : ℤ))
                (rationalChowFlatPullback hP hY p hpFlat n hpDim m γ))))) =
      chowProperPushforward K _ hX hP p' hp'
        (firstChernChowOperationIter X hX gO1 e (m + (r' : ℤ) + (n : ℤ))
          (rationalChowFlatPullback hX hQY g' hg'Flat n hg'Dim (m + (r' : ℤ))
            (rationalChowFlatPullback hQY hY q hqFlat r' hqDim m γ))) := by
  intro X g' p' hX hp' hg'Flat hg'Dim gO1
  obtain ⟨a, hcart, ⟨θ⟩⟩ := hgeom
  obtain ⟨haFlat, haDim⟩ :=
    segreCartesianFlat hQP hQY hP hY q p a qP hcart n hg'Flat hg'Dim
  let _ : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf X.X.toSchPseudofunctor) gO1 :=
    isInvertible_rationalSectionPullbackTarget g'.left hX.1 hQY.1 O1_etY instY
  have hsq : IsTwoCartesian g'.left p'.left q.left p.left :=
    stackTwoFibreProductCartesianCell_isTwoCartesian q.left p.left
  let α := rationalChowFlatPullback hQY hY q hqFlat r' hqDim m γ
  have hXpush := segreCapBaseChange (Y := Y) (Y' := P) (P := QY) (P' := X) hY hP hQY hX
    p q p' g' n hpFlat hpDim hqProper hp' hg'Flat hg'Dim hsq
    O1_etY gO1 (Iso.refl _) e _ α
  have hQPpush := segreCapBaseChange (Y := Y) (Y' := P) (P := QY) (P' := QP) hY hP hQY hQP
    p q qP a n hpFlat hpDim hqProper hqPproper haFlat haDim hcart
    O1_etY O1P θ e _ α
  refine Eq.trans ?_ (hQPpush.symm.trans hXpush)
  have hsquare := openImmersionFlatPullback_baseChange Y P QY QP hY hP hQY hQP p q qP a
    n r' hpFlat hpDim haFlat haDim hqFlat hqDim hqPflat hqPdim hcart m γ
  have hcast : ∀ {j k l : ℤ} (h : j = k) (u : k - (e : ℤ) = l) (v : l = j - (e : ℤ))
      {w : rationalChowGroup QP.X j} {w' : rationalChowGroup QP.X k},
      cast (congrArg (rationalChowGroup QP.X) h) w = w' →
      cast (congrArg (rationalChowGroup P.X) v)
        (cast (congrArg (rationalChowGroup P.X) u)
          (chowProperPushforward K _ hQP hP qP hqPproper
            (firstChernChowOperationIter QP hQP O1P e k w'))) =
        chowProperPushforward K _ hQP hP qP hqPproper
          (firstChernChowOperationIter QP hQP O1P e j w) := by
    intro j k l h u v w w' hw
    subst k l w'
    rfl
  exact hcast (j := m + (r' : ℤ) + (n : ℤ))
    (k := m + (n : ℤ) + (r' : ℤ))
    (l := m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ))
    (by omega) (by omega) (by omega) hsquare

private theorem segreCompareSquaresSingleCast
    {K : Type u} [Field K] {Y P QY QP : StackOver (Spec (CommRingCat.of K))}
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (hQY : IsDeligneMumford QY.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack QY ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack QY)
    (hQP : IsDeligneMumford QP.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack QP ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack QP)
    (p : StackOver.Hom P Y) (q : StackOver.Hom QY Y) (qP : StackOver.Hom QP P)
    (n r' : ℕ)
    (hpFlat : IsFlatMorphismDMStacks p.left)
    (hpDim : IsPureRelativeDimensionDMStacks p.left n)
    (hqProper : IsProperMorphismDMStacks hQY hY q)
    (hqFlat : IsFlatMorphismDMStacks q.left)
    (hqDim : IsPureRelativeDimensionDMStacks q.left r')
    (hqPproper : IsProperMorphismDMStacks hQP hP qP)
    (hqPflat : IsFlatMorphismDMStacks qP.left)
    (hqPdim : IsPureRelativeDimensionDMStacks qP.left r')
    (O1_etY : SheafOfModules.{u + 1} (structureSheaf QY.X.toSchPseudofunctor))
    (O1P : SheafOfModules.{u + 1} (structureSheaf QP.X.toSchPseudofunctor))
    [instY : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf QY.X.toSchPseudofunctor) O1_etY]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf QP.X.toSchPseudofunctor) O1P]
    {hQPdm : IsDeligneMumford QP.X} {hQYdm : IsDeligneMumford QY.X}
    (hgeom : ∃ a : StackOver.Hom QP QY, IsTwoCartesian a.left qP.left q.left p.left ∧
      Nonempty (rationalSectionPullbackTarget a.left hQPdm hQYdm O1_etY ≅ O1P))
    (e : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m) :
    let X := StackOver.twoFibreProduct q p
    let g' := StackOver.twoFibreProductFst q p
    let p' := StackOver.twoFibreProductSnd q p
    ∀ (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack X)
      (hp' : IsProperMorphismDMStacks hX hP p')
      (hg'Flat : IsFlatMorphismDMStacks g'.left)
      (hg'Dim : IsPureRelativeDimensionDMStacks g'.left n),
      let gO1 := rationalSectionPullbackTarget g'.left hX.1 hQY.1 O1_etY
      haveI : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf X.X.toSchPseudofunctor) gO1 :=
        isInvertible_rationalSectionPullbackTarget g'.left hX.1 hQY.1 O1_etY instY
      cast (congrArg (rationalChowGroup P.X)
          (by omega : m + (n : ℤ) + (r' : ℤ) - (e : ℤ) =
            m + (r' : ℤ) + (n : ℤ) - (e : ℤ)))
        (chowProperPushforward K _ hQP hP qP hqPproper
          (firstChernChowOperationIter QP hQP O1P e (m + (n : ℤ) + (r' : ℤ))
            (rationalChowFlatPullback hQP hP qP hqPflat r' hqPdim (m + (n : ℤ))
              (rationalChowFlatPullback hP hY p hpFlat n hpDim m γ)))) =
      chowProperPushforward K _ hX hP p' hp'
        (firstChernChowOperationIter X hX gO1 e (m + (r' : ℤ) + (n : ℤ))
          (rationalChowFlatPullback hX hQY g' hg'Flat n hg'Dim (m + (r' : ℤ))
            (rationalChowFlatPullback hQY hY q hqFlat r' hqDim m γ))) := by
  intro X g' p' hX hp' hg'Flat hg'Dim gO1
  have hcastcast : ∀ {a b c : ℤ} (h1 : a = b) (h2 : b = c) (x : rationalChowGroup P.X a),
      cast (congrArg (rationalChowGroup P.X) (h1.trans h2)) x =
        cast (congrArg (rationalChowGroup P.X) h2)
          (cast (congrArg (rationalChowGroup P.X) h1) x) := by
    intro a b c h1 h2 x
    subst h1
    subst h2
    rfl
  exact (hcastcast
    (by omega : m + (n : ℤ) + (r' : ℤ) - (e : ℤ) =
      m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ))
    (by omega : m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) =
      m + (r' : ℤ) + (n : ℤ) - (e : ℤ)) _).trans
    (segreCompareSquares hY hP hQY hQP p q qP n r'
      hpFlat hpDim hqProper hqFlat hqDim hqPproper hqPflat hqPdim
      O1_etY O1P hgeom e m γ hX hp' hg'Flat hg'Dim)



/-- For the projective bundles used in flat base change, retain the Cartesian
square together with the identification of the dual tautological lines. -/
theorem segreFlatProjectiveSquare
    {K : Type u} [Field K]
    {Y P : StackOver (Spec (CommRingCat.of K))}
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (p : StackOver.Hom P Y) (hp : IsProperMorphismDMStacks hP hY p)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r) :
    let pF := stackFiniteLocallyFree_pullback p.left F
    let hpF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (pF.pullback x).rank t = r :=
      fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F r hF
    let QY := stackProjectiveBundleStack Y hY.1 F_et hF_et
    let q := stackProjectiveBundleProj Y hY.1 F_et hF_et
    let hQY : IsDeligneMumford QY.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack QY ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack QY :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
    let tautY := stackTautologicalLineSubbundle Y hY.1 F hF
    let O1_etY := stackFiniteLocallyFree_toEtale tautY.twisting
    let pFet := stackFiniteLocallyFree_toEtale pF
    let hpFet := stackFiniteLocallyFree_toEtale_hasRank hP.1 pF r hpF
    let QP := stackProjectiveBundleStack P hP.1 pFet hpFet
    let qP := stackProjectiveBundleProj P hP.1 pFet hpFet
    let O1P := stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle P hP.1 pF hpF).twisting
    ∃ a : StackOver.Hom QP QY, IsTwoCartesian a.left qP.left q.left p.left ∧
      Nonempty (rationalSectionPullbackTarget a.left
        (stackProjectiveBundle_isDeligneMumford hP.1 pFet hpFet) hQY.1 O1_etY ≅ O1P) := by
  obtain ⟨a, hcart, lineIso, _⟩ :=
    stackProjectiveBundle_pullbackMap_cartesian_exists Y hY P hP p hp F hF
  exact ⟨a, hcart, stackProjectiveBundle_pullbackMap_twisting Y hY P hP p hp F hF
    a hcart ⟨lineIso⟩⟩

/-- The capped pushforward from the projective bundle of the pulled-back
bundle equals the capped pushforward from the fibre product. -/
theorem segreCapPushEq
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (P : StackOver (Spec (CommRingCat.of K)))
    (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (p : StackOver.Hom P Y) (hpProper : IsProperMorphismDMStacks hP hY p)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r' : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r' + 1)
    (n : ℕ) (hpFlat : IsFlatMorphismDMStacks p.left)
    (hpDim : IsPureRelativeDimensionDMStacks p.left n) :
      let pF := stackFiniteLocallyFree_pullback p.left F
      let hpF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (pF.pullback x).rank t = r' + 1 :=
        fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t
      let F_et := stackFiniteLocallyFree_toEtale F
      let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF
      let QY := stackProjectiveBundleStack Y hY.1 F_et hF_et
      let q := stackProjectiveBundleProj Y hY.1 F_et hF_et
      let tautY := stackTautologicalLineSubbundle Y hY.1 F hF
      let O1_etY := stackFiniteLocallyFree_toEtale tautY.twisting
      let pFet := stackFiniteLocallyFree_toEtale pF
      let hpFet := stackFiniteLocallyFree_toEtale_hasRank hP.1 pF (r' + 1) hpF
      let QP := stackProjectiveBundleStack P hP.1 pFet hpFet
      let qP := stackProjectiveBundleProj P hP.1 pFet hpFet
      let O1P := stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle P hP.1 pF hpF).twisting
      let X := StackOver.twoFibreProduct q p
      let g' : StackOver.Hom X QY := StackOver.twoFibreProductFst q p
      let p' : StackOver.Hom X P := StackOver.twoFibreProductSnd q p
      ∀ (hQP : IsDeligneMumford QP.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack QP ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack QP)
        (hQY : IsDeligneMumford QY.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack QY ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack QY)
        (hqPproper : IsProperMorphismDMStacks hQP hP qP)
        (hqPflat : IsFlatMorphismDMStacks qP.left)
        (hqPdim : IsPureRelativeDimensionDMStacks qP.left r')
        (hqProper : IsProperMorphismDMStacks hQY hY q)
        (hqFlat : IsFlatMorphismDMStacks q.left)
        (hqDim : IsPureRelativeDimensionDMStacks q.left r')
        [instO1P : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf QP.X.toSchPseudofunctor) O1P]
        [instO1etY : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf QY.X.toSchPseudofunctor) O1_etY]
        (hX' : IsDeligneMumford X.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack X ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack X)
        (hp' : IsProperMorphismDMStacks hX' hP p')
        (hg'Flat : IsFlatMorphismDMStacks g'.left)
        (hg'Dim : IsPureRelativeDimensionDMStacks g'.left n)
        (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m),
        let qO1 := rationalSectionPullbackTarget g'.left hX'.1 hQY.1 O1_etY
        haveI : TauCeti.SheafOfModules.IsInvertible
            (R := structureSheaf X.X.toSchPseudofunctor) qO1 :=
          isInvertible_rationalSectionPullbackTarget g'.left hX'.1 hQY.1 O1_etY
            (inferInstanceAs (TauCeti.SheafOfModules.IsInvertible
              (R := structureSheaf QY.X.toSchPseudofunctor) O1_etY))
        cast (congrArg (rationalChowGroup P.X)
            (by omega : m + (n : ℤ) + (r' : ℤ) - (e : ℤ) =
              m + (r' : ℤ) + (n : ℤ) - (e : ℤ)))
          ((chowProperPushforward K (m + (n : ℤ) + (r' : ℤ) - (e : ℤ)) hQP hP qP hqPproper
              (firstChernChowOperationIter QP hQP O1P e (m + (n : ℤ) + (r' : ℤ))
                (rationalChowFlatPullback hQP hP qP hqPflat r' hqPdim (m + (n : ℤ))
                  (rationalChowFlatPullback hP hY p hpFlat n hpDim m γ))))) =
        chowProperPushforward K (m + (r' : ℤ) + (n : ℤ) - (e : ℤ)) hX' hP p' hp'
          (firstChernChowOperationIter X hX' qO1 e (m + (r' : ℤ) + (n : ℤ))
            (rationalChowFlatPullback hX' hQY g' hg'Flat n hg'Dim (m + (r' : ℤ))
              (rationalChowFlatPullback hQY hY q hqFlat r' hqDim m γ)))
  := fun hQP hQY hqPproper hqPflat hqPdim hqProper hqFlat hqDim instO1P instO1etY
      hX' hp' hg'Flat hg'Dim m e γ =>
    @segreCompareSquaresSingleCast _ _ _ _ _ _ hY hP hQY hQP p _ _ n r'
      hpFlat hpDim hqProper hqFlat hqDim hqPproper hqPflat hqPdim
      _ _ instO1etY instO1P _ _ (segreFlatProjectiveSquare hY hP p hpProper F (r' + 1) hF) e m γ
      hX' hp' hg'Flat hg'Dim

/-- The Segre operation unfolding at a module equal to the pulled-back
bundle, as a double cast of a pushforward from the projective bundle at the
pulled-back bundle. -/
theorem segreFormulaPullback
    {K : Type u} [Field K]
    {Y P : StackOver (Spec (CommRingCat.of K))}
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (p : StackOver.Hom P Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r' : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r' + 1)
    (pF : StackFiniteLocallyFreeModule P.X)
    (hpF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (pF.pullback x).rank t = r' + 1)
    (hpFeq : pF = (stackFiniteLocallyFree_pullback p.left F))
    (k : ℤ) (e : ℕ) (α : rationalChowGroup P.X k) :
    let hO1_inst : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf (stackProjectiveBundleStack P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))).X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting) :=
      etaleModuleHasRank_one_isInvertible _
        (stackFiniteLocallyFree_toEtale_hasRank
          (stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
          (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting 1 (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting_rank_eq)
    cast (congrArg (rationalChowGroup P.X)
        (by omega : k + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) = k + (r' : ℤ) - (e : ℤ)))
      ((segreOperationsDMStacks P hP pF (r' + 1) hpF).1 e k α) =
    cast (congrArg (rationalChowGroup P.X)
        (by omega : k + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) = k + (r' : ℤ) - (e : ℤ)))
      (cast (congrArg (rationalChowGroup P.X)
          (by omega : k + (r' : ℤ) - (e : ℤ) = k + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)))
        ((chowProperPushforward K (k + (r' : ℤ) - (e : ℤ)) ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩ hP (stackProjectiveBundleProj P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
        (stackProjectiveBundle_isProper hP (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
        (firstChernChowOperationIter (stackProjectiveBundleStack P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))) ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩
          (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting)
          e (k + (r' : ℤ))
          (rationalChowFlatPullback ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩ hP (stackProjectiveBundleProj P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
            (stackProjectiveBundle_isFlat hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))) r'
            (stackProjectiveBundle_isPureRelativeDimension hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (Nat.succ_pos r') (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
            k α))))) := by
  subst hpFeq
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (stackProjectiveBundleStack P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting) :=
    etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank
        (stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
        (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting 1 (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting_rank_eq)
  exact congrArg _ (projectiveBundlePullbackSY P hP (stackFiniteLocallyFree_pullback p.left F) r' hpF k e α)

/-- The capped pushforward at the pulled-back bundle equals the capped
pushforward from the fibre product. -/
theorem segreCastPushEq
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r' : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r' + 1)
    (P : StackOver (Spec (CommRingCat.of K)))
    (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (p : StackOver.Hom P Y) (hpProper : IsProperMorphismDMStacks hP hY p)
    (n : ℕ) (hpFlat : IsFlatMorphismDMStacks p.left)
    (hpDim : IsPureRelativeDimensionDMStacks p.left n) :
      let pF := stackFiniteLocallyFree_pullback p.left F
      let hpF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (pF.pullback x).rank t = r' + 1 :=
        fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t
      let F_et := stackFiniteLocallyFree_toEtale F
      let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF
      let QY := stackProjectiveBundleStack Y hY.1 F_et hF_et
      let q := stackProjectiveBundleProj Y hY.1 F_et hF_et
      let hQY : IsDeligneMumford QY.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack QY ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack QY :=
        ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
          HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
          stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
      let hqProper : IsProperMorphismDMStacks hQY hY q :=
        stackProjectiveBundle_isProper hY F_et hF_et
      let hqFlat : IsFlatMorphismDMStacks q.left :=
        stackProjectiveBundle_isFlat hY.1 F_et hF_et
      let hqDim : IsPureRelativeDimensionDMStacks q.left r' :=
        stackProjectiveBundle_isPureRelativeDimension hY.1 F_et (Nat.succ_pos r') hF_et
      let tautY := stackTautologicalLineSubbundle Y hY.1 F hF
      let O1_etY := stackFiniteLocallyFree_toEtale tautY.twisting
      let hO1_rankY := stackFiniteLocallyFree_toEtale_hasRank hQY.1 tautY.twisting 1
        tautY.twisting_rank_eq
      haveI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf QY.X.toSchPseudofunctor)
          O1_etY := etaleModuleHasRank_one_isInvertible O1_etY hO1_rankY
      let X := StackOver.twoFibreProduct q p
      let g' : StackOver.Hom X QY := StackOver.twoFibreProductFst q p
      let p' : StackOver.Hom X P := StackOver.twoFibreProductSnd q p
      letI : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf (stackProjectiveBundleStack P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))).X.toSchPseudofunctor)
          (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting) :=
        etaleModuleHasRank_one_isInvertible _
          (stackFiniteLocallyFree_toEtale_hasRank
            (stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
            (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting 1 (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting_rank_eq)
      ∀ (hX' : IsDeligneMumford X.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack X ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack X)
        (hp' : IsProperMorphismDMStacks hX' hP p')
        (hg'Flat : IsFlatMorphismDMStacks g'.left)
        (hg'Dim : IsPureRelativeDimensionDMStacks g'.left n)
        (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m),
        let qO1 := rationalSectionPullbackTarget g'.left hX'.1 hQY.1 O1_etY
        haveI : TauCeti.SheafOfModules.IsInvertible
            (R := structureSheaf X.X.toSchPseudofunctor) qO1 :=
          isInvertible_rationalSectionPullbackTarget g'.left hX'.1 hQY.1 O1_etY
            (inferInstanceAs (TauCeti.SheafOfModules.IsInvertible
              (R := structureSheaf QY.X.toSchPseudofunctor) O1_etY))
        cast (congrArg (rationalChowGroup P.X) (by omega : m + (n : ℤ) + (r' : ℤ) - (e : ℤ) = m + (r' : ℤ) + (n : ℤ) - (e : ℤ))) ((chowProperPushforward K (m + (n : ℤ) + (r' : ℤ) - (e : ℤ)) ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩ hP
              (stackProjectiveBundleProj P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
              (stackProjectiveBundle_isProper hP (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
              (firstChernChowOperationIter _ ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩
                (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting)
                e (m + (n : ℤ) + (r' : ℤ))
                (rationalChowFlatPullback ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩ hP
                  (stackProjectiveBundleProj P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
                  (stackProjectiveBundle_isFlat hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))) r'
                  (stackProjectiveBundle_isPureRelativeDimension hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (Nat.succ_pos r') (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
                  (m + (n : ℤ))
                  (rationalChowFlatPullback hP hY p hpFlat n hpDim m γ))))) =
        chowProperPushforward K (m + (r' : ℤ) + (n : ℤ) - (e : ℤ)) hX' hP p' hp'
          (firstChernChowOperationIter X hX' qO1 e (m + (r' : ℤ) + (n : ℤ))
            (rationalChowFlatPullback hX' hQY g' hg'Flat n hg'Dim (m + (r' : ℤ))
              (rationalChowFlatPullback hQY hY q hqFlat r' hqDim m γ)))
  := by
  intro pF hpF F_et hF_et QY q hQY hqProper hqFlat hqDim tautY O1_etY hO1_rankY X g' p'
    hX' hp' hg'Flat hg'Dim m e γ qO1
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (stackProjectiveBundleStack P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting) :=
    etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank
        (stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
        (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting 1 (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting_rank_eq)
  exact segreCapPushEq Y hY P hP p hpProper F r' hF n hpFlat hpDim
    ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩ ⟨stackProjectiveBundle_isDeligneMumford hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), stackProjectiveBundle_isFiniteType hY.1 hY.2.2 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)⟩
    (stackProjectiveBundle_isProper hP (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
    (stackProjectiveBundle_isFlat hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
    (stackProjectiveBundle_isPureRelativeDimension hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (Nat.succ_pos r') (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
    (stackProjectiveBundle_isProper hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
    (stackProjectiveBundle_isFlat hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
    (stackProjectiveBundle_isPureRelativeDimension hY.1 (stackFiniteLocallyFree_toEtale F) (Nat.succ_pos r') (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
    (instO1P := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank
        (stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
        (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting 1 (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting_rank_eq))
    (instO1etY := etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank
        (stackProjectiveBundle_isDeligneMumford hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
        (stackTautologicalLineSubbundle Y hY.1 F hF).twisting 1
        (stackTautologicalLineSubbundle Y hY.1 F hF).twisting_rank_eq))
    hX' hp' hg'Flat hg'Dim m e γ

/-- A single cast of the capped pushforward at the pulled-back bundle equals
the double cast of the same pushforward. -/
theorem segreCastTransPushEq
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r' : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r' + 1)
    (P : StackOver (Spec (CommRingCat.of K)))
    (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (p : StackOver.Hom P Y) (hpProper : IsProperMorphismDMStacks hP hY p)
    (n : ℕ) (hpFlat : IsFlatMorphismDMStacks p.left)
    (hpDim : IsPureRelativeDimensionDMStacks p.left n)
    (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m) :
    let hO1_inst : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf (stackProjectiveBundleStack P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))).X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting) :=
      etaleModuleHasRank_one_isInvertible _
        (stackFiniteLocallyFree_toEtale_hasRank
          (stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
          (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting 1 (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting_rank_eq)
    cast (congrArg (rationalChowGroup P.X)
        (by omega : m + (n : ℤ) + (r' : ℤ) - (e : ℤ) = m + (r' : ℤ) + (n : ℤ) - (e : ℤ)))
      ((chowProperPushforward K (m + (n : ℤ) + (r' : ℤ) - (e : ℤ)) ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩ hP
              (stackProjectiveBundleProj P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
              (stackProjectiveBundle_isProper hP (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
              (firstChernChowOperationIter (stackProjectiveBundleStack P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))) ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩
                (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting)
                e (m + (n : ℤ) + (r' : ℤ))
                (rationalChowFlatPullback ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩ hP
                  (stackProjectiveBundleProj P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
                  (stackProjectiveBundle_isFlat hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))) r'
                  (stackProjectiveBundle_isPureRelativeDimension hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (Nat.succ_pos r') (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
                  (m + (n : ℤ))
                  (rationalChowFlatPullback hP hY p hpFlat n hpDim m γ))))) =
    cast (congrArg (rationalChowGroup P.X)
        (by omega : m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) =
          m + (r' : ℤ) + (n : ℤ) - (e : ℤ)))
      (cast (congrArg (rationalChowGroup P.X)
          (by omega : m + (n : ℤ) + (r' : ℤ) - (e : ℤ) =
            m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)))
        ((chowProperPushforward K (m + (n : ℤ) + (r' : ℤ) - (e : ℤ)) ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩ hP
              (stackProjectiveBundleProj P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
              (stackProjectiveBundle_isProper hP (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
              (firstChernChowOperationIter (stackProjectiveBundleStack P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))) ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩
                (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting)
                e (m + (n : ℤ) + (r' : ℤ))
                (rationalChowFlatPullback ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩ hP
                  (stackProjectiveBundleProj P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
                  (stackProjectiveBundle_isFlat hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))) r'
                  (stackProjectiveBundle_isPureRelativeDimension hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (Nat.succ_pos r') (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
                  (m + (n : ℤ))
                  (rationalChowFlatPullback hP hY p hpFlat n hpDim m γ)))))) := by
  have hcastcast : ∀ {a b c : ℤ} (h1 : a = b) (h2 : b = c) (x : rationalChowGroup P.X a),
      cast (congrArg (rationalChowGroup P.X) h2)
          (cast (congrArg (rationalChowGroup P.X) h1) x) =
        cast (congrArg (rationalChowGroup P.X) (h1.trans h2)) x := by
    intro a b c h1 h2 x
    subst h1
    subst h2
    rfl
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (stackProjectiveBundleStack P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting) :=
    etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank
        (stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
        (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting 1 (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting_rank_eq)
  exact (hcastcast (by omega : m + (n : ℤ) + (r' : ℤ) - (e : ℤ) = m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)) (by omega : m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) = m + (r' : ℤ) + (n : ℤ) - (e : ℤ)) ((chowProperPushforward K (m + (n : ℤ) + (r' : ℤ) - (e : ℤ)) ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩ hP
              (stackProjectiveBundleProj P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
              (stackProjectiveBundle_isProper hP (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
              (firstChernChowOperationIter (stackProjectiveBundleStack P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))) ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩
                (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting)
                e (m + (n : ℤ) + (r' : ℤ))
                (rationalChowFlatPullback ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩ hP
                  (stackProjectiveBundleProj P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
                  (stackProjectiveBundle_isFlat hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))) r'
                  (stackProjectiveBundle_isPureRelativeDimension hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (Nat.succ_pos r') (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
                  (m + (n : ℤ))
                  (rationalChowFlatPullback hP hY p hpFlat n hpDim m γ)))))).symm


/-- On classes pulled back from the base, compare the reindexed Segre
operation with the capped pushforward for the pulled-back bundle. -/
theorem segreCastSegrePush
    {K : Type u} [Field K]
    {Y P : StackOver (Spec (CommRingCat.of K))}
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (p : StackOver.Hom P Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r' : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r' + 1)
    (pF : StackFiniteLocallyFreeModule P.X)
    (hpF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (pF.pullback x).rank t = r' + 1)
    (hpFeq : pF = (stackFiniteLocallyFree_pullback p.left F))
    (n : ℕ) (hpFlat : IsFlatMorphismDMStacks p.left)
    (hpDim : IsPureRelativeDimensionDMStacks p.left n)
    (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m) :
    let hO1_inst : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf (stackProjectiveBundleStack P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))).X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting) :=
      etaleModuleHasRank_one_isInvertible _
        (stackFiniteLocallyFree_toEtale_hasRank
          (stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
          (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting 1 (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting_rank_eq)
    cast (congrArg (rationalChowGroup P.X)
        (by omega : m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) =
          m + (r' : ℤ) + (n : ℤ) - (e : ℤ)))
      ((segreOperationsDMStacks P hP pF (r' + 1) hpF).1 e (m + (n : ℤ))
        (rationalChowFlatPullback hP hY p hpFlat n hpDim m γ)) =
    cast (congrArg (rationalChowGroup P.X)
        (by omega : m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) =
          m + (r' : ℤ) + (n : ℤ) - (e : ℤ)))
      (cast (congrArg (rationalChowGroup P.X)
          (by omega : m + (n : ℤ) + (r' : ℤ) - (e : ℤ) =
            m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)))
        ((chowProperPushforward K (m + (n : ℤ) + (r' : ℤ) - (e : ℤ)) ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩ hP
              (stackProjectiveBundleProj P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
              (stackProjectiveBundle_isProper hP (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
              (@firstChernChowOperationIter _ _ (stackProjectiveBundleStack P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))) ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩
                (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting) (etaleModuleHasRank_one_isInvertible _ (stackFiniteLocallyFree_toEtale_hasRank (stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))) (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting 1 (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting_rank_eq))
                e (m + (n : ℤ) + (r' : ℤ))
                (rationalChowFlatPullback ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩ hP
                  (stackProjectiveBundleProj P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
                  (stackProjectiveBundle_isFlat hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))) r'
                  (stackProjectiveBundle_isPureRelativeDimension hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (Nat.succ_pos r') (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
                  (m + (n : ℤ))
                  (rationalChowFlatPullback hP hY p hpFlat n hpDim m γ)))))) := by
  subst hpFeq
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (stackProjectiveBundleStack P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting) :=
    etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank
        (stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
        (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting 1 (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting_rank_eq)
  have hcastcast : ∀ {a b c : ℤ} (h1 : a = b) (h2 : b = c) (x : rationalChowGroup P.X a),
      cast (congrArg (rationalChowGroup P.X) h2)
          (cast (congrArg (rationalChowGroup P.X) h1) x) =
        cast (congrArg (rationalChowGroup P.X) (h1.trans h2)) x := by
    intro a b c h1 h2 x
    subst h1
    subst h2
    rfl
  have h1 := segreFormulaPullback hY hP p F r' hF (stackFiniteLocallyFree_pullback p.left F) hpF rfl (m + (n : ℤ)) e
    (rationalChowFlatPullback hP hY p hpFlat n hpDim m γ)
  exact (((hcastcast (by omega : m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) = m + (n : ℤ) + (r' : ℤ) - (e : ℤ)) (by omega : m + (n : ℤ) + (r' : ℤ) - (e : ℤ) = m + (r' : ℤ) + (n : ℤ) - (e : ℤ)) (((segreOperationsDMStacks P hP (stackFiniteLocallyFree_pullback p.left F) (r' + 1) hpF).1 e (m + (n : ℤ)) (rationalChowFlatPullback hP hY p hpFlat n hpDim m γ)))).symm.trans (congrArg _ h1)).trans ((hcastcast (by omega : m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) = m + (n : ℤ) + (r' : ℤ) - (e : ℤ)) (by omega : m + (n : ℤ) + (r' : ℤ) - (e : ℤ) = m + (r' : ℤ) + (n : ℤ) - (e : ℤ)) ((cast (congrArg (rationalChowGroup P.X) (by omega : m + (n : ℤ) + (r' : ℤ) - (e : ℤ) = m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ))) ((chowProperPushforward K (m + (n : ℤ) + (r' : ℤ) - (e : ℤ)) ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩ hP
              (stackProjectiveBundleProj P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
              (stackProjectiveBundle_isProper hP (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
              (@firstChernChowOperationIter _ _ (stackProjectiveBundleStack P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))) ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩
                (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting) (etaleModuleHasRank_one_isInvertible _ (stackFiniteLocallyFree_toEtale_hasRank (stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))) (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting 1 (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting_rank_eq))
                e (m + (n : ℤ) + (r' : ℤ))
                (rationalChowFlatPullback ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩ hP
                  (stackProjectiveBundleProj P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
                  (stackProjectiveBundle_isFlat hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))) r'
                  (stackProjectiveBundle_isPureRelativeDimension hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (Nat.succ_pos r') (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
                  (m + (n : ℤ))
                  (rationalChowFlatPullback hP hY p hpFlat n hpDim m γ)))))))).trans ((hcastcast (by omega : m + (n : ℤ) + (r' : ℤ) - (e : ℤ) = m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)) (by omega : m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) = m + (r' : ℤ) + (n : ℤ) - (e : ℤ)) ((chowProperPushforward K (m + (n : ℤ) + (r' : ℤ) - (e : ℤ)) ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩ hP
              (stackProjectiveBundleProj P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
              (stackProjectiveBundle_isProper hP (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
              (@firstChernChowOperationIter _ _ (stackProjectiveBundleStack P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))) ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩
                (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting) (etaleModuleHasRank_one_isInvertible _ (stackFiniteLocallyFree_toEtale_hasRank (stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))) (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting 1 (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting_rank_eq))
                e (m + (n : ℤ) + (r' : ℤ))
                (rationalChowFlatPullback ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩ hP
                  (stackProjectiveBundleProj P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
                  (stackProjectiveBundle_isFlat hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))) r'
                  (stackProjectiveBundle_isPureRelativeDimension hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (Nat.succ_pos r') (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
                  (m + (n : ℤ))
                  (rationalChowFlatPullback hP hY p hpFlat n hpDim m γ)))))).trans (hcastcast (by omega : m + (n : ℤ) + (r' : ℤ) - (e : ℤ) = m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)) (by omega : m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) = m + (r' : ℤ) + (n : ℤ) - (e : ℤ)) ((chowProperPushforward K (m + (n : ℤ) + (r' : ℤ) - (e : ℤ)) ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩ hP
              (stackProjectiveBundleProj P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
              (stackProjectiveBundle_isProper hP (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
              (@firstChernChowOperationIter _ _ (stackProjectiveBundleStack P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))) ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩
                (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting) (etaleModuleHasRank_one_isInvertible _ (stackFiniteLocallyFree_toEtale_hasRank (stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))) (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting 1 (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting_rank_eq))
                e (m + (n : ℤ) + (r' : ℤ))
                (rationalChowFlatPullback ⟨stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), HodgeAtoms.stackProjectiveBundle_isSeparated hP.1 hP.2.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)), stackProjectiveBundle_isFiniteType hP.1 hP.2.2 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))⟩ hP
                  (stackProjectiveBundleProj P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
                  (stackProjectiveBundle_isFlat hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))) r'
                  (stackProjectiveBundle_isPureRelativeDimension hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (Nat.succ_pos r') (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
                  (m + (n : ℤ))
                  (rationalChowFlatPullback hP hY p hpFlat n hpDim m γ)))))).symm)))

/-- The cast Segre operation at a module equal to the pulled-back bundle
equals the capped pushforward from the fibre product. -/
theorem segreCastSegreEq
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r' : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r' + 1)
    (P : StackOver (Spec (CommRingCat.of K)))
    (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (p : StackOver.Hom P Y) (hpProper : IsProperMorphismDMStacks hP hY p)
    (n : ℕ) (hpFlat : IsFlatMorphismDMStacks p.left)
    
    (hpDim : IsPureRelativeDimensionDMStacks p.left n)
    (pF : StackFiniteLocallyFreeModule P.X)
    (hpF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (pF.pullback x).rank t = r' + 1)
    (hpFeq : pF = stackFiniteLocallyFree_pullback p.left F) :
      let F_et := stackFiniteLocallyFree_toEtale F
      let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF
      let QY := stackProjectiveBundleStack Y hY.1 F_et hF_et
      let q := stackProjectiveBundleProj Y hY.1 F_et hF_et
      let hQY : IsDeligneMumford QY.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack QY ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack QY :=
        ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
          HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
          stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
      let hqProper : IsProperMorphismDMStacks hQY hY q :=
        stackProjectiveBundle_isProper hY F_et hF_et
      let hqFlat : IsFlatMorphismDMStacks q.left :=
        stackProjectiveBundle_isFlat hY.1 F_et hF_et
      let hqDim : IsPureRelativeDimensionDMStacks q.left r' :=
        stackProjectiveBundle_isPureRelativeDimension hY.1 F_et (Nat.succ_pos r') hF_et
      let tautY := stackTautologicalLineSubbundle Y hY.1 F hF
      let O1_etY := stackFiniteLocallyFree_toEtale tautY.twisting
      let hO1_rankY := stackFiniteLocallyFree_toEtale_hasRank hQY.1 tautY.twisting 1
        tautY.twisting_rank_eq
      haveI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf QY.X.toSchPseudofunctor)
          O1_etY := etaleModuleHasRank_one_isInvertible O1_etY hO1_rankY
      let X := StackOver.twoFibreProduct q p
      let g' : StackOver.Hom X QY := StackOver.twoFibreProductFst q p
      let p' : StackOver.Hom X P := StackOver.twoFibreProductSnd q p
      ∀ (hX' : IsDeligneMumford X.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack X ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack X)
        (hp' : IsProperMorphismDMStacks hX' hP p')
        (hg'Flat : IsFlatMorphismDMStacks g'.left)
        (hg'Dim : IsPureRelativeDimensionDMStacks g'.left n)
        (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m),
        let gO1 := rationalSectionPullbackTarget g'.left hX'.1 hQY.1 O1_etY
        haveI : TauCeti.SheafOfModules.IsInvertible
            (R := structureSheaf X.X.toSchPseudofunctor) gO1 :=
          isInvertible_rationalSectionPullbackTarget g'.left hX'.1 hQY.1 O1_etY
            (inferInstanceAs (TauCeti.SheafOfModules.IsInvertible
              (R := structureSheaf QY.X.toSchPseudofunctor) O1_etY))
        let hO1_inst : TauCeti.SheafOfModules.IsInvertible
            (R := structureSheaf (stackProjectiveBundleStack P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))).X.toSchPseudofunctor)
            (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting) :=
          etaleModuleHasRank_one_isInvertible _
            (stackFiniteLocallyFree_toEtale_hasRank
              (stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
              (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting 1 (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting_rank_eq)
        cast (congrArg (rationalChowGroup P.X)
            (by omega : m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) =
              m + (r' : ℤ) + (n : ℤ) - (e : ℤ)))
          ((segreOperationsDMStacks P hP pF (r' + 1) hpF).1 e (m + (n : ℤ))
            (rationalChowFlatPullback hP hY p hpFlat n hpDim m γ)) =
        chowProperPushforward K (m + (r' : ℤ) + (n : ℤ) - (e : ℤ)) hX' hP p' hp'
          (firstChernChowOperationIter X hX' gO1 e (m + (r' : ℤ) + (n : ℤ))
            (rationalChowFlatPullback hX' hQY g' hg'Flat n hg'Dim (m + (r' : ℤ))
              (rationalChowFlatPullback hQY hY q hqFlat r' hqDim m γ))) := by
  subst hpFeq
  exact fun hX' hp' hg'Flat hg'Dim m e γ =>
    (segreCastSegrePush hY hP p F r' hF (stackFiniteLocallyFree_pullback p.left F) hpF rfl
      n hpFlat hpDim m e γ).trans
      ((segreCastTransPushEq Y hY F r' hF P hP p hpProper n hpFlat hpDim m e γ).symm.trans
        (segreCastPushEq Y hY F r' hF P hP p hpProper n hpFlat hpDim hX' hp' hg'Flat hg'Dim m e γ))

/-- Segre operations of a pulled-back bundle along any proper flat map of pure
relative dimension n are computed on the fibre product with the projective
bundle of the original bundle, with the dual tautological line pulled back. -/
theorem segreAlongProperFlat
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r' : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r' + 1)
    (P : StackOver (Spec (CommRingCat.of K)))
    (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (p : StackOver.Hom P Y) (hpProper : IsProperMorphismDMStacks hP hY p)
    (n : ℕ) (hpFlat : IsFlatMorphismDMStacks p.left)
    
    (hpDim : IsPureRelativeDimensionDMStacks p.left n) :
      let pF := stackFiniteLocallyFree_pullback p.left F
      let hpF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (pF.pullback x).rank t = r' + 1 :=
        fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t
      let F_et := stackFiniteLocallyFree_toEtale F
      let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF
      let QY := stackProjectiveBundleStack Y hY.1 F_et hF_et
      let q := stackProjectiveBundleProj Y hY.1 F_et hF_et
      let hQY : IsDeligneMumford QY.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack QY ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack QY :=
        ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
          HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
          stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
      let hqProper : IsProperMorphismDMStacks hQY hY q :=
        stackProjectiveBundle_isProper hY F_et hF_et
      let hqFlat : IsFlatMorphismDMStacks q.left :=
        stackProjectiveBundle_isFlat hY.1 F_et hF_et
      let hqDim : IsPureRelativeDimensionDMStacks q.left r' :=
        stackProjectiveBundle_isPureRelativeDimension hY.1 F_et (Nat.succ_pos r') hF_et
      let tautY := stackTautologicalLineSubbundle Y hY.1 F hF
      let O1_etY := stackFiniteLocallyFree_toEtale tautY.twisting
      let hO1_rankY := stackFiniteLocallyFree_toEtale_hasRank hQY.1 tautY.twisting 1
        tautY.twisting_rank_eq
      haveI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf QY.X.toSchPseudofunctor)
          O1_etY := etaleModuleHasRank_one_isInvertible O1_etY hO1_rankY
      let X := StackOver.twoFibreProduct q p
      let g' : StackOver.Hom X QY := StackOver.twoFibreProductFst q p
      let p' : StackOver.Hom X P := StackOver.twoFibreProductSnd q p
      ∃ (hX' : IsDeligneMumford X.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack X ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack X)
        (hp' : IsProperMorphismDMStacks hX' hP p')
        (hg'Flat : IsFlatMorphismDMStacks g'.left)
        (hg'Dim : IsPureRelativeDimensionDMStacks g'.left n),
        ∀ (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m),
        let gO1 := rationalSectionPullbackTarget g'.left hX'.1 hQY.1 O1_etY
        haveI : TauCeti.SheafOfModules.IsInvertible
            (R := structureSheaf X.X.toSchPseudofunctor) gO1 :=
          isInvertible_rationalSectionPullbackTarget g'.left hX'.1 hQY.1 O1_etY
            (inferInstanceAs (TauCeti.SheafOfModules.IsInvertible
              (R := structureSheaf QY.X.toSchPseudofunctor) O1_etY))
        let hO1_inst : TauCeti.SheafOfModules.IsInvertible
            (R := structureSheaf (stackProjectiveBundleStack P hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t))).X.toSchPseudofunctor)
            (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting) :=
          etaleModuleHasRank_one_isInvertible _
            (stackFiniteLocallyFree_toEtale_hasRank
              (stackProjectiveBundle_isDeligneMumford hP.1 (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F)) (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback p.left F) (r' + 1) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)))
              (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting 1 (stackTautologicalLineSubbundle P hP.1 (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t)).twisting_rank_eq)
        cast (congrArg (rationalChowGroup P.X)
            (by omega : m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) =
              m + (r' : ℤ) + (n : ℤ) - (e : ℤ)))
          ((segreOperationsDMStacks P hP pF (r' + 1) hpF).1 e (m + (n : ℤ))
            (rationalChowFlatPullback hP hY p hpFlat n hpDim m γ)) =
        chowProperPushforward K (m + (r' : ℤ) + (n : ℤ) - (e : ℤ)) hX' hP p' hp'
          (firstChernChowOperationIter X hX' gO1 e (m + (r' : ℤ) + (n : ℤ))
            (rationalChowFlatPullback hX' hQY g' hg'Flat n hg'Dim (m + (r' : ℤ))
              (rationalChowFlatPullback hQY hY q hqFlat r' hqDim m γ)))   := by
  refine ⟨(twoFibreProduct_isSeparatedDMFiniteType_of_isTwoCartesian hY hP ⟨stackProjectiveBundle_isDeligneMumford hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), stackProjectiveBundle_isFiniteType hY.1 hY.2.2 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)⟩ p (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))),
    twoFibreProductSnd_isProper_of_isTwoCartesian hY hP ⟨stackProjectiveBundle_isDeligneMumford hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), stackProjectiveBundle_isFiniteType hY.1 hY.2.2 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)⟩ p (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)) (twoFibreProduct_isSeparatedDMFiniteType_of_isTwoCartesian hY hP ⟨stackProjectiveBundle_isDeligneMumford hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), stackProjectiveBundle_isFiniteType hY.1 hY.2.2 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)⟩ p (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)))
      (stackProjectiveBundle_isProper hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)),
    (twoFibreProductFst_flat_pureDimension_of_isTwoCartesian hY hP ⟨stackProjectiveBundle_isDeligneMumford hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), stackProjectiveBundle_isFiniteType hY.1 hY.2.2 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)⟩ p (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
      hpFlat n hpDim).1,
    (twoFibreProductFst_flat_pureDimension_of_isTwoCartesian hY hP ⟨stackProjectiveBundle_isDeligneMumford hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), stackProjectiveBundle_isFiniteType hY.1 hY.2.2 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)⟩ p (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
      hpFlat n hpDim).2,
    ?_⟩
  intro m e γ
  exact segreCastSegreEq Y hY F r' hF P hP p hpProper n hpFlat hpDim
    (stackFiniteLocallyFree_pullback p.left F) (fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t) rfl
    (twoFibreProduct_isSeparatedDMFiniteType_of_isTwoCartesian hY hP ⟨stackProjectiveBundle_isDeligneMumford hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), stackProjectiveBundle_isFiniteType hY.1 hY.2.2 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)⟩ p (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)))
    (twoFibreProductSnd_isProper_of_isTwoCartesian hY hP ⟨stackProjectiveBundle_isDeligneMumford hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), stackProjectiveBundle_isFiniteType hY.1 hY.2.2 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)⟩ p (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)) (twoFibreProduct_isSeparatedDMFiniteType_of_isTwoCartesian hY hP ⟨stackProjectiveBundle_isDeligneMumford hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), stackProjectiveBundle_isFiniteType hY.1 hY.2.2 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)⟩ p (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)))
      (stackProjectiveBundle_isProper hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)))
    (twoFibreProductFst_flat_pureDimension_of_isTwoCartesian hY hP ⟨stackProjectiveBundle_isDeligneMumford hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), stackProjectiveBundle_isFiniteType hY.1 hY.2.2 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)⟩ p (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
      hpFlat n hpDim).1
    (twoFibreProductFst_flat_pureDimension_of_isTwoCartesian hY hP ⟨stackProjectiveBundle_isDeligneMumford hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF), stackProjectiveBundle_isFiniteType hY.1 hY.2.2 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)⟩ p (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF))
      hpFlat n hpDim).2
    m e γ

end HodgeAtoms.Stack
