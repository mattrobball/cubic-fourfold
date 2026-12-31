module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_fst_flat_pure_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Proper pushforward followed by flat pullback and evaluation pushforward around a 2-Cartesian
square of separated finite-type Deligne-Mumford stacks over a field agrees with flat pullback
followed by pushforward along the composite evaluation morphism. -/
theorem pushforward_flatPullback_of_square
    {K : Type u} [Field K]
    {M M' Z W' W : StackOver (Spec (CommRingCat.of K))}
    (hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M)
    (hM' : IsDeligneMumford M'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M')
    (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (hW' : IsDeligneMumford W'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack W' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack W')
    (hW : IsDeligneMumford W.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack W ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack W)
    (f : StackOver.Hom Z M) (hfProper : IsProperMorphismDMStacks hZ hM f)
    (g : StackOver.Hom M' M) (flat : IsFlatMorphismDMStacks g.left)
    (r : ℕ) (pure : IsPureRelativeDimensionDMStacks g.left r)
    (πS : StackOver.Hom W' Z) (hπFlat : IsFlatMorphismDMStacks πS.left)
    (hπPure : IsPureRelativeDimensionDMStacks πS.left r)
    (L : StackOver.Hom W' M') (hLProper : IsProperMorphismDMStacks hW' hM' L)
    (θ : @Iso _
      (Pseudofunctor.StrongTrans.homCategory (F := W'.X.toSchPseudofunctor)
        (G := M.X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp πS.left f.left)
      (Pseudofunctor.StrongTrans.vcomp L.left g.left))
    (hE : (StackOver.twoFibreProductLiftWithCells f g πS L θ).1.left.IsFiberwiseEquiv)
    (ev : StackOver.Hom M' W) (hevProper : IsProperMorphismDMStacks hM' hW ev)
    (φS : StackOver.Hom W' W) (hφProper : IsProperMorphismDMStacks hW' hW φS)
    (hev : CategoryStruct.comp (X := StackOver.toOver W') (Y := StackOver.toOver M')
      (Z := StackOver.toOver W) L ev = φS)
    (k : ℤ) (t : rationalChowGroup Z.X k) :
    chowProperPushforward K (k + (r : ℤ)) hM' hW ev hevProper
        (rationalChowFlatPullback hM' hM g flat r pure k
          (chowProperPushforward K k hZ hM f hfProper t)) =
      chowProperPushforward K (k + (r : ℤ)) hW' hW φS hφProper
        (rationalChowFlatPullback hW' hZ πS hπFlat r hπPure k t) := by
  obtain ⟨ff, fp⟩ :=
    twoFibreProductFst_flat_pureDimension_of_isTwoCartesian hM hM' hZ g f flat r pure
  obtain ⟨hX', hp', hBase⟩ :=
    flatProperBaseChange hZ hM hM' f hfProper g flat r pure ff fp k
  have h1 :
      rationalChowFlatPullback hM' hM g flat r pure k
          (chowProperPushforward K k hZ hM f hfProper t) =
        chowProperPushforward K (k + (r : ℤ)) hX' hM' (StackOver.twoFibreProductSnd f g) hp'
          (rationalChowFlatPullback hX' hZ (StackOver.twoFibreProductFst f g) ff r fp k t) :=
    LinearMap.congr_fun hBase t
  let Lft := (StackOver.twoFibreProductLiftWithCells f g πS L θ).1
  have hLftProper : IsProperMorphismDMStacks hW' hX' Lft :=
    (equiv_isProper_flat_pureDimensionZero hW' hX' Lft hE).1
  have h2 :
      rationalChowFlatPullback hX' hZ (StackOver.twoFibreProductFst f g) ff r fp k t =
        chowProperPushforward K (k + (r : ℤ)) hW' hX' Lft hLftProper
          (rationalChowFlatPullback hW' hZ πS hπFlat r hπPure k t) :=
    rationalChowFlatPullback_eq_pushforward_of_equiv hW' hX' hZ Lft hE hLftProper
      (StackOver.twoFibreProductFst f g) πS
      ⟨(StackOver.twoFibreProductLiftWithCells f g πS L θ).2.1⟩
      ff hπFlat r fp hπPure k t
  have h3 := LinearMap.congr_fun
    (chowProperPushforward_comp_eq_of_iso hW' hX' hM' Lft (StackOver.twoFibreProductSnd f g) L
      hLftProper hp' hLProper ⟨(StackOver.twoFibreProductLiftWithCells f g πS L θ).2.2⟩
      (k + (r : ℤ)))
    (rationalChowFlatPullback hW' hZ πS hπFlat r hπPure k t)
  rw [h1, h2]
  change chowProperPushforward K (k + (r : ℤ)) hM' hW ev hevProper
      (((chowProperPushforward K (k + (r : ℤ)) hX' hM' (StackOver.twoFibreProductSnd f g) hp').comp
        (chowProperPushforward K (k + (r : ℤ)) hW' hX' Lft hLftProper))
        (rationalChowFlatPullback hW' hZ πS hπFlat r hπPure k t)) = _
  rw [← h3]
  exact (chowProperPushforward_of_comp_eq hW' hM' hW (k + (r : ℤ)) L ev φS hev hLProper hevProper
    hφProper (rationalChowFlatPullback hW' hZ πS hπFlat r hπPure k t)).symm

end HodgeAtoms.Stack
