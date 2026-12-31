module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_pure_relative_dimension
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_pushforward_base_change
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u u₁ v₁

/-- First component of an `eqToHom` in a categorical pullback. -/
private theorem categoricalPullback_eqToHom_fst {A B C : Type u₁} [Category.{v₁} A]
    [Category.{v₁} B] [Category.{v₁} C] {F : A ⥤ B} {G : C ⥤ B}
    {X Y : CategoryTheory.Limits.CategoricalPullback F G} (h : X = Y) :
    (eqToHom h).fst = eqToHom (congrArg CategoryTheory.Limits.CategoricalPullback.fst h) := by
  cases h
  rfl

/-- Second component of an `eqToHom` in a categorical pullback. -/
private theorem categoricalPullback_eqToHom_snd {A B C : Type u₁} [Category.{v₁} A]
    [Category.{v₁} B] [Category.{v₁} C] {F : A ⥤ B} {G : C ⥤ B}
    {X Y : CategoryTheory.Limits.CategoricalPullback F G} (h : X = Y) :
    (eqToHom h).snd = eqToHom (congrArg CategoryTheory.Limits.CategoricalPullback.snd h) := by
  cases h
  rfl

/-- Swap functor on categorical pullbacks, exchanging the two projections. -/
private def categoricalPullbackSwap {A B C : Type u₁} [Category.{v₁} A] [Category.{v₁} B]
    [Category.{v₁} C] {F : A ⥤ B} {G : C ⥤ B} :
    CategoryTheory.Limits.CategoricalPullback F G ⥤
      CategoryTheory.Limits.CategoricalPullback G F where
  obj x := ⟨x.snd, x.fst, x.iso.symm⟩
  map f := ⟨f.snd, f.fst, f.w'⟩
  map_id x := by ext <;> simp
  map_comp f g := by ext <;> simp

/-- The swap functor on categorical pullbacks is an equivalence, with itself as inverse. -/
private def categoricalPullbackSwapEquivalence {A B C : Type u₁} [Category.{v₁} A]
    [Category.{v₁} B] [Category.{v₁} C] {F : A ⥤ B} {G : C ⥤ B} :
    CategoryTheory.Limits.CategoricalPullback F G ≌
      CategoryTheory.Limits.CategoricalPullback G F where
  functor := categoricalPullbackSwap
  inverse := categoricalPullbackSwap
  unitIso := NatIso.ofComponents
    (fun x => CategoryTheory.Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _)
      (by simp [categoricalPullbackSwap])) (by
      intro x y f
      ext <;> simp [categoricalPullbackSwap])
  counitIso := NatIso.ofComponents
    (fun x => CategoryTheory.Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _)
      (by simp [categoricalPullbackSwap])) (by
      intro x y f
      ext <;> simp [categoricalPullbackSwap])
  functor_unitIso_comp := by
    intro X
    apply CategoryTheory.Limits.CategoricalPullback.Hom.ext <;>
      simp [categoricalPullbackSwap]

/-- Proper base change for a 2-Cartesian projective-bundle square: for a
proper morphism `u : Y' ⟶ Y` over a field and a proper morphism
`uP : P(u^*F) ⟶ P(F)` lying over `u` whose square with `p`, `p'`, `u` is
2-Cartesian, flat pullback after proper pushforward agrees with proper pushforward
after flat pullback, without any characteristic hypothesis. -/
@[blueprint "projectiveBundle_properBaseChange"]
theorem projectiveBundle_properBaseChange
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (Y' : StackOver (Spec (CommRingCat.of K)))
    (hY' : IsDeligneMumford Y'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (u : StackOver.Hom Y' Y) (hu : IsProperMorphismDMStacks hY' hY u)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r + 1)
    (m : ℤ) (γ : rationalChowGroup Y'.X m) :
    let uF := stackFiniteLocallyFree_pullback u.left F
    let huF : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (uF.pullback x).rank t = r + 1 :=
      fun x t => hF ((Pseudofunctor.CoGrothendieck.map u.left).obj x) t
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r + 1) hF
    let uF_et := stackFiniteLocallyFree_toEtale uF
    let huF_et := stackFiniteLocallyFree_toEtale_hasRank hY'.1 uF (r + 1) huF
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
    let hpRelDim : IsPureRelativeDimensionDMStacks p.left r :=
      stackProjectiveBundle_isPureRelativeDimension hY.1 F_et (Nat.succ_pos r) hF_et
    let P' := (stackProjectiveBundleStack Y' hY'.1 uF_et huF_et)
    let p' := (stackProjectiveBundleProj Y' hY'.1 uF_et huF_et)
    let hP' : IsDeligneMumford P'.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P' :=
      ⟨stackProjectiveBundle_isDeligneMumford hY'.1 uF_et huF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY'.1 hY'.2.1 uF_et huF_et,
        stackProjectiveBundle_isFiniteType hY'.1 hY'.2.2 uF_et huF_et⟩
    let hpFlat' : IsFlatMorphismDMStacks p'.left :=
      stackProjectiveBundle_isFlat hY'.1 uF_et huF_et
    let hpRelDim' : IsPureRelativeDimensionDMStacks p'.left r :=
      stackProjectiveBundle_isPureRelativeDimension hY'.1 uF_et (Nat.succ_pos r) huF_et
    ∀ (uP : StackOver.Hom P' P) (huP : IsProperMorphismDMStacks hP' hP uP)
        (hCart : IsTwoCartesian uP.left p'.left p.left u.left),
      chowProperPushforward K (m + (r : ℤ)) hP' hP uP huP
          (rationalChowFlatPullback hP' hY' p' hpFlat' r hpRelDim' m γ) =
        rationalChowFlatPullback hP hY p hpFlat r hpRelDim m
          (chowProperPushforward K m hY' hY u hu γ) := by
  intro uF huF F_et hF_et uF_et huF_et P p hP hpFlat hpRelDim P' p' hP' hpFlat' hpRelDim'
    uP huP hCart
  have hsq : IsTwoCartesian p'.left uP.left u.left p.left := isTwoCartesian_swap hCart
  have h := openImmersionPushforward_baseChange Y P Y' P' hY hP hY' hP' p u uP p' r
    hpFlat hpRelDim hu huP hpFlat' hpRelDim' hsq m (m + (r : ℤ)) rfl γ
  exact h.symm

end HodgeAtoms.Stack
