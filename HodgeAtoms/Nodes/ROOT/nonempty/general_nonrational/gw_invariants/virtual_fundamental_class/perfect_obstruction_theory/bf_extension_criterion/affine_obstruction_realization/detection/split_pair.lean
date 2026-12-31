module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalHomologyIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.diagonal_square_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pair_cube

/-!
# The square of relative diagonals given by a square of stacks
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "StackDiagonal" p:max => relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) p
set_option hygiene false in
set_option quotPrecheck false in
local notation "Fst" q:max => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
set_option hygiene false in
set_option quotPrecheck false in
local notation "Snd" q:max => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q
set_option hygiene false in
set_option quotPrecheck false in
local notation "Prod" q:max => TauCeti.Stack.twoFiberProduct.{u+1,u} q q
set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

/-- For a retraction p of i, the pairs (pi,1) and (1,1) define a square
to the relative diagonal of the second projection. -/
theorem affineObstruction_split_pair {U T : Scheme.{u}}
    (i : Rep U ⟶ Rep T) (p : Rep T ⟶ Rep U) (h : i ≫ p ≅ 𝟙 (Rep U)) :
    let b := Snd p
    ∃ (s : Rep U ⟶ Prod p) (k : Rep T ⟶ Prod b),
      Nonempty (s ≫ StackDiagonal b ≅ i ≫ k) ∧
      Nonempty (s ≫ Fst p ≅ i) ∧
      Nonempty ((k ≫ Fst b) ≫ Fst p ≅ p ≫ i) ∧
      Nonempty ((k ≫ Fst b) ≫ b ≅ 𝟙 (Rep T)) ∧
      Nonempty ((k ≫ Snd b) ≫ Fst p ≅ 𝟙 (Rep T)) ∧
      Nonempty ((k ≫ Snd b) ≫ b ≅ 𝟙 (Rep T)) ∧
      Nonempty (s ≅ i ≫ k ≫ Snd b) := by
  intro b
  let H := twoFibreProduct_universal.{u,u+1,u,u+1} (C := Scheme.{u}) p p
  let H' := twoFibreProduct_universal.{u,u+1,u,u+1} (C := Scheme.{u}) b b
  let c : (p ≫ i) ≫ p ≅ 𝟙 (Rep T) ≫ p :=
    (α_ p i p) ≪≫ Bicategory.whiskerLeftIso p h ≪≫ (ρ_ p) ≪≫ (λ_ p).symm
  obtain ⟨z,zl,zr,-⟩ := (H (Rep T)).1 (p ≫ i) (𝟙 _) c
  obtain ⟨w,wl,wr,-⟩ := (H (Rep T)).1 (𝟙 _) (𝟙 _) (Iso.refl _)
  obtain ⟨k,kl,kr,-⟩ := (H' (Rep T)).1 z w (zr ≪≫ wr.symm)
  let s := i ≫ w
  let sl : s ≫ Fst p ≅ i := (α_ i w _) ≪≫ Bicategory.whiskerLeftIso i wl ≪≫ (ρ_ i)
  let sr : s ≫ b ≅ i := (α_ i w _) ≪≫ Bicategory.whiskerLeftIso i wr ≪≫ (ρ_ i)
  let zl' : (i ≫ z) ≫ Fst p ≅ i := (α_ i z _) ≪≫ Bicategory.whiskerLeftIso i zl ≪≫
    (α_ i p i).symm ≪≫ Bicategory.whiskerRightIso h i ≪≫ (λ_ i)
  let zr' : (i ≫ z) ≫ b ≅ i := (α_ i z _) ≪≫ Bicategory.whiskerLeftIso i zr ≪≫ (ρ_ i)
  obtain ⟨e,-,-⟩ := exists_iso_of_whiskerRight_isos (𝓑 := SchPseudofunctor.{u})
    (comm := twoFibreProductComm.{u,u+1} p p) (μA := sl ≪≫ zl'.symm) (μB := sr ≪≫ zr'.symm)
    (H (Rep U)).2 (schemeStack_twoCell_eq (Rep U) _ _ _ _)
  let D := (H' (Prod p)).1 (𝟙 _) (𝟙 _) (Iso.refl _)
  let dl : StackDiagonal b ≫ Fst b ≅ 𝟙 _ := D.choose_spec.choose
  let dr : StackDiagonal b ≫ Snd b ≅ 𝟙 _ := D.choose_spec.choose_spec.choose
  let a : (s ≫ StackDiagonal b) ≫ Fst b ≅ (i ≫ k) ≫ Fst b :=
    (α_ s _ _) ≪≫ Bicategory.whiskerLeftIso s dl ≪≫ (ρ_ s) ≪≫ e ≪≫
      Bicategory.whiskerLeftIso i kl.symm ≪≫ (α_ i k _).symm
  let a' : (s ≫ StackDiagonal b) ≫ Snd b ≅ (i ≫ k) ≫ Snd b :=
    (α_ s _ _) ≪≫ Bicategory.whiskerLeftIso s dr ≪≫ (ρ_ s) ≪≫
      Bicategory.whiskerLeftIso i kr.symm ≪≫ (α_ i k _).symm
  obtain ⟨σ,-,-⟩ := exists_iso_of_whiskerRight_isos (𝓑 := SchPseudofunctor.{u})
    (comm := twoFibreProductComm.{u,u+1} b b) (μA := a) (μB := a')
    (H' (Rep U)).2 (schemeStack_twoCell_eq (Rep U) _ _ _ _)
  exact ⟨s, k, ⟨σ⟩, ⟨sl⟩, ⟨Bicategory.whiskerRightIso kl _ ≪≫ zl⟩,
    ⟨Bicategory.whiskerRightIso kl _ ≪≫ zr⟩, ⟨Bicategory.whiskerRightIso kr _ ≪≫ wl⟩,
    ⟨Bicategory.whiskerRightIso kr _ ≪≫ wr⟩, ⟨Bicategory.whiskerLeftIso i kr.symm⟩⟩

end HodgeAtoms.Stack
