module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalHomologyIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.diagonal_square_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pair_cube

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.change_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.point_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.split_pair
import TauCeti.AlgebraicGeometry.Stack.Yoneda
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


set_option backward.isDefEq.respectTransparency false in
/-- The comparison map carries the two universal sections to the given
sections and agrees with their common restriction at the closed point. -/
theorem affineObstruction_change_pair {U T : Scheme.{u}} {S : StackInGroupoids.{u}}
    (i : Rep U ⟶ Rep T) (q : Rep U ⟶ S.toSchPseudofunctor) (p a : Rep T ⟶ Rep U)
    (hp : i ≫ p ≅ 𝟙 (Rep U))
    (x r : Rep T ⟶ TauCeti.Stack.twoFiberProduct.{u+1,u} q (p ≫ q))
    (hx : i ≫ x ≅ i ≫ r)
    (lx : x ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q (p ≫ q) ≅ a)
    (rx : x ≫ TauCeti.Stack.twoFiberProduct.snd.{u+1,u} q (p ≫ q) ≅ 𝟙 (Rep T))
    (lr : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q (p ≫ q) ≅ p)
    (rr : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u+1,u} q (p ≫ q) ≅ 𝟙 (Rep T))
    (_hr : lr.hom ▷ q ≫ (λ_ (p ≫ q)).inv =
      (α_ r (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q (p ≫ q)) q).hom ≫
        r ◁ (twoFibreProductComm.{u,u+1} q (p ≫ q)).hom ≫
        (α_ r (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} q (p ≫ q)) (p ≫ q)).inv ≫
        rr.hom ▷ (p ≫ q)) :
    let d := Fst p
    let b := Snd p
    let c := twoFibreProductComm.{u,u+1} p p
    ∃ (εq : a ≫ q ≅ p ≫ q) (s : Rep U ⟶ Prod p) (k : Rep T ⟶ Prod b)
    (m : Prod p ⟶ TauCeti.Stack.twoFiberProduct.{u+1,u} q (p ≫ q))
    (lm : m ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q (p ≫ q) ≅ d ≫ a)
    (rm : m ≫ TauCeti.Stack.twoFiberProduct.snd.{u+1,u} q (p ≫ q) ≅ b),
    lm.hom ▷ q ≫ ((α_ d a q) ≪≫ Bicategory.whiskerLeftIso d εq ≪≫
      (α_ d p q).symm ≪≫ Bicategory.whiskerRightIso c q ≪≫ (α_ b p q)).hom =
      (α_ m (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q (p ≫ q)) q).hom ≫
        m ◁ (twoFibreProductComm.{u,u+1} q (p ≫ q)).hom ≫
        (α_ m (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} q (p ≫ q)) (p ≫ q)).inv ≫
        rm.hom ▷ (p ≫ q) ∧
    Nonempty (s ≫ StackDiagonal b ≅ i ≫ k) ∧
    Nonempty (s ≫ d ≅ i) ∧
    Nonempty (s ≫ m ≅ i ≫ x) ∧
    Nonempty ((k ≫ Fst b) ≫ m ≅ r) ∧
    Nonempty ((k ≫ Snd b) ≫ m ≅ x) := by
  intro d b c
  obtain ⟨s,k,σ,sd,⟨zd⟩,⟨zb⟩,⟨wd⟩,⟨wb⟩,⟨sw⟩⟩ := affineObstruction_split_pair i p hp
  let z := k ≫ Fst b
  let w := k ≫ Snd b
  let t := LocallyDiscrete.mk (op T)
  let o : (Rep T).obj t := ULift.up (Discrete.mk (𝟙 T))
  have thin : ∀ (a b : (Rep U).obj t) (f g : a ⟶ b), f = g := by
    intro a b f g
    exact Subsingleton.elim (α := ((a.down : Discrete (T ⟶ U)) ⟶ b.down)) _ _
  let h : (z ≫ d) ≫ x ≅ (z ≫ d) ≫ r :=
    Bicategory.whiskerRightIso zd x ≪≫ (α_ p i x) ≪≫ Bicategory.whiskerLeftIso p hx ≪≫
      (α_ p i r).symm ≪≫ Bicategory.whiskerRightIso zd.symm r
  obtain ⟨εq,hε⟩ := affineObstruction_section_cell q p a x lx rx
  obtain ⟨m,lm,rm,hm,⟨ez⟩,⟨ew⟩⟩ := affineObstruction_change_map q p a εq d b c x r
    lx rx hε lr rr _hr t o thin z w zb wb wd h
  let Y := twoFibreProductStack (X := schemeStack U) (Y := S) (Z := schemeStack T) q (p ≫ q)
  let F := (StackInGroupoids.yonedaEquiv T Y).functor
  let zr : z ≫ m ≅ r := F.preimageIso (X := z ≫ m) (Y := r) ez
  let wx : w ≫ m ≅ x := F.preimageIso (X := w ≫ m) (Y := x) ew
  exact ⟨εq,s,k,m,lm,rm,hm,σ,sd,⟨Bicategory.whiskerRightIso sw m ≪≫
    (α_ i w m) ≪≫ Bicategory.whiskerLeftIso i wx⟩,⟨zr⟩,⟨wx⟩⟩

end HodgeAtoms.Stack
