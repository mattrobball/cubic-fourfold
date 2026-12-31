module

public import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedLiftPair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedLiftReduction_existsUnique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedLiftPoint.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroFibreComparison.api
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "restrict" X:max i:max =>
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.op i).toLoc).toFunctor
set_option quotPrecheck false in
local notation "component" p:max T:max => (Pseudofunctor.StrongTrans.app p (.mk (op T))).toFunctor

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

set_option quotPrecheck false in
local notation "TestPoint" g:max T:max =>
  (component g T).obj (ULift.up (Discrete.mk (𝟙 T)))

set_option quotPrecheck false in
local notation "LiftOf" i:max p:max g:max h:max γ:max T:max T':max =>
  squareZeroLiftCategory i p (TestPoint g T) (TestPoint h T')
    (squareZeroFibreComparison i p g h γ)

set_option hygiene false in
set_option quotPrecheck false in
local notation "StackDiagonal" p:max => relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) p

set_option quotPrecheck false in
local notation "BaseChanged" p:max h:max => twoFibreProductStack p h

/-- Replacing the first lift `x` by an isomorphic lift `x'` changes the diagonal
square of the pair of lifts by a 2-isomorphism of its bottom arrows. For any
square `(s, θ, e)` for `(x, y)` and any square `(s', θ', e')` for `(x', y)` with
the reduction cells of `squareZeroBaseChangedLiftPairSquare_exists`, there is
`β : s ≅ s'` with `θ ≪≫ (h_i ◁ β) = θ'`. -/
theorem squareZeroBaseChangedLiftPairSquare_congr_first
    {X S : StackInGroupoids.{u}} {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    {x x' : LiftOf i p g h' γ T T'} (y : LiftOf i p g h' γ T T') (ex : x ≅ x') :
    let Y := BaseChanged p h'
    let q : StackInGroupoids.Hom Y (schemeStack T') :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'
    let D := twoFibreProductStack q q
    let δ : StackInGroupoids.Hom Y D := StackDiagonal q
    let t := (squareZeroBaseChangedPoint i p g h' γ).1
    let pair := squareZeroBaseChangedLiftPair i p g h' γ x y
    let pair' := squareZeroBaseChangedLiftPair i p g h' γ x' y
    let αx := (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x).exists.choose
    let αx' := (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x').exists.choose
    let αy := (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ y).exists.choose
    let idY : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := 𝟙 _
    let H := (twoFibreProduct_universal.{u, u + 1, u, u + 1} (C := Scheme.{u})
      (F := Y.toSchPseudofunctor) (G := Rep T') (H := Y.toSchPseudofunctor)
      q q Y.toSchPseudofunctor).1 idY idY (Iso.refl (idY ≫ q))
    let eL : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q ≅ idY := H.choose_spec.choose
    let eR : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q ≅ idY :=
      H.choose_spec.choose_spec.choose
    let l := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eL ⟨op T⟩)
    let r := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eR ⟨op T⟩)
    ∀ (s s' : Rep T' ⟶ D.toSchPseudofunctor) (θ : t ≫ δ ≅ schemeStackMap i ≫ s)
      (θ' : t ≫ δ ≅ schemeStackMap i ≫ s') (e : TestPoint s T' ≅ pair)
      (e' : TestPoint s' T' ≅ pair'),
      (squareZeroFibreComparison (X := Y) (S := D) i δ t s θ ≪≫
        (restrict D i).mapIso e).hom.fst ≫ αx.hom = (l.app (TestPoint t T)).hom →
      (squareZeroFibreComparison (X := Y) (S := D) i δ t s θ ≪≫
        (restrict D i).mapIso e).hom.snd ≫ αy.hom = (r.app (TestPoint t T)).hom →
      (squareZeroFibreComparison (X := Y) (S := D) i δ t s' θ' ≪≫
        (restrict D i).mapIso e').hom.fst ≫ αx'.hom = (l.app (TestPoint t T)).hom →
      (squareZeroFibreComparison (X := Y) (S := D) i δ t s' θ' ≪≫
        (restrict D i).mapIso e').hom.snd ≫ αy.hom = (r.app (TestPoint t T)).hom →
      ∃ β : s ≅ s',
        θ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap i) β = θ' := by
  intro Y q D δ t pair pair' αx αx' αy idY H eL eR l r s s' θ θ' e e' hx hy hx' hy'
  -- the base-changed lift points of `x` and `x'`, and the transport of reductions
  obtain ⟨a, ha₁, ha₂⟩ := squareZeroBaseChangedLiftPoint_mapIso i p g h' γ ex
  have hred : (restrict Y i).mapIso a ≪≫ αx' = αx :=
    squareZeroBaseChangedLiftReduction_mapIso i p g h' γ ex a ha₁ ha₂ αx αx'
      (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x).exists.choose_spec
      (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x').exists.choose_spec
  have hred' : (restrict Y i).map a.hom ≫ αx'.hom = αx.hom := congrArg Iso.hom hred
  -- the isomorphism of pairs: `a` on the first lift point, identity on the second
  let P : pair ≅ pair' := CategoricalPullback.mkIso a (Iso.refl _) Discrete.hom_eq
  let c := squareZeroFibreComparison (X := Y) (S := D) i δ t s θ ≪≫ (restrict D i).mapIso e
  let c' := squareZeroFibreComparison (X := Y) (S := D) i δ t s' θ' ≪≫ (restrict D i).mapIso e'
  have key : c ≪≫ (restrict D i).mapIso P = c' := by
    apply Iso.ext
    apply CategoricalPullback.hom_ext
    · change c.hom.fst ≫ (restrict Y i).map a.hom = c'.hom.fst
      apply (Iso.cancel_iso_hom_right _ _ αx').1
      exact (Category.assoc _ _ _).trans ((congrArg (c.hom.fst ≫ ·) hred').trans
        (hx.trans hx'.symm))
    · change c.hom.snd ≫ (restrict Y i).map (𝟙 _) = c'.hom.snd
      exact ((congrArg (c.hom.snd ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
        (Category.comp_id _)).trans
        ((Iso.cancel_iso_hom_right _ _ αy).1 (hy.trans hy'.symm))
  -- the 2-isomorphism of bottom arrows
  let E : TestPoint s T' ≅ TestPoint s' T' := e ≪≫ P ≪≫ e'.symm
  let β : s ≅ s' := (StackInGroupoids.yonedaEquiv T' D).functor.preimageIso E
  refine ⟨β, ?_⟩
  have hβ : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β ⟨op T'⟩)).app
      (ULift.up (Discrete.mk (𝟙 T'))) = E := by
    apply Iso.ext
    have h2 : (β.hom.as.app ⟨op T'⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 T'))) =
        (StackInGroupoids.yonedaEquiv T' D).functor.map β.hom :=
      (Pseudofunctor.yonedaEvaluation_map (F := D.toSchPseudofunctor) (X := T') β.hom).symm
    exact (congrArg (fun z => Cat.Hom₂.toNatTrans z |>.app (ULift.up (Discrete.mk (𝟙 T'))))
      (Pseudofunctor.StrongTrans.isoApp_hom β ⟨op T'⟩)).trans
      (h2.trans (Functor.map_preimage _ _))
  have hC : squareZeroFibreComparison (X := Y) (S := D) i δ t s' θ' =
      squareZeroFibreComparison (X := Y) (S := D) i δ t s θ ≪≫ (restrict D i).mapIso E := by
    have h1 : squareZeroFibreComparison (X := Y) (S := D) i δ t s' θ' =
        c' ≪≫ (restrict D i).mapIso e'.symm := by
      apply Iso.ext
      simp [c']
    rw [h1, ← key]
    apply Iso.ext
    simp [c, E]
  exact ((squareZeroFibreComparison_whiskerLeft i δ t θ β θ').2
    (hC.trans (congrArg (fun z => squareZeroFibreComparison (X := Y) (S := D) i δ t s θ ≪≫
      (restrict D i).mapIso z) hβ.symm))).symm

/-- Replacing the second lift `y` by an isomorphic lift `y'` changes the diagonal
square of the pair of lifts by a 2-isomorphism of its bottom arrows. For any
square `(s, θ, e)` for `(x, y)` and any square `(s', θ', e')` for `(x, y')` with
the reduction cells of `squareZeroBaseChangedLiftPairSquare_exists`, there is
`β : s ≅ s'` with `θ ≪≫ (h_i ◁ β) = θ'`. -/
theorem squareZeroBaseChangedLiftPairSquare_congr_second
    {X S : StackInGroupoids.{u}} {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (x : LiftOf i p g h' γ T T') {y y' : LiftOf i p g h' γ T T'} (ey : y ≅ y') :
    let Y := BaseChanged p h'
    let q : StackInGroupoids.Hom Y (schemeStack T') :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'
    let D := twoFibreProductStack q q
    let δ : StackInGroupoids.Hom Y D := StackDiagonal q
    let t := (squareZeroBaseChangedPoint i p g h' γ).1
    let pair := squareZeroBaseChangedLiftPair i p g h' γ x y
    let pair' := squareZeroBaseChangedLiftPair i p g h' γ x y'
    let αx := (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x).exists.choose
    let αy := (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ y).exists.choose
    let αy' := (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ y').exists.choose
    let idY : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := 𝟙 _
    let H := (twoFibreProduct_universal.{u, u + 1, u, u + 1} (C := Scheme.{u})
      (F := Y.toSchPseudofunctor) (G := Rep T') (H := Y.toSchPseudofunctor)
      q q Y.toSchPseudofunctor).1 idY idY (Iso.refl (idY ≫ q))
    let eL : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q ≅ idY := H.choose_spec.choose
    let eR : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q ≅ idY :=
      H.choose_spec.choose_spec.choose
    let l := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eL ⟨op T⟩)
    let r := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eR ⟨op T⟩)
    ∀ (s s' : Rep T' ⟶ D.toSchPseudofunctor) (θ : t ≫ δ ≅ schemeStackMap i ≫ s)
      (θ' : t ≫ δ ≅ schemeStackMap i ≫ s') (e : TestPoint s T' ≅ pair)
      (e' : TestPoint s' T' ≅ pair'),
      (squareZeroFibreComparison (X := Y) (S := D) i δ t s θ ≪≫
        (restrict D i).mapIso e).hom.fst ≫ αx.hom = (l.app (TestPoint t T)).hom →
      (squareZeroFibreComparison (X := Y) (S := D) i δ t s θ ≪≫
        (restrict D i).mapIso e).hom.snd ≫ αy.hom = (r.app (TestPoint t T)).hom →
      (squareZeroFibreComparison (X := Y) (S := D) i δ t s' θ' ≪≫
        (restrict D i).mapIso e').hom.fst ≫ αx.hom = (l.app (TestPoint t T)).hom →
      (squareZeroFibreComparison (X := Y) (S := D) i δ t s' θ' ≪≫
        (restrict D i).mapIso e').hom.snd ≫ αy'.hom = (r.app (TestPoint t T)).hom →
      ∃ β : s ≅ s',
        θ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap i) β = θ' := by
  intro Y q D δ t pair pair' αx αy αy' idY H eL eR l r s s' θ θ' e e' hx hy hx' hy'
  -- the base-changed lift points of `y` and `y'`, and the transport of reductions
  obtain ⟨a, ha₁, ha₂⟩ := squareZeroBaseChangedLiftPoint_mapIso i p g h' γ ey
  have hred : (restrict Y i).mapIso a ≪≫ αy' = αy :=
    squareZeroBaseChangedLiftReduction_mapIso i p g h' γ ey a ha₁ ha₂ αy αy'
      (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ y).exists.choose_spec
      (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ y').exists.choose_spec
  have hred' : (restrict Y i).map a.hom ≫ αy'.hom = αy.hom := congrArg Iso.hom hred
  -- the isomorphism of pairs: identity on the first lift point, `a` on the second
  let P : pair ≅ pair' := CategoricalPullback.mkIso (Iso.refl _) a Discrete.hom_eq
  let c := squareZeroFibreComparison (X := Y) (S := D) i δ t s θ ≪≫ (restrict D i).mapIso e
  let c' := squareZeroFibreComparison (X := Y) (S := D) i δ t s' θ' ≪≫ (restrict D i).mapIso e'
  have key : c ≪≫ (restrict D i).mapIso P = c' := by
    apply Iso.ext
    apply CategoricalPullback.hom_ext
    · change c.hom.fst ≫ (restrict Y i).map (𝟙 _) = c'.hom.fst
      exact ((congrArg (c.hom.fst ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
        (Category.comp_id _)).trans
        ((Iso.cancel_iso_hom_right _ _ αx).1 (hx.trans hx'.symm))
    · change c.hom.snd ≫ (restrict Y i).map a.hom = c'.hom.snd
      apply (Iso.cancel_iso_hom_right _ _ αy').1
      exact (Category.assoc _ _ _).trans ((congrArg (c.hom.snd ≫ ·) hred').trans
        (hy.trans hy'.symm))
  -- the 2-isomorphism of bottom arrows
  let E : TestPoint s T' ≅ TestPoint s' T' := e ≪≫ P ≪≫ e'.symm
  let β : s ≅ s' := (StackInGroupoids.yonedaEquiv T' D).functor.preimageIso E
  refine ⟨β, ?_⟩
  have hβ : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β ⟨op T'⟩)).app
      (ULift.up (Discrete.mk (𝟙 T'))) = E := by
    apply Iso.ext
    have h2 : (β.hom.as.app ⟨op T'⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 T'))) =
        (StackInGroupoids.yonedaEquiv T' D).functor.map β.hom :=
      (Pseudofunctor.yonedaEvaluation_map (F := D.toSchPseudofunctor) (X := T') β.hom).symm
    exact (congrArg (fun z => Cat.Hom₂.toNatTrans z |>.app (ULift.up (Discrete.mk (𝟙 T'))))
      (Pseudofunctor.StrongTrans.isoApp_hom β ⟨op T'⟩)).trans
      (h2.trans (Functor.map_preimage _ _))
  have hC : squareZeroFibreComparison (X := Y) (S := D) i δ t s' θ' =
      squareZeroFibreComparison (X := Y) (S := D) i δ t s θ ≪≫ (restrict D i).mapIso E := by
    have h1 : squareZeroFibreComparison (X := Y) (S := D) i δ t s' θ' =
        c' ≪≫ (restrict D i).mapIso e'.symm := by
      apply Iso.ext
      simp [c']
    rw [h1, ← key]
    apply Iso.ext
    simp [c, E]
  exact ((squareZeroFibreComparison_whiskerLeft i δ t θ β θ').2
    (hC.trans (congrArg (fun z => squareZeroFibreComparison (X := Y) (S := D) i δ t s θ ≪≫
      (restrict D i).mapIso z) hβ.symm))).symm

end HodgeAtoms.Stack
