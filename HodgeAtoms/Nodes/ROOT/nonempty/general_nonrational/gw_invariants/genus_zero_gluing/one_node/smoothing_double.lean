module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_from_lifts.relative_dimension_exists
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

/-! # The double of a family over the curves it is pulled back from -/

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- Two 2-Cartesian squares over the same maps, one of them the canonical one: if the fibre product of
`x` and `y` is a separated Deligne–Mumford stack of finite type, so is every other apex. -/
theorem isSeparatedDMFiniteType_of_isTwoCartesian {P X Y B : StackOver S₀} {p : StackOver.Hom P X}
    {r : StackInGroupoids.Hom P.X Y.X} {x : StackOver.Hom X B} {y : StackOver.Hom Y B}
    (h : IsTwoCartesian p.left r x.left y.left)
    (H : IsSeparatedDMFiniteType (StackOver.twoFibreProduct x y)) : IsSeparatedDMFiniteType P := by
  obtain ⟨e, he, -, j, hj⟩ := exists_apex_equivalence_both_edges (twoFibreProduct_cartesian x y) h
  obtain ⟨j'⟩ := nonempty_iso_of_modification_isIso j hj
  let e' : (StackOver.twoFibreProduct x y).X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor := e
  let p' : P.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := p.left
  let b : X.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor := X.toBase
  let f' : (StackOver.twoFibreProduct x y).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    (StackOver.twoFibreProductFst x y).left
  let j'' : e' ≫ p' ≅ f' := j'
  have h1 : e.vcomp (p.left.vcomp X.toBase) = (StackOver.twoFibreProductFst x y).left.vcomp X.toBase :=
    hom_schemeStack_eq_of_iso ((Bicategory.associator e' p' b).symm ≪≫ Bicategory.whiskerRightIso j'' b)
  have h2 : p.left.vcomp X.toBase = P.toBase := Over.w p
  have h3 : (StackOver.twoFibreProductFst x y).left.vcomp X.toBase = (StackOver.twoFibreProduct x y).toBase :=
    Over.w (StackOver.twoFibreProductFst x y)
  have h4 : e.vcomp P.toBase = (StackOver.twoFibreProduct x y).toBase := by
    rw [← h2, ← h3]
    exact h1
  exact isSeparatedDMFiniteType_of_isFiberwiseEquiv (Over.homMk e h4)
    ((StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mpr fun T => he (Opposite.op T)) H

/-- Let `S ⟶ M` be the pullback of `q : C ⟶ B` along `h₀ : M ⟶ B`, by `h : S ⟶ C`. Then `S ×_C S` is the
fibre product of `S` and `M` over `B`; so it is a separated Deligne–Mumford stack of finite type if the
latter is. -/
theorem isSeparatedDMFiniteType_double_of_isTwoCartesian {S M C B : StackOver S₀} {h : StackOver.Hom S C}
    {ρ : StackInGroupoids.Hom S.X M.X} {q : StackInGroupoids.Hom C.X B.X} {h₀ : StackOver.Hom M B}
    (sq : IsTwoCartesian h.left ρ q h₀.left) (x : StackOver.Hom S B) (hx : x.left = h.left.vcomp q)
    (H : IsSeparatedDMFiniteType (StackOver.twoFibreProduct x h₀)) :
    IsSeparatedDMFiniteType (StackOver.twoFibreProduct h h) := by
  have h1 := isTwoCartesian_paste_left (isTwoCartesian_swap sq)
    (isTwoCartesian_swap (twoFibreProduct_cartesian h h)) rfl hx
  exact isSeparatedDMFiniteType_of_isTwoCartesian (x := x) (y := h₀)
    (p := StackOver.twoFibreProductFst h h) (isTwoCartesian_swap h1) H

/-- **The relative data of a smooth family pulled back from the base.** Let the smooth stack `S` of dimension
`s`, with a substack `N` of dimension `s - 2`, be the pullback of `q : C ⟶ B` along a smooth map `h₀ : M ⟶ B`
that is separated. Let `C` be smooth of dimension `c`, and suppose the fibre products of `S` and `M` over `B` are
separated Deligne–Mumford stacks of finite type. Then `h : S ⟶ C` has a relative dimension, it is separated, and
`S ×_C S` is a separated Deligne–Mumford stack of finite type. -/
theorem exists_relativeData_of_square {S N M C B : StackOver S₀} {h : StackOver.Hom S C}
    {ρ : StackInGroupoids.Hom S.X M.X} {q : StackInGroupoids.Hom C.X B.X} {h₀ : StackOver.Hom M B}
    (sq : IsTwoCartesian h.left ρ q h₀.left) (hq : q.vcomp B.toBase = C.toBase)
    (sm : IsRepresentableWith (HoldsViaSome @Smooth) h.left) (sep : IsRepresentableWith IsSeparatedHom h₀.left)
    (hS : IsSeparatedDMFiniteType S) {s c : ℤ} (dS : SmoothAlgebraicStackOfDimension S s)
    (dN : SmoothAlgebraicStackOfDimension N (s - 2)) (i : StackOver.Hom N S)
    (dC : SmoothAlgebraicStackOfDimension C c)
    (H : ∀ x : StackOver.Hom S B, IsSeparatedDMFiniteType (StackOver.twoFibreProduct x h₀)) :
    ∃ (s' : ℤ) (l : ℕ), SmoothAlgebraicStackOfDimension S s' ∧ SmoothAlgebraicStackOfDimension N (s' - 2) ∧
      c + l = s' ∧ IsPureRelativeDimensionDMStacks h.left l ∧ IsRepresentableWith IsSeparatedHom h.left ∧
      IsSeparatedDMFiniteType (StackOver.twoFibreProduct h h) := by
  obtain ⟨s', l, d1, d2, hl, hp⟩ := exists_relativeDimension_of_smooth hS.1 dS dN i dC h sm
  let q' : StackOver.Hom C B := Over.homMk q hq
  let x : StackOver.Hom S B := @CategoryStruct.comp _ _ S.toOver C.toOver B.toOver h q'
  exact ⟨s', l, d1, d2, hl, hp, isRepresentableWith_fst_of_isTwoCartesian sq sep,
    isSeparatedDMFiniteType_double_of_isTwoCartesian sq x rfl (H x)⟩

end HodgeAtoms.Stack
