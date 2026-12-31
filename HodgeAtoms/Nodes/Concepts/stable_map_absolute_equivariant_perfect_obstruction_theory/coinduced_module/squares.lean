module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.forgetting_piece_square_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.Concepts.two_cartesian_square_cancellation
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

/-!
# Cartesian squares between the faces of a group action
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

set_option backward.isDefEq.respectTransparency false

/-- Exchanging the two projections of a 2-Cartesian square inverts its commutation cell. -/
theorem exists_twoCartesianSquareAt_swap {A B C D : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom B D} {g : StackInGroupoids.Hom C D} {k : StackInGroupoids.Hom A B}
    {p : StackInGroupoids.Hom A C} (sq : TwoCartesianSquareAt f g k p) :
    ∃ sq' : TwoCartesianSquareAt g f p k,
      cartesianSquareCell sq' = (cartesianSquareCell sq).symm := by
  have key : ∀ (Q : TwoCartesianSquare f g) (h₁ : Q.apex = A.toSchPseudofunctor)
      (h₂ : HEq Q.fst k) (h₃ : HEq Q.snd p), ∃ sq' : TwoCartesianSquareAt g f p k,
        cartesianSquareCell sq' =
          (cartesianSquareCell (TwoCartesianSquareAt.mk Q h₁ h₂ h₃)).symm := by
    intro Q h₁ h₂ h₃
    obtain ⟨Q', e₁, e₂, e₃, e₄⟩ := twoCartesianSquare_swap_exact Q
    refine ⟨TwoCartesianSquareAt.mk Q' (e₁.trans h₁) (e₂.trans h₃) (e₃.trans h₂), ?_⟩
    rw [cartesianSquareCell_eq_comm, cartesianSquareCell_eq_comm]
    obtain ⟨_, _, _, P, k', p', c, _⟩ := Q
    obtain ⟨_, _, _, P', p'', k'', c', _⟩ := Q'
    dsimp only at h₁ h₂ h₃ e₁ e₂ e₃ e₄
    subst h₁ e₁
    cases eq_of_heq h₂
    cases eq_of_heq h₃
    cases eq_of_heq e₂
    cases eq_of_heq e₃
    cases eq_of_heq e₄
    refine (TwoCartesianSquareAt.comm_mk_self _ rfl HEq.rfl HEq.rfl).trans ?_
    refine congrArg Iso.symm ?_
    symm
    exact TwoCartesianSquareAt.comm_mk_self _ rfl HEq.rfl HEq.rfl
  obtain ⟨sq', h⟩ := key sq.square sq.apex_eq sq.fst_heq sq.snd_heq
  exact ⟨sq', h.trans (by rw [TwoCartesianSquareAt.mk_eq])⟩

/-- A 2-Cartesian square with named boundary shows that its four maps are 2-Cartesian. -/
theorem isTwoCartesian_of_squareAt {A B C D : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom B D} {g : StackInGroupoids.Hom C D} {k : StackInGroupoids.Hom A B}
    {p : StackInGroupoids.Hom A C} (sq : TwoCartesianSquareAt f g k p) : IsTwoCartesian k p f g :=
  ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩

private theorem va {A B C D : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B)
    (g : StackInGroupoids.Hom B C) (h : StackInGroupoids.Hom C D) :
    (f ≫ₛ g) ≫ₛ h = f ≫ₛ (g ≫ₛ h) := Category.assoc (obj := StackInGroupoids.{u}) f g h

/-- The strictly commuting square `k ≫ f = c ≫ s` of stacks is 2-Cartesian, with the
commutation cell given by that equality. -/
def IsStrictTwoCartesian {A B X Y : StackInGroupoids.{u}}
    (k : StackInGroupoids.Hom A X) (c : StackInGroupoids.Hom A B) (f : StackInGroupoids.Hom X Y)
    (s : StackInGroupoids.Hom B Y) (comm : k ≫ₛ f = c ≫ₛ s) : Prop :=
  ∃ sq : TwoCartesianSquareAt s f c k, cartesianSquareCell sq = eqc comm.symm

theorem isStrictTwoCartesian_iff {A B X Y : StackInGroupoids.{u}}
    {k : StackInGroupoids.Hom A X} {c : StackInGroupoids.Hom A B} {f : StackInGroupoids.Hom X Y}
    {s : StackInGroupoids.Hom B Y} {comm : k ≫ₛ f = c ≫ₛ s} :
    IsStrictTwoCartesian k c f s comm ↔
      ∃ sq : TwoCartesianSquareAt s f c k, cartesianSquareCell sq = eqc comm.symm := by
  rw [IsStrictTwoCartesian]

/-- A strictly commuting 2-Cartesian square is 2-Cartesian. -/
theorem IsStrictTwoCartesian.isTwoCartesian {A B X Y : StackInGroupoids.{u}}
    {k : StackInGroupoids.Hom A X} {c : StackInGroupoids.Hom A B} {f : StackInGroupoids.Hom X Y}
    {s : StackInGroupoids.Hom B Y} {comm : k ≫ₛ f = c ≫ₛ s}
    (h : IsStrictTwoCartesian k c f s comm) : IsTwoCartesian c k s f := by
  obtain ⟨sq, -⟩ := isStrictTwoCartesian_iff.mp h
  exact isTwoCartesian_of_squareAt sq

/-- Cancellation of 2-Cartesian squares over a scheme, for a strictly commuting square. -/
theorem isStrictTwoCartesian_of_outer {S : Scheme.{u}} {A B X Y D : StackInGroupoids.{u}}
    (k : StackInGroupoids.Hom A X) (c : StackInGroupoids.Hom A B) (f : StackInGroupoids.Hom X Y)
    (s : StackInGroupoids.Hom B Y) (q : StackInGroupoids.Hom B D)
    (t : StackInGroupoids.Hom Y (schemeStack S)) (d : StackInGroupoids.Hom D (schemeStack S))
    (hB : IsTwoCartesian s q t d) (hA : IsTwoCartesian k (c ≫ₛ q) (f ≫ₛ t) d)
    (comm : k ≫ₛ f = c ≫ₛ s) :
    IsStrictTwoCartesian k c f s comm := by
  rw [isStrictTwoCartesian_iff]
  obtain ⟨sq, hsq⟩ := exists_squareAt_of_outer k c f s q t d hB (c ≫ₛ q) rfl (f ≫ₛ t) rfl hA
    (eqc comm)
  obtain ⟨sq', hsq'⟩ := exists_twoCartesianSquareAt_swap sq
  refine ⟨sq', hsq'.trans ?_⟩
  rw [hsq]
  exact Iso.ext rfl

/-- For products over a scheme `S`: if `U = Γ × X`, `P = Γ × Γ` and `T = P × X`, then the map
`T ⟶ U` which forgets the first factor `Γ` is the base change of `Γ ⟶ S`. -/
theorem isTwoCartesian_of_products {S : Scheme.{u}} {Γ X U P T : StackInGroupoids.{u}}
    {γ : StackInGroupoids.Hom Γ (schemeStack S)} {β : StackInGroupoids.Hom X (schemeStack S)}
    {δ : StackInGroupoids.Hom P (schemeStack S)}
    {g : StackInGroupoids.Hom U Γ} {p : StackInGroupoids.Hom U X}
    {s₁ s₂ : StackInGroupoids.Hom P Γ} {t₁ : StackInGroupoids.Hom T P}
    {t₂ : StackInGroupoids.Hom T X} {q : StackInGroupoids.Hom T U}
    (hU : IsTwoCartesian p g β γ) (hP : IsTwoCartesian s₂ s₁ γ γ) (hT : IsTwoCartesian t₂ t₁ β δ)
    (hδ : δ = s₂ ≫ₛ γ) (hg : q ≫ₛ g = t₁ ≫ₛ s₂) (hp : q ≫ₛ p = t₂) :
    IsTwoCartesian q (t₁ ≫ₛ s₁) (g ≫ₛ γ) γ := by
  subst hδ hp
  have h := isStrictTwoCartesian_of_outer t₁ q s₂ g p γ β (isTwoCartesian_swap hU)
    (isTwoCartesian_swap hT) hg.symm
  exact isTwoCartesian_swap (isTwoCartesian_paste_left (isTwoCartesian_swap hP)
    (isTwoCartesian_swap h.isTwoCartesian) rfl rfl)

variable {S : Scheme.{u}} {G : Over S} {X : StackInGroupoids.{u}}
  {tB : StackInGroupoids.Hom X (schemeStack S)}

local notation "gB" => groupToBase (G := G)
set_option quotPrecheck false in
local notation "pr(" t ")" => groupSchemeActionProjectionPseudofunctor G ⟨_, t⟩

/-- The two maps of a fibre product over a scheme to the base are equal. -/
theorem twoFiberProduct_base_comm {F H : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom F (schemeStack S)) (g : StackInGroupoids.Hom H (schemeStack S)) :
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g :
        StackInGroupoids.Hom (twoFibreProductStack f g) F) ≫ₛ f =
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g :
        StackInGroupoids.Hom (twoFibreProductStack f g) H) ≫ₛ g :=
  strongTrans_eq_of_pt (P := yoneda.obj S) fun _ x => Discrete.eq_of_hom x.iso.hom

variable [GrpObj G] (a : DmStackGroupAction (G := G) X tB)

/-- The triple product is the product of `G` with the action product along the face that forgets
the outer group element. -/
theorem isTwoCartesian_faceDrop :
    IsTwoCartesian a.faceDrop ((a.assoc ≫ₛ a.actWhisker) ≫ₛ actFst (G := G) tB)
      (a.smul ≫ₛ tB) gB := by
  have h := isTwoCartesian_of_products (q := a.faceDrop)
    (isTwoCartesian_groupSchemeActionProjection (G := G) (toBaseX := tB))
    (isTwoCartesian_snd_fst gB gB) (isTwoCartesian_snd_fst (gSqToS (G := G)) tB)
    (twoFiberProduct_base_comm gB gB) a.faceDrop_fst a.faceDrop_snd
  have hb : (a.assoc ≫ₛ a.actWhisker) ≫ₛ actFst (G := G) tB =
      tripFst (G := G) tB ≫ₛ gSqFst (G := G) :=
    (va _ _ _).trans ((congrArg (a.assoc ≫ₛ ·) a.actWhisker_fst).trans a.assoc_fst)
  have ht : a.smul ≫ₛ tB = actFst (G := G) tB ≫ₛ gB :=
    a.smul_over.trans (twoFiberProduct_base_comm gB tB).symm
  rw [hb, ht]
  exact h

/-- The faces `b : (g, h, x) ↦ (g, h x)` and `q : (g, h, x) ↦ (h, x)` form a 2-Cartesian square
over the projection and the action. -/
theorem isStrictTwoCartesian_action :
    IsStrictTwoCartesian a.faceDrop (a.assoc ≫ₛ a.actWhisker) a.smul pr(tB)
      (equivariantLinearization_hbq S G a).symm :=
  isStrictTwoCartesian_of_outer a.faceDrop (a.assoc ≫ₛ a.actWhisker) a.smul pr(tB)
    (actFst (G := G) tB) tB gB
    (isTwoCartesian_groupSchemeActionProjection (G := G) (toBaseX := tB))
    (isTwoCartesian_faceDrop a) (equivariantLinearization_hbq S G a).symm

end HodgeAtoms
