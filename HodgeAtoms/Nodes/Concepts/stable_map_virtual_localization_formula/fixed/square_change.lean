module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api

/-!
# Changing the group in a square of action groupoids

The map induced around a square, followed by the pullback along a further map of the second row,
is the map induced around the pasted square. Hence a linearization compared through one action
groupoid is compared through any action groupoid that maps to it.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The three rearrangements in `squarePullbackMap_top`. -/
private theorem top_chain {C : Type*} [Category* C] {x₀ x₁ x₂ x₃ x₄ y₁ y₂ y₃ z₁ z₂ w₁ w₂ w₃ : C}
    {a : x₀ ⟶ x₁} {b : x₁ ⟶ x₂} {c : x₂ ⟶ x₃} {d : x₃ ⟶ x₄} {t : x₄ ⟶ y₁} {s : y₁ ⟶ y₂}
    {m : y₂ ⟶ y₃} {t' : x₃ ⟶ z₁} {d' : z₁ ⟶ y₁} {s' : z₁ ⟶ z₂} {d'' : z₂ ⟶ y₂}
    {r : x₂ ⟶ w₁} {c' : w₁ ⟶ z₁} {q : w₁ ⟶ w₂} {n : w₂ ⟶ w₃}
    {e : w₃ ⟶ z₂}
    (h₁ : d ≫ t = t' ≫ d') (h₂ : d' ≫ s = s' ≫ d'') (h₃ : r ≫ c' = c ≫ t')
    (h₄ : c' ≫ s' = q ≫ n ≫ e) :
    (a ≫ b ≫ c ≫ d) ≫ t ≫ s ≫ m = a ≫ (b ≫ r ≫ q) ≫ n ≫ e ≫ d'' ≫ m := by
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, ← reassoc_of% h₃, reassoc_of% h₄]

/-- Let `h ≅ j ≫ q`. The map induced around the square with sides `g ≫ i` and `h ≫ f`, followed by
the pullback along `j` of a map `ψ : q^* N ⟶ P`, is the map induced around the square with sides
`g ≫ i` and `j ≫ (q ≫ f)`. -/
theorem squarePullbackMap_top {F X F' X' X'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hF' : IsDeligneMumford F')
    (hX' : IsDeligneMumford X') (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (h : StackInGroupoids.Hom F' X')
    (j : StackInGroupoids.Hom F' X'') (q : StackInGroupoids.Hom X'' X')
    (c : Cell(F', X; g.vcomp i, h.vcomp f)) (c' : Cell(F', X'; h, j.vcomp q))
    {M : DifferentialStackModules X} {N : DifferentialStackModules X'}
    {P : DifferentialStackModules X''}
    (φ : (dmModulePullback f hX hX').obj M ⟶ N) (ψ : (dmModulePullback q hX' hX'').obj N ⟶ P) :
    squarePullbackMap hF hX hF' hX' i f g h c φ ≫
        (etalePullbackTwoIso hX' hF' c').hom.app N ≫
        (dmModulePullbackComp j q hF' hX'' hX').inv.app N ≫
        (dmModulePullback j hX'' hF').map ψ =
      squarePullbackMap hF hX hF' hX'' i (q.vcomp f) g j
        (c ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c' f ≪≫
          Pseudofunctor.StrongTrans.associator j q f)
        ((dmModulePullbackComp q f hX'' hX' hX).inv.app M ≫
          (dmModulePullback q hX' hX'').map φ ≫ ψ) := by
  have h₁ := (etalePullbackTwoIso hX' hF' c').hom.naturality φ
  have h₂ := (dmModulePullbackComp j q hF' hX'' hX').inv.naturality φ
  have h₃ := dmModulePullbackComp_inv_whiskerRight hX hX' hF' f c' M
  have h₄ := dmModulePullbackComp_inv_associator hX hX' hX'' hF' f q j M
  rw [squarePullbackMap_def, squarePullbackMap_def, etalePullbackTwoIso_trans,
    etalePullbackTwoIso_trans]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.map_comp]
  exact top_chain h₁ h₂ h₃ h₄

/-- A map `β` between the two pullbacks of `i^* M` which corresponds to the comparisons `x₂`, `y₂`
over the action groupoid `X''` corresponds to the comparisons `x`, `y` over `X'`, if `x₂`, `y₂` are
induced from `x`, `y` along `q : X'' ⟶ X'` and the cells of the squares are pasted. -/
theorem squarePullbackMap_change_group {F X F' X' X'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hF' : IsDeligneMumford F')
    (hX' : IsDeligneMumford X') (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom F' X')
    (j : StackInGroupoids.Hom F' X'') (q : StackInGroupoids.Hom X'' X')
    (p a : StackInGroupoids.Hom X' X) (p₂ a₂ : StackInGroupoids.Hom X'' X)
    (p' a' : StackInGroupoids.Hom F' F)
    (before : Cell(F', X; p'.vcomp i, h.vcomp p)) (after : Cell(F', X; a'.vcomp i, h.vcomp a))
    (before₂ : Cell(F', X; p'.vcomp i, j.vcomp p₂)) (after₂ : Cell(F', X; a'.vcomp i, j.vcomp a₂))
    (c' : Cell(F', X'; h, j.vcomp q))
    (ηp : Cell(X'', X; p₂, q.vcomp p)) (ηa : Cell(X'', X; a₂, q.vcomp a))
    (hbefore : before₂ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j ηp =
      before ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c' p ≪≫
        Pseudofunctor.StrongTrans.associator j q p)
    (hafter : after₂ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j ηa =
      after ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c' a ≪≫
        Pseudofunctor.StrongTrans.associator j q a)
    {M : DifferentialStackModules X} {N : DifferentialStackModules X'}
    {P : DifferentialStackModules X''}
    (x : (dmModulePullback p hX hX').obj M ⟶ N) (y : (dmModulePullback a hX hX').obj M ⟶ N)
    (ψ : (dmModulePullback q hX' hX'').obj N ⟶ P) [IsIso ψ]
    (x₂ : (dmModulePullback p₂ hX hX'').obj M ⟶ P) (y₂ : (dmModulePullback a₂ hX hX'').obj M ⟶ P)
    (hx : x₂ = (etalePullbackTwoIso hX hX'' ηp).hom.app M ≫
      (dmModulePullbackComp q p hX'' hX' hX).inv.app M ≫ (dmModulePullback q hX' hX'').map x ≫ ψ)
    (hy : y₂ = (etalePullbackTwoIso hX hX'' ηa).hom.app M ≫
      (dmModulePullbackComp q a hX'' hX' hX).inv.app M ≫ (dmModulePullback q hX' hX'').map y ≫ ψ)
    (β : (dmModulePullback p' hF hF').obj ((dmModulePullback i hX hF).obj M) ⟶
      (dmModulePullback a' hF hF').obj ((dmModulePullback i hX hF).obj M))
    (hβ : β ≫ squarePullbackMap hF hX hF' hX'' i a₂ a' j after₂ y₂ =
      squarePullbackMap hF hX hF' hX'' i p₂ p' j before₂ x₂) :
    β ≫ squarePullbackMap hF hX hF' hX' i a a' h after y =
      squarePullbackMap hF hX hF' hX' i p p' h before x := by
  rw [hx, hy, squarePullbackMap_whiskerLeft, squarePullbackMap_whiskerLeft, hbefore, hafter,
    ← squarePullbackMap_top hF hX hF' hX' hX'' i a a' h j q after c' y ψ,
    ← squarePullbackMap_top hF hX hF' hX' hX'' i p p' h j q before c' x ψ,
    ← Category.assoc] at hβ
  exact (cancel_mono _).mp hβ

end HodgeAtoms
