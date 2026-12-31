module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

/-!
# Base change of terminal arrows of test points

An arrow `c : ν(a) ⟶ t` of test points which is terminal among the arrows from images under `ν` to `t`
presents the scheme of `a` as the base change of `ν` to the scheme of `t`. Such arrows are stable under
base change, and compatible ones have Cartesian squares of schemes.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {D Z : StackInGroupoids.{u}} {ν : StackInGroupoids.Hom D Z}

/-- An arrow is terminal if and only if every arrow from an image factors uniquely through it. -/
theorem terminal_arrow_iff {a : D.toSchPseudofunctor.CoGrothendieck}
    {t : Z.toSchPseudofunctor.CoGrothendieck}
    (c : (Pseudofunctor.CoGrothendieck.map ν).obj a ⟶ t) :
    Nonempty (IsTerminal (CostructuredArrow.mk c)) ↔
      ∀ (d : D.toSchPseudofunctor.CoGrothendieck)
        (γ : (Pseudofunctor.CoGrothendieck.map ν).obj d ⟶ t),
        ∃! δ : d ⟶ a, (Pseudofunctor.CoGrothendieck.map ν).map δ ≫ c = γ := by
  constructor
  · rintro ⟨h⟩ d γ
    refine ⟨(h.from (CostructuredArrow.mk γ)).left, CostructuredArrow.w _, fun δ hδ => ?_⟩
    exact congrArg (fun f => f.left)
      (h.hom_ext (CostructuredArrow.homMk δ hδ : CostructuredArrow.mk γ ⟶ CostructuredArrow.mk c)
        (h.from (CostructuredArrow.mk γ)))
  · intro h
    exact ⟨IsTerminal.ofUniqueHom
      (fun Y => CostructuredArrow.homMk (h Y.left Y.hom).choose (h Y.left Y.hom).choose_spec.1)
      fun Y m => CostructuredArrow.hom_ext _ _
        ((h Y.left Y.hom).choose_spec.2 _ (CostructuredArrow.w m))⟩

/-- **Base change of a terminal arrow.** Let `c : ν(a) ⟶ t` be terminal, let `r : p ⟶ t` be an arrow and
let `P` be the fibre product of the schemes of `a` and `p` over the scheme of `t`. The base change `d` of
`a` to `P` has a terminal arrow to `p`, compatible with `c` and `r`. -/
theorem exists_terminal_arrow_base_change {a : D.toSchPseudofunctor.CoGrothendieck}
    {t p : Z.toSchPseudofunctor.CoGrothendieck}
    (c : (Pseudofunctor.CoGrothendieck.map ν).obj a ⟶ t)
    (hc : Nonempty (IsTerminal (CostructuredArrow.mk c))) (r : p ⟶ t) {P : Scheme.{u}}
    {m : P ⟶ a.base} {q : P ⟶ p.base} (sq : IsPullback m q c.base r.base) :
    ∃ (d : D.toSchPseudofunctor.obj ⟨op P⟩) (μ : (⟨P, d⟩ : D.toSchPseudofunctor.CoGrothendieck) ⟶ a)
      (c' : (Pseudofunctor.CoGrothendieck.map ν).obj ⟨P, d⟩ ⟶ p), μ.base = m ∧ c'.base = q ∧
      c' ≫ r = (Pseudofunctor.CoGrothendieck.map ν).map μ ≫ c ∧
      Nonempty (IsTerminal (CostructuredArrow.mk c')) := by
  let V := Pseudofunctor.CoGrothendieck.map ν
  let d : D.toSchPseudofunctor.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.domainCartesianLift a.fiber m
  let μ : d ⟶ a := Pseudofunctor.CoGrothendieck.cartesianLift a.fiber m
  obtain ⟨c', hc'b, hc'⟩ := StackBigFlatSite.factor_over Z.toSchPseudofunctor Z.isGroupoid
    (V.map μ ≫ c) r q sq.w.symm
  refine ⟨d.fiber, μ, c', rfl, hc'b, hc', (terminal_arrow_iff c').2 fun e γ => ?_⟩
  obtain ⟨δ₀, hδ₀, hu⟩ := (terminal_arrow_iff c).1 hc e (γ ≫ r)
  have hδ₀b : δ₀.base ≫ c.base = γ.base ≫ r.base := congrArg (fun f => f.base) hδ₀
  obtain ⟨δ, hδb, hδ⟩ := StackBigFlatSite.factor_over D.toSchPseudofunctor D.isGroupoid
    δ₀ μ (sq.lift _ _ hδ₀b) (sq.lift_fst _ _ hδ₀b)
  have hcomp : ∀ ε : e ⟶ d, (V.map ε ≫ c') ≫ r = V.map (ε ≫ μ) ≫ c := fun ε =>
    (Category.assoc _ _ _).trans ((congrArg (V.map ε ≫ ·) hc').trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (V.map_comp _ _).symm)))
  refine ⟨δ, ?_, fun ε hε => ?_⟩
  · refine eq_of_comp_eq_of_base_eq Z.toSchPseudofunctor Z.isGroupoid _ _ r ?_
      ((hcomp δ).trans ((congrArg (fun k => V.map k ≫ c) hδ).trans hδ₀))
    change δ.base ≫ c'.base = γ.base
    rw [hδb, hc'b]
    exact sq.lift_snd _ _ hδ₀b
  · have h₁ : ε ≫ μ = δ₀ := hu _ ((hcomp ε).symm.trans (congrArg (· ≫ r) hε))
    refine eq_of_comp_eq_of_base_eq D.toSchPseudofunctor D.isGroupoid _ _ μ ?_ (h₁.trans hδ.symm)
    rw [hδb]
    refine sq.hom_ext ((congrArg (fun f => f.base) h₁).trans (sq.lift_fst _ _ hδ₀b).symm) ?_
    refine Eq.trans ?_ (sq.lift_snd _ _ hδ₀b).symm
    have h₂ : ε.base ≫ c'.base = γ.base := congrArg (fun f => f.base) hε
    rw [hc'b] at h₂
    exact h₂

/-- Compatible terminal arrows have a Cartesian square of schemes. -/
theorem isPullback_of_terminal_arrows {a d : D.toSchPseudofunctor.CoGrothendieck}
    {t p : Z.toSchPseudofunctor.CoGrothendieck}
    (c : (Pseudofunctor.CoGrothendieck.map ν).obj a ⟶ t)
    (hc : Nonempty (IsTerminal (CostructuredArrow.mk c)))
    (c' : (Pseudofunctor.CoGrothendieck.map ν).obj d ⟶ p)
    (hc' : Nonempty (IsTerminal (CostructuredArrow.mk c'))) (r : p ⟶ t) (μ : d ⟶ a)
    (h : c' ≫ r = (Pseudofunctor.CoGrothendieck.map ν).map μ ≫ c) :
    IsPullback μ.base c'.base c.base r.base := by
  let V := Pseudofunctor.CoGrothendieck.map ν
  have hcomp : ∀ {e : D.toSchPseudofunctor.CoGrothendieck} (ε : e ⟶ d),
      (V.map ε ≫ c') ≫ r = V.map (ε ≫ μ) ≫ c := fun ε =>
    (Category.assoc _ _ _).trans ((congrArg (V.map ε ≫ ·) h).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (V.map_comp _ _).symm)))
  have hw : μ.base ≫ c.base = c'.base ≫ r.base := (congrArg (fun f => f.base) h).symm
  have key : ∀ {X : Scheme.{u}} (x₁ : X ⟶ a.base) (x₂ : X ⟶ p.base)
      (_ : x₁ ≫ c.base = x₂ ≫ r.base),
      ∃! w : X ⟶ d.base, w ≫ μ.base = x₁ ∧ w ≫ c'.base = x₂ := by
    intro X x₁ x₂ hx
    let e : D.toSchPseudofunctor.CoGrothendieck :=
      Pseudofunctor.CoGrothendieck.domainCartesianLift a.fiber x₁
    let δ₀ : e ⟶ a := Pseudofunctor.CoGrothendieck.cartesianLift a.fiber x₁
    obtain ⟨γ, hγb, hγ⟩ := StackBigFlatSite.factor_over Z.toSchPseudofunctor Z.isGroupoid
      (V.map δ₀ ≫ c) r x₂ hx.symm
    obtain ⟨δ, hδ, hu⟩ := (terminal_arrow_iff c').1 hc' e γ
    have hδμ : δ ≫ μ = δ₀ := ((terminal_arrow_iff c).1 hc e (V.map δ₀ ≫ c)).unique
      ((hcomp δ).symm.trans ((congrArg (· ≫ r) hδ).trans hγ)) rfl
    refine ⟨δ.base, ⟨congrArg (fun f => f.base) hδμ,
      (congrArg (fun f => f.base) hδ).trans hγb⟩, ?_⟩
    rintro w ⟨hw₁, hw₂⟩
    obtain ⟨ε, hεb, hε⟩ := StackBigFlatSite.factor_over D.toSchPseudofunctor D.isGroupoid
      δ₀ μ w hw₁
    have hεγ : V.map ε ≫ c' = γ := by
      refine eq_of_comp_eq_of_base_eq Z.toSchPseudofunctor Z.isGroupoid _ _ r ?_
        ((hcomp ε).trans ((congrArg (fun k => V.map k ≫ c) hε).trans hγ.symm))
      change ε.base ≫ c'.base = γ.base
      rw [hεb, hγb]
      exact hw₂
    exact hεb.symm.trans (congrArg (fun f => f.base) (hu ε hεγ))
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
    (fun s => (key s.fst s.snd s.condition).choose)
    (fun s => (key s.fst s.snd s.condition).choose_spec.1.1)
    (fun s => (key s.fst s.snd s.condition).choose_spec.1.2)
    fun s m h₁ h₂ => (key s.fst s.snd s.condition).choose_spec.2 m ⟨h₁, h₂⟩⟩⟩

end HodgeAtoms.Stack
