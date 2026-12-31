module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».section_elements_precomp.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A bundle chart whose map to the geometric total space is an isomorphism
represents the pullback of the projection, with the given arrow to the base. -/
theorem coneSpecialization_bundleTerminal {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E)
    {τ : V.total.toSchPseudofunctor.CoGrothendieck} {u : X.toSchPseudofunctor.CoGrothendieck}
    (k : (map V.proj).obj τ ⟶ u) (hi : IsIso (bundleChartMorphism V k).left) :
    Nonempty (IsTerminal (CostructuredArrow.mk k)) := by
  let χ := bundleChartMorphism V k
  have hχ : V.universal.1 (op τ) = bundleChartSection E k χ :=
    (bundleChartMorphism_eq_iff V k χ).mp rfl
  have hrep := Eq.mp (congrArg CategoryTheory.Functor.IsEquivalence
    (sectionElementsPrecomp_def _ _ V.universal)) V.represents
  apply (terminal_arrow_iff k).mpr
  intro x a
  let φ := bundleChartMorphism V a
  have test (δ : (map V.proj).obj x ⟶ (map V.proj).obj τ) (eq : δ ≫ k = a) :
      (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map δ.op
        (V.universal.1 (op τ)) = V.universal.1 (op x) ↔ δ.base ≫ χ.left = φ.left := by
    subst a
    rw [hχ, map_bundleChartSection, eq_comm, ← bundleChartMorphism_eq_iff V (δ ≫ k)]
    exact ⟨fun e => congrArg (fun f => f.left) e.symm, fun e => Over.OverMorphism.ext e.symm⟩
  have : IsIso χ.left := hi
  let l := φ.left ≫ inv χ.left
  have hl : l ≫ χ.left = φ.left := by simp [l]
  have hb : l ≫ k.base = a.base := by
    have hk : χ.left ≫ _ = k.base := Over.w χ
    rw [← hk, ← Category.assoc, hl]
    exact Over.w φ
  obtain ⟨δ, hd, he⟩ := StackBigFlatSite.factor_over X.toSchPseudofunctor X.isGroupoid
    (W := (map V.proj).obj x) (Y := (map V.proj).obj τ) a k l hb
  have hs := (test δ he).mpr ((congrArg (· ≫ χ.left) hd).trans hl)
  obtain ⟨c, hc⟩ := hrep.full.map_surjective (X := op τ) (Y := op x)
    (Functor.Elements.homMk δ.op hs)
  have eq : (map V.proj).map c.unop = δ := congrArg (fun f => f.hom.unop) hc
  refine ⟨c.unop, (congrArg (· ≫ k) eq).trans he, ?_⟩
  intro b h
  have be : (map V.proj).map b = δ := by
    apply eq_of_comp_eq_of_base_eq X.toSchPseudofunctor X.isGroupoid _ _ k _ (h.trans he.symm)
    apply (cancel_mono χ.left).mp
    exact ((test _ h).mp (V.universal.2 b.op)).trans ((test δ he).mp hs).symm
  exact Quiver.Hom.op_inj (hrep.faithful.map_injective (a₁ := b.op) (a₂ := c)
    (Functor.Elements.hom_ext (congrArg Quiver.Hom.op (be.trans eq.symm))))

end HodgeAtoms.Stack
