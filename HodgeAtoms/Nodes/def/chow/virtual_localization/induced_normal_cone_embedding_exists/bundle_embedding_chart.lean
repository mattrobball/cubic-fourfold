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

/-- If a morphism `e` into the total space of a bundle is given over a chart by a map `φ` to the
total space of the restricted bundle, then the pullback of `e` to any test point of the total space
is the pullback of `φ` along the chart map of that point. -/
@[blueprint "bundle_embedding_chart"]
theorem exists_terminal_arrow_of_bundle_chart {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E)
    {D₀ : StackInGroupoids.{u}} (e : StackInGroupoids.Hom D₀ V.total)
    {y : D₀.toSchPseudofunctor.CoGrothendieck} {u : X.toSchPseudofunctor.CoGrothendieck}
    (m : (map (e.vcomp V.proj)).obj y ⟶ u)
    (hm : Nonempty (IsTerminal (CostructuredArrow.mk m)))
    (φ : Over.mk m.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
      ((totalSpaceScheme u.base).obj (E.pullback u)))
    (hφ : V.universal.1 (op ((map e).obj y)) = bundleChartSection E m φ)
    {τ : V.total.toSchPseudofunctor.CoGrothendieck} (k : (map V.proj).obj τ ⟶ u) :
    ∃ (d : D₀.toSchPseudofunctor.CoGrothendieck) (g : d.base ⟶ y.base) (h : d.base ⟶ τ.base),
      IsPullback g h φ.left (bundleChartMorphism V k).left ∧
      ∃ c : (map e).obj d ⟶ τ, c.base = h ∧ Nonempty (IsTerminal (CostructuredArrow.mk c)) := by
  have hm' : ∀ (d : D₀.toSchPseudofunctor.CoGrothendieck)
      (γ : (map V.proj).obj ((map e).obj d) ⟶ u),
      ∃! δ : d ⟶ y, (map V.proj).map ((map e).map δ) ≫ m = γ := by
    intro d γ
    have H := (terminal_arrow_iff (ν := e.vcomp V.proj) m).1 hm d γ
    simp only [map_vcomp_map] at H
    exact H
  set χ := bundleChartMorphism V k with hχ
  have hχu : V.universal.1 (op τ) = bundleChartSection E k χ :=
    (bundleChartMorphism_eq_iff V k χ).1 hχ.symm
  have hsec : ∀ {x : X.toSchPseudofunctor.CoGrothendieck} (a a' : x ⟶ u), a = a' →
      ∀ (ψ : Over.mk a.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
          ((totalSpaceScheme u.base).obj (E.pullback u)))
        (ψ' : Over.mk a'.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
          ((totalSpaceScheme u.base).obj (E.pullback u))),
        bundleChartSection E a ψ = bundleChartSection E a' ψ' ↔ ψ.left = ψ'.left := by
    rintro x a _ rfl ψ ψ'
    constructor
    · intro H
      have H₁ := (bundleChartSection_eq_iff E a ψ _).1 H
      have H₂ := (bundleChartSection_eq_iff E a ψ' _).1 rfl
      exact congrArg (fun f => f.left) (H₁.symm.trans H₂)
    · intro H
      rw [Over.OverMorphism.ext H]
  have hrep := Eq.mp (congrArg CategoryTheory.Functor.IsEquivalence
    (sectionElementsPrecomp_def _ _ V.universal)) V.represents
  have hlift : ∀ (x z : V.total.toSchPseudofunctor.CoGrothendieck)
      (δ : (map V.proj).obj x ⟶ (map V.proj).obj z),
      (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map δ.op
        (V.universal.1 (op z)) = V.universal.1 (op x) →
      ∃ c : x ⟶ z, (map V.proj).map c = δ := by
    intro x z δ hδ
    obtain ⟨c, hc⟩ := hrep.full.map_surjective (X := op z) (Y := op x)
      (Functor.Elements.homMk δ.op hδ)
    exact ⟨c.unop, congrArg (fun f => f.hom.unop) hc⟩
  have hfaith : ∀ (x z : V.total.toSchPseudofunctor.CoGrothendieck) (c c' : x ⟶ z),
      (map V.proj).map c = (map V.proj).map c' → c = c' := by
    intro x z c c' H
    exact Quiver.Hom.op_inj (hrep.faithful.map_injective (a₁ := c.op) (a₂ := c'.op)
      (Functor.Elements.hom_ext (congrArg Quiver.Hom.op H)))
  set g : pullback φ.left χ.left ⟶ y.base := pullback.fst φ.left χ.left with hg
  set h : pullback φ.left χ.left ⟶ τ.base := pullback.snd φ.left χ.left with hh
  have hpb : IsPullback g h φ.left χ.left := IsPullback.of_hasPullback _ _
  have hbase : g ≫ m.base = h ≫ k.base := by
    have h1 : φ.left ≫ _ = m.base := Over.w φ
    have h2 : χ.left ≫ _ = k.base := Over.w χ
    exact (congrArg (g ≫ ·) h1.symm).trans <| (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) hpb.w).trans <| (Category.assoc _ _ _).trans (congrArg (h ≫ ·) h2)
  let d : D₀.toSchPseudofunctor.CoGrothendieck :=
    ⟨pullback φ.left χ.left, (D₀.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y.fiber⟩
  let κ : d ⟶ y := ⟨g, 𝟙 _⟩
  let a : (map V.proj).obj ((map e).obj d) ⟶ u := (map V.proj).map ((map e).map κ) ≫ m
  obtain ⟨δ, hδb, hδ⟩ := StackBigFlatSite.factor_over X.toSchPseudofunctor X.isGroupoid
    (W := (map V.proj).obj ((map e).obj d)) (Y := (map V.proj).obj τ) a k h hbase.symm
  -- the universal section at the image of an arrow into `y`
  have hy : ∀ (d' : D₀.toSchPseudofunctor.CoGrothendieck) (ε : d' ⟶ y),
      V.universal.1 (op ((map e).obj d')) =
        bundleChartSection E ((map V.proj).map ((map e).map ε) ≫ m)
          ((Over.homMk ((map V.proj).map ((map e).map ε)).base rfl :
            Over.mk ((map V.proj).map ((map e).map ε) ≫ m).base ⟶ Over.mk m.base) ≫ φ) := by
    intro d' ε
    refine (V.universal.2 ((map e).map ε).op).symm.trans ?_
    exact (congrArg ((E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
      ((map V.proj).map ((map e).map ε)).op) hφ).trans (map_bundleChartSection E _ m φ)
  -- the same section, restricted from `τ`
  have hτ : ∀ {x : X.toSchPseudofunctor.CoGrothendieck} (β : x ⟶ (map V.proj).obj τ),
      (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map β.op
          (V.universal.1 (op τ)) =
        bundleChartSection E (β ≫ k)
          ((Over.homMk β.base rfl : Over.mk (β ≫ k).base ⟶ Over.mk k.base) ≫ χ) := by
    intro x β
    exact (congrArg ((E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map β.op)
      hχu).trans (map_bundleChartSection E β k χ)
  have hres : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map δ.op
      (V.universal.1 (op τ)) = V.universal.1 (op ((map e).obj d)) := by
    refine (hτ δ).trans (Eq.trans ?_ (hy d κ).symm)
    refine (hsec _ _ hδ _ _).2 ?_
    exact (congrArg (· ≫ χ.left) hδb).trans hpb.w.symm
  obtain ⟨c, hc⟩ := hlift ((map e).obj d) τ δ hres
  have hcb : c.base = h := (congrArg (fun f => f.base) hc).trans hδb
  have hck : (map V.proj).map c ≫ k = a := (congrArg (· ≫ k) hc).trans hδ
  refine ⟨d, g, h, hpb, c, hcb, ?_⟩
  refine (terminal_arrow_iff (ν := e) c).2 fun d' γ => ?_
  obtain ⟨ε, hε, hεu⟩ := hm' d' ((map V.proj).map γ ≫ k)
  have hsq : ε.base ≫ φ.left = γ.base ≫ χ.left :=
    (hsec _ _ hε _ _).1 ((hy d' ε).symm.trans
      ((V.universal.2 γ.op).symm.trans (hτ ((map V.proj).map γ))))
  obtain ⟨δ', hδ'b, hδ'⟩ := StackBigFlatSite.factor_over D₀.toSchPseudofunctor D₀.isGroupoid
    (W := d') (Y := d) ε κ (hpb.lift ε.base γ.base hsq) (hpb.lift_fst _ _ _)
  -- composites with `k`
  have hcomp : ∀ δ'' : d' ⟶ d, (map V.proj).map ((map e).map δ'' ≫ c) ≫ k =
      (map V.proj).map ((map e).map (δ'' ≫ κ)) ≫ m := by
    intro δ''
    have h₁ : (map V.proj).map ((map e).map δ'' ≫ c) ≫ k =
        (map V.proj).map ((map e).map δ'') ≫ a :=
      (congrArg (· ≫ k) ((map V.proj).map_comp _ _)).trans <|
        (Category.assoc _ _ _).trans (congrArg ((map V.proj).map ((map e).map δ'') ≫ ·) hck)
    have h₂ : (map V.proj).map ((map e).map (δ'' ≫ κ)) =
        (map V.proj).map ((map e).map δ'') ≫ (map V.proj).map ((map e).map κ) :=
      (congrArg (map V.proj).map ((map e).map_comp _ _)).trans ((map V.proj).map_comp _ _)
    exact h₁.trans <| (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m) h₂.symm)
  refine ⟨δ', ?_, fun δ'' H => ?_⟩
  · refine hfaith _ _ _ _ (eq_of_comp_eq_of_base_eq X.toSchPseudofunctor X.isGroupoid _ _ k ?_ ?_)
    · change δ'.base ≫ c.base = γ.base
      rw [hδ'b, hcb]
      exact hpb.lift_snd _ _ _
    · exact (hcomp δ').trans ((congrArg (fun f => (map V.proj).map ((map e).map f) ≫ m) hδ').trans hε)
  · have h1 : δ'' ≫ κ = ε :=
      hεu _ ((hcomp δ'').symm.trans (congrArg (fun f => (map V.proj).map f ≫ k) H))
    refine eq_of_comp_eq_of_base_eq D₀.toSchPseudofunctor D₀.isGroupoid _ _ κ ?_
      (h1.trans hδ'.symm)
    refine hδ'b ▸ hpb.hom_ext ?_ ?_
    · exact (congrArg (fun f => f.base) h1).trans (hpb.lift_fst _ _ _).symm
    · refine Eq.trans ?_ (hpb.lift_snd _ _ hsq).symm
      exact (congrArg (δ''.base ≫ ·) hcb).symm.trans (congrArg (fun f => f.base) H)

end HodgeAtoms.Stack
