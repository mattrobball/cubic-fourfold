module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.affine_etale_thickening
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- Let a map `e` into the total space of a bundle be given over a chart by an isomorphism `φ` to the total
space of the restricted bundle. A point of the total space over the chart is the image of a point under `e`. -/
theorem exists_arrow_of_iso_bundle_chart {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {r : ℕ}
    {E : StackFiniteLocallyFreeModule X} (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E)
    {D₀ : StackInGroupoids.{u}} (e : StackInGroupoids.Hom D₀ V.total)
    {y : D₀.toSchPseudofunctor.CoGrothendieck} {u : X.toSchPseudofunctor.CoGrothendieck}
    (m : (map V.proj).obj ((map e).obj y) ⟶ u)
    (φ : Over.mk m.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
      ((totalSpaceScheme u.base).obj (E.pullback u))) [IsIso φ.left]
    (hφ : V.universal.1 (op ((map e).obj y)) = bundleChartSection E m φ)
    {τ : V.total.toSchPseudofunctor.CoGrothendieck} (k : (map V.proj).obj τ ⟶ u) :
    ∃ (x : D₀.toSchPseudofunctor.obj ⟨op τ.base⟩)
      (c : (map e).obj ⟨τ.base, x⟩ ⟶ τ), c.base = 𝟙 τ.base := by
  have hsec : ∀ {x : X.toSchPseudofunctor.CoGrothendieck} (a a' : x ⟶ u), a = a' →
      ∀ (ψ : Over.mk a.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
          ((totalSpaceScheme u.base).obj (E.pullback u)))
        (ψ' : Over.mk a'.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
          ((totalSpaceScheme u.base).obj (E.pullback u))),
        ψ.left = ψ'.left → bundleChartSection E a ψ = bundleChartSection E a' ψ' := by
    rintro x a _ rfl ψ ψ' H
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
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = bundleChartMorphism V k := ⟨_, rfl⟩
  have hχu : V.universal.1 (op τ) = bundleChartSection E k χ :=
    (bundleChartMorphism_eq_iff V k χ).1 hχ.symm
  let g : τ.base ⟶ y.base := χ.left ≫ inv φ.left
  have hg : g ≫ φ.left = χ.left := by simp [g]
  have hbase : g ≫ m.base = 𝟙 τ.base ≫ k.base := by
    have h1 : φ.left ≫ _ = m.base := Over.w φ
    have h2 : χ.left ≫ _ = k.base := Over.w χ
    exact (congrArg (g ≫ ·) h1.symm).trans <| (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) hg).trans <| h2.trans (Category.id_comp _).symm
  let d : D₀.toSchPseudofunctor.CoGrothendieck :=
    ⟨τ.base, (D₀.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y.fiber⟩
  let κ : d ⟶ y := ⟨g, 𝟙 _⟩
  obtain ⟨δ, hδb, hδ⟩ := StackBigFlatSite.factor_over X.toSchPseudofunctor X.isGroupoid
    (W := (map V.proj).obj ((map e).obj d)) (Y := (map V.proj).obj τ)
    ((map V.proj).map ((map e).map κ) ≫ m) k (𝟙 τ.base) hbase.symm
  have hy : V.universal.1 (op ((map e).obj d)) =
        bundleChartSection E ((map V.proj).map ((map e).map κ) ≫ m)
          ((Over.homMk ((map V.proj).map ((map e).map κ)).base rfl :
            Over.mk ((map V.proj).map ((map e).map κ) ≫ m).base ⟶ Over.mk m.base) ≫ φ) := by
    refine (V.universal.2 ((map e).map κ).op).symm.trans ?_
    exact (congrArg ((E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
      ((map V.proj).map ((map e).map κ)).op) hφ).trans (map_bundleChartSection E _ m φ)
  have hres : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map δ.op
      (V.universal.1 (op τ)) = V.universal.1 (op ((map e).obj d)) := by
    refine ((congrArg ((E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map δ.op)
      hχu).trans (map_bundleChartSection E δ k χ)).trans (Eq.trans ?_ hy.symm)
    refine hsec _ _ hδ _ _ ?_
    exact (congrArg (· ≫ χ.left) hδb).trans ((Category.id_comp _).trans hg.symm)
  obtain ⟨c, hc⟩ := hlift ((map e).obj d) τ δ hres
  exact ⟨_, c, (congrArg (fun f => f.base) hc).trans hδb⟩

/-- **A closed immersion into the total space of a bundle that is an isomorphism on charts.** If a closed
immersion into the total space of a bundle over `X` is given, over charts covering `X`, by isomorphisms to
the total spaces of the restricted bundle, it is an equivalence. -/
theorem isEquivalence_of_closed_of_bundle_charts {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X} (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E)
    {D₀ : StackInGroupoids.{u}} (e : StackInGroupoids.Hom D₀ V.total) (he_cl : Stack.IsClosedImmersion e)
    (hcov : ∀ x : X.toSchPseudofunctor.CoGrothendieck,
      ∃ (x' : X.toSchPseudofunctor.CoGrothendieck) (p : x' ⟶ x), Etale p.base ∧ Surjective p.base ∧
        ∃ (u : X.toSchPseudofunctor.CoGrothendieck) (_ : x' ⟶ u)
          (y : D₀.toSchPseudofunctor.CoGrothendieck) (m : (map V.proj).obj ((map e).obj y) ⟶ u)
          (φ : Over.mk m.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
            ((totalSpaceScheme u.base).obj (E.pullback u))),
            IsIso φ.left ∧ V.universal.1 (op ((map e).obj y)) = bundleChartSection E m φ) :
    ∀ U : Scheme.{u}, (e.app ⟨op U⟩).toFunctor.IsEquivalence := by
  have hff : ∀ U : Scheme.{u}, (e.app ⟨op U⟩).toFunctor.FullyFaithful := fun U =>
    have := (isClosedImmersion_fibrewise_fullyFaithful e he_cl U).1
    have := (isClosedImmersion_fibrewise_fullyFaithful e he_cl U).2
    Functor.FullyFaithful.ofFullyFaithful _
  have : D₀.toSchPseudofunctor.IsStack Scheme.fppfTopology := D₀.isStack
  have : V.total.toSchPseudofunctor.IsStack Scheme.fppfTopology := V.total.isStack
  have : V.total.toSchPseudofunctor.IsPrestack Scheme.fppfTopology :=
    Pseudofunctor.IsStack.toIsPrestack
  have hloc : e.IsLocallyEssSurj Scheme.fppfTopology := ⟨fun {U} y => by
    let τ : V.total.toSchPseudofunctor.CoGrothendieck := ⟨U, y⟩
    obtain ⟨x', p, hp, hs, u, a, y₀, m, φ, hφ, hU⟩ := hcov ((map V.proj).obj τ)
    let pBase : x'.base ⟶ U := p.base
    refine ⟨Sieve.ofArrows (fun _ : PUnit.{u + 1} => x'.base) (fun _ => pBase),
      HodgeAtoms.ofArrows_mem_fppfTopology_of_etale (I := PUnit.{u + 1})
        (U := fun _ => x'.base) (fun _ => pBase)
        (fun _ => hp) (fun z => ⟨PUnit.unit, hs.surj z⟩), ?_⟩
    intro W f hf
    obtain ⟨_, g, _, ⟨⟨⟩⟩, hgf⟩ := hf
    let τ' : V.total.toSchPseudofunctor.CoGrothendieck :=
      Pseudofunctor.CoGrothendieck.domainCartesianLift y f
    let π : τ' ⟶ τ := Pseudofunctor.CoGrothendieck.cartesianLift y f
    obtain ⟨b, -, -⟩ := StackBigFlatSite.factor_over X.toSchPseudofunctor X.isGroupoid
      (W := (map V.proj).obj τ') (Y := x') ((map V.proj).map π) p g hgf
    obtain ⟨x, c, hc⟩ := exists_arrow_of_iso_bundle_chart V e m φ hU (τ := τ') (b ≫ a)
    have := V.total.isGroupoid W
    rcases c with ⟨cb, cf⟩
    obtain rfl : cb = 𝟙 W := hc
    exact ⟨x, ⟨@asIso _ _ _ _ cf ((V.total.isGroupoid W).all_isIso cf) ≪≫
      (Cat.Hom.toNatIso (V.total.toSchPseudofunctor.mapId ⟨op W⟩)).app τ'.fiber⟩⟩⟩
  have := hloc
  intro U
  exact Pseudofunctor.StrongTrans.isEquivalence_of_isLocallyEssSurj (J := Scheme.fppfTopology)
    e hff U

end HodgeAtoms.Stack
