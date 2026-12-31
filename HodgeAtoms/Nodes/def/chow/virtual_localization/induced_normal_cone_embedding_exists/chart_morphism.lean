module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

/-!
# The map of a chart to the total space of a bundle given by a section

If the universal section of the total space of a bundle pulls back to the section given by a map of a
chart to the geometric total space, then the chart map of the total space is that map.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

private theorem eqToHom_base {X : SchPseudofunctor.{u}} {a b : X.CoGrothendieck} (h : a = b) :
    (eqToHom h).base = eqToHom (congrArg (fun k => k.base) h) := by
  subst h
  rfl

private theorem over_comp_eq {S : Scheme.{u}} {P : Scheme.{u}} {π m m' : P ⟶ S} (hm : m' = π)
    (hπ : 𝟙 P ≫ π = m) (k : P ⟶ P) (hk : k ≫ m = m') (hk₁ : k = 𝟙 P) {Q : Over S}
    (φ : Over.mk π ⟶ Q) :
    (Over.isoMk (Iso.refl P) ((Category.id_comp m').trans hm) : Over.mk π ≅ Over.mk m').hom ≫
      (Over.homMk k hk : Over.mk m' ⟶ Over.mk m) ≫
        (Over.homMk (𝟙 P) hπ : Over.mk m ⟶ Over.mk π) ≫ φ = φ := by
  subst hk₁
  rw [← Category.assoc, ← Category.assoc]
  refine (congrArg (· ≫ φ) ?_).trans (Category.id_comp φ)
  refine Over.OverMorphism.ext ?_
  exact (Category.comp_id _).trans (Category.comp_id _)

/-- Let `e` be a map from `Y` to the total space of a bundle `E` on `X`, and `m` an arrow from the image
in `X` of a test point `z` to `u`. If the universal section of `E` at `e(z)` is the section given by `m`
and a map `φ` to the geometric total space of `E` on `u`, then `φ` is the chart map of the total space
at `e(z)`. -/
theorem exists_bundleChartMorphism_eq {X Y : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {r : ℕ}
    {E : StackFiniteLocallyFreeModule X} (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E)
    (e : StackInGroupoids.Hom Y V.total) (ζ : StackInGroupoids.Hom Y X)
    (z : Y.toSchPseudofunctor.CoGrothendieck) {u : X.toSchPseudofunctor.CoGrothendieck}
    (m : (Pseudofunctor.CoGrothendieck.map ζ).obj z ⟶ u)
    (h : (Pseudofunctor.CoGrothendieck.map V.proj).obj ((Pseudofunctor.CoGrothendieck.map e).obj z) =
      (Pseudofunctor.CoGrothendieck.map ζ).obj z)
    (π : z.base ⟶ u.base) (hπ : 𝟙 z.base ≫ π = m.base)
    (φ : Over.mk π ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
      ((totalSpaceScheme u.base).obj (E.pullback u)))
    (huniv : V.universal.1 (op ((Pseudofunctor.CoGrothendieck.map e).obj z)) =
      (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h).op
        (bundleChartSection E m ((Over.homMk (𝟙 _) hπ : Over.mk m.base ⟶ Over.mk π) ≫ φ))) :
    ∃ (m' : (Pseudofunctor.CoGrothendieck.map V.proj).obj
        ((Pseudofunctor.CoGrothendieck.map e).obj z) ⟶ u) (hm : m'.base = π),
      (Over.isoMk (Iso.refl z.base) ((Category.id_comp m'.base).trans hm) :
        Over.mk π ≅ Over.mk m'.base).hom ≫ bundleChartMorphism V m' = φ ∧ m' = eqToHom h ≫ m := by
  have hk : (eqToHom h).base = 𝟙 z.base := (eqToHom_base h).trans (eqToHom_refl _ _)
  have hm : (eqToHom h ≫ m).base = π :=
    (congrArg (· ≫ m.base) hk).trans ((Category.id_comp _).trans (hπ.symm.trans (Category.id_comp _)))
  refine ⟨eqToHom h ≫ m, hm, ?_, rfl⟩
  rw [(bundleChartMorphism_eq_iff V (eqToHom h ≫ m) _).2
    (huniv.trans (map_bundleChartSection E (eqToHom h) m _))]
  exact over_comp_eq hm hπ (eqToHom h).base rfl hk φ

/-- A closed immersion of stacks is full on test points. -/
theorem IsClosedImmersion.exists_map_eq {D₀ D : StackInGroupoids.{u}} {ι : StackInGroupoids.Hom D₀ D}
    (hι : IsClosedImmersion ι) {z z' : D₀.toSchPseudofunctor.CoGrothendieck}
    (k : (Pseudofunctor.CoGrothendieck.map ι).obj z ⟶ (Pseudofunctor.CoGrothendieck.map ι).obj z') :
    ∃ f : z ⟶ z', (Pseudofunctor.CoGrothendieck.map ι).map f = k := by
  let J := Pseudofunctor.CoGrothendieck.map ι
  let y : D₀.toSchPseudofunctor.CoGrothendieck :=
    ⟨z.base, (D₀.toSchPseudofunctor.map (show z.base ⟶ z'.base from k.base).op.toLoc).toFunctor.obj
      z'.fiber⟩
  let g : y ⟶ z' := ⟨(show z.base ⟶ z'.base from k.base), 𝟙 _⟩
  obtain ⟨b, hb, hbg⟩ := StackBigFlatSite.factor_over D.toSchPseudofunctor D.isGroupoid
    (W := J.obj z) (Y := J.obj y) k (J.map g) (𝟙 _) (Category.id_comp _)
  obtain ⟨φ, rfl⟩ := exists_ι_map_of_base_eq_id b hb
  have := (isClosedImmersion_fibrewise_fullyFaithful ι hι z.base).2
  obtain ⟨φ', hφ'⟩ := (ι.app ⟨op z.base⟩).toFunctor.map_surjective φ
  refine ⟨(Pseudofunctor.CoGrothendieck.ι D₀.toSchPseudofunctor z.base).map φ' ≫ g, ?_⟩
  refine (J.map_comp _ _).trans (Eq.trans (congrArg (· ≫ J.map g) ?_) hbg)
  exact (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι ι z.base φ').trans
    (congrArg (Pseudofunctor.CoGrothendieck.ι D.toSchPseudofunctor z.base).map hφ')

end HodgeAtoms.Stack
