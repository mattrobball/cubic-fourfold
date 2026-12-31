module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.bundle_embedding_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.space_rep_of_terminal_arrow
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.closed_immersion_etale_local
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- A morphism into the total space of a bundle which is given by closed immersions on charts
covering the base stack is a closed immersion. -/
@[blueprint "bundle_charts_closed_immersion"]
theorem isClosedImmersion_of_bundle_charts {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E)
    {D₀ : StackInGroupoids.{u}} (e : StackInGroupoids.Hom D₀ V.total)
    (hcov : ∀ x : X.toSchPseudofunctor.CoGrothendieck,
      ∃ (x' : X.toSchPseudofunctor.CoGrothendieck) (p : x' ⟶ x), Etale p.base ∧
        Surjective p.base ∧ ∃ (u : X.toSchPseudofunctor.CoGrothendieck) (_ : x' ⟶ u)
          (y : D₀.toSchPseudofunctor.CoGrothendieck)
          (m : (map (e.vcomp V.proj)).obj y ⟶ u), Nonempty (IsTerminal (CostructuredArrow.mk m)) ∧
          ∃ φ : Over.mk m.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
              ((totalSpaceScheme u.base).obj (E.pullback u)),
            AlgebraicGeometry.IsClosedImmersion φ.left ∧
              V.universal.1 (op ((map e).obj y)) = bundleChartSection E m φ) :
    Stack.IsClosedImmersion e := by
  refine isClosedImmersion_of_etaleLocal e fun T t => ?_
  obtain ⟨x', p, hp, hs, u, a, y, m, hm, φ, hφ, hU⟩ := hcov ((map V.proj).obj (schemePointObject t))
  let h : x'.base ⟶ T := p.base
  refine ⟨fun _ => x'.base, fun _ => h, fun _ => hp, fun z => hs.surj z, fun _ => ?_⟩
  let t' : StackInGroupoids.Hom (schemeStack x'.base) V.total := (schemeStackMap h).vcomp t
  obtain ⟨κ, hκ⟩ : ∃ κ : schemePointObject t' ⟶ schemePointObject t, κ.base = h := by
    let pt : (schemeStack x'.base).toSchPseudofunctor.CoGrothendieck :=
      ⟨x'.base, show ULift.{u + 1} (Discrete (x'.base ⟶ x'.base)) from ⟨⟨𝟙 _⟩⟩⟩
    let z := (map (schemeStackMap h)).obj pt
    let w : x'.base ⟶ T := (show ULift.{u + 1} (Discrete (x'.base ⟶ T)) from z.fiber).down.as
    have hw : w = h := by
      dsimp only [w, z, pt]
      rw [schemeStackMap_def]
      exact Category.id_comp h
    obtain ⟨k, hk⟩ := exists_schemeStack_arrow w (𝟙 T) h
      ((Category.comp_id _).trans hw.symm)
    exact ⟨(map t).map k, hk⟩
  obtain ⟨b, -, -⟩ := StackBigFlatSite.factor_over X.toSchPseudofunctor X.isGroupoid
    (W := (map V.proj).obj (schemePointObject t')) (Y := x') ((map V.proj).map κ) p (𝟙 x'.base)
    ((Category.id_comp _).trans hκ.symm)
  obtain ⟨d, g, h', hpb, c, hc, hterm⟩ :=
    exists_terminal_arrow_of_bundle_chart V e m hm φ hU (τ := schemePointObject t') (b ≫ a)
  obtain ⟨R, e', hR⟩ := exists_spaceRep_of_isTerminal_arrow e t' c hterm
  refine ⟨R, ?_⟩
  have hci : AlgebraicGeometry.IsClosedImmersion h' := MorphismProperty.of_isPullback hpb hφ
  have : MorphismProperty.RespectsIso
      (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{u}) :=
    MorphismProperty.relative_respectsIso _
  rw [hR, hc]
  exact MorphismProperty.RespectsIso.precomp _ e'.hom _ (MorphismProperty.relative_map hci)

end HodgeAtoms.Stack
