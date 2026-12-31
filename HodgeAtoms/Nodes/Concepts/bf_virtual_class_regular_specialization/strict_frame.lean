module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isConormalTransitivityComparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.conormalTruncation.api
import StacksFrontier.AlgebraicGeometry.Duality.KoszulHighDegreeOrthogonality

import StacksFrontier.CategoryTheory.Functor.NatIsoMonoEpi

public section

open CategoryTheory HomologicalComplex
open Stacks.CochainComplex

namespace HodgeAtoms.Stack

universe u v
local notation "hrel" => Stacks.ComplexShape.upIntRelNegOneZero

/-- On a chart the prescribed conormal representative extends to a map
of two-term complexes satisfying the obstruction-theory cohomology conditions. -/
theorem regularSpecialization_strictFrame
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{v} C]
    {A B M N : C} (δ : A ⟶ B) (d : M ⟶ N)
    {L P U I : DerivedCategory C} {e : L ≅ U} {a : P ⟶ U} {i : U ⟶ I}
    {s : P ≅ (DerivedCategory.singleFunctor C 0).obj N}
    {t : (DerivedCategory.TStructure.t.truncGE (-1)).obj I ≅
      ((DerivedCategory.singleFunctor C 0).obj M)⟦(1 : ℤ)⟧}
    {μ : L ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor C (-1)).obj (Arrow.mk d))}
    (h : isConormalTransitivityComparison d e a i s t μ)
    (φ : DerivedCategory.Q.obj (double δ hrel) ⟶ L)
    (h₀ : IsIso ((DerivedCategory.homologyFunctor C 0).map φ))
    (h₁ : Epi ((DerivedCategory.homologyFunctor C (-1)).map φ))
    (u : A ⟶ M)
    (hu : φ ≫ e.hom ≫ i ≫ conormalTruncationMap t =
      DerivedCategory.Q.map (doubleToSingleNegOne δ u) ≫
        (DerivedCategory.singleFunctorIsoCompQ C (-1)).inv.app M) :
    ∃ (v : B ⟶ N) (w : u ≫ d = δ ≫ v),
      let F := doubleMap hrel (by decide) u v w
      DerivedCategory.Q.map F = φ ≫ μ ∧ IsIso (homologyMap F 0) ∧ Epi (homologyMap F (-1)) := by
  obtain ⟨π, hπ, hp⟩ := h.comp_projection
  have he : π = doubleToSingleNegOne d (𝟙 M) := by
    apply to_single_hom_ext
    rw [hπ]
    simp [doubleToSingleNegOne]
    rfl
  subst π
  have hp' := congrArg (fun k => φ ≫ k ≫
    ((DerivedCategory.singleFunctors C).shiftIso 1 (-1) 0 (by simp)).hom.app M) hp
  rw [conormalTruncationMap_def] at hu
  simp only [Iso.app_hom, Category.assoc, Iso.inv_hom_id_app, Category.comp_id] at hp' hu
  have hproj : (φ ≫ μ) ≫ DerivedCategory.Q.map (doubleToSingleNegOne d (𝟙 M)) =
      DerivedCategory.Q.map (doubleToSingleNegOne δ u) := by
    apply (cancel_mono ((DerivedCategory.singleFunctorIsoCompQ C (-1)).inv.app M)).mp
    simpa only [Category.assoc] using hp'.trans hu
  obtain ⟨v, w, hw⟩ := regularSpecialization_strictComparison δ d _ u hproj
  refine ⟨v, w, hw, ?_, ?_⟩
  · apply (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors C 0)
      (doubleMap hrel (by decide) u v w)).mp
    obtain ⟨b, hb⟩ := h.exists_truncation_iso
    have := Stacks.DerivedTruncation.isIso_homologyMap_truncGEπ L (-1) 0 (by decide)
    rw [Functor.comp_map, hw, hb]
    erw [Functor.map_comp, Functor.map_comp]
    exact IsIso.comp_isIso' h₀ (IsIso.comp_isIso' this
      ((DerivedCategory.homologyFunctor C 0).map_isIso b.hom))
  · apply (Stacks.CategoryTheory.NatIso.epi_map_iff (DerivedCategory.homologyFunctorFactors C (-1))
      (doubleMap hrel (by decide) u v w)).mp
    obtain ⟨b, hb⟩ := h.exists_truncation_iso
    have := Stacks.DerivedTruncation.isIso_homologyMap_truncGEπ L (-1) (-1) le_rfl
    rw [Functor.comp_map, hw, hb]
    erw [Functor.map_comp, Functor.map_comp]
    exact epi_comp' h₁ (@IsIso.epi_of_iso _ _ _ _ _
      (IsIso.comp_isIso' this ((DerivedCategory.homologyFunctor C (-1)).map_isIso b.hom)))

end HodgeAtoms.Stack
