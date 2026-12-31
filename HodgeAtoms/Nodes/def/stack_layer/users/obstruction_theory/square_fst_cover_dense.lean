module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.square_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.square_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.small_chart_family
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford

/-!
# The first projection of the square category is cover-dense

For a morphism `c : X₁ ⟶ X₂` of algebraic spaces, every scheme object `B` of the étale site of
`X₁` is covered by a single arrow from the source of a square of `Sq(c)`: pull an étale atlas of
`X₂` back along `B → X₁ → X₂`.
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For a morphism `c : X₁ ⟶ X₂` of algebraic spaces, the first projection `p₁` of the square
category `Sq(c)` to the étale site of scheme objects of `X₁` is cover-dense. -/
@[blueprint "def.stack_layer.users.obstruction_theory.square_fst_cover_dense"]
theorem inverseImageSquareFst_isCoverDense (X₁ X₂ : AlgSpace.{u}) (c : X₁ ⟶ X₂) :
    (inverseImageSquareCategory X₁ X₂ c).2.1.IsCoverDense
      (schemeObjectSite (ofAlgSpace X₁).toSchPseudofunctor) := by
  refine ⟨fun B => ?_⟩
  obtain ⟨B', V, f, s, hs, hpts⟩ := exists_schemeChart_cover_over X₁ X₂ c B
  have hQ := inverseImageSquareMk_fst c B' V s hs
  have hDM : IsDeligneMumford (ofAlgSpace X₁) := algebraicSpace_isDeligneMumford X₁
  have hmem : (Sieve.coverByImage (inverseImageSquareCategory X₁ X₂ c).2.1 B).arrows ∈
      Precoverage.comap
        (inducedFunctor (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor =>
          A.object))
        (etalePrecoverage (ofAlgSpace X₁).toSchPseudofunctor) B := by
    rw [Precoverage.mem_comap_iff]
    refine ⟨?_, fun x => ?_⟩
    · rintro W _ ⟨h, -⟩
      exact etaleSiteHom_isEtale (ofAlgSpace X₁) hDM _
    · obtain ⟨y, hy⟩ := hpts x
      have hR : (Sieve.coverByImage (inverseImageSquareCategory X₁ X₂ c).2.1 B).arrows f :=
        ⟨{ obj := inverseImageSquareMk c B' V s hs
           lift := eqToHom hQ.symm
           map := eqToHom hQ ≫ f
           fac := by simp }⟩
      exact ⟨_, (inducedFunctor _).map f, Presieve.map.of hR, y, hy⟩
  have hgen := Precoverage.generate_mem_toGrothendieck hmem
  rw [Sieve.generate_sieve] at hgen
  exact hgen

end HodgeAtoms.Stack
