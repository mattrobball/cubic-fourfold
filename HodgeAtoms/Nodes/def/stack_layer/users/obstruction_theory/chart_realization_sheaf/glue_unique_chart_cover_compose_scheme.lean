module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.LocallySurjective

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Composition of fppf covering families of schemes, in image-sieve form: if the maps
`g i : T i ⟶ U` cover `U` after every base change and, for each `i`, the maps
`h i j : S i j ⟶ T i` cover `T i` after every base change, then the composite maps
`h i j ≫ g i` cover `U` after every base change. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_unique_chart_cover_compose_scheme"]
theorem chartRealization_glueUnique_chartCover_composeScheme
    {U : Scheme.{u}} {ι : Type u} {T : ι → Scheme.{u}} {g : ∀ i, T i ⟶ U}
    {κ : ι → Type u} {Smap : ∀ i, κ i → Scheme.{u}} {h : ∀ i (j : κ i), Smap i j ⟶ T i}
    (hcov₁ : ∀ (T₀ : Scheme.{u}) (b : (T₀ ⟶ U)),
      (⨆ i, Presheaf.imageSieve (yoneda.map (g i)) b) ∈ Scheme.fppfTopology T₀)
    (hcov₂ : ∀ i (T₀ : Scheme.{u}) (b : (T₀ ⟶ T i)),
      (⨆ j, Presheaf.imageSieve (yoneda.map (h i j)) b) ∈ Scheme.fppfTopology T₀) :
    ∀ (T₀ : Scheme.{u}) (b : (T₀ ⟶ U)),
      (⨆ p : Σ i, κ i, Presheaf.imageSieve (yoneda.map (h p.1 p.2 ≫ g p.1)) b) ∈
        Scheme.fppfTopology T₀ := by
  intro T₀ b
  refine Scheme.fppfTopology.transitive (hcov₁ T₀ b)
    (⨆ p : Σ i, κ i, Presheaf.imageSieve (yoneda.map (h p.1 p.2 ≫ g p.1)) b) ?_
  intro Y a ha
  obtain ⟨S, ⟨i, rfl⟩, hi⟩ := ha
  rw [Presheaf.imageSieve_apply] at hi
  obtain ⟨t, ht⟩ := hi
  have ht' : t ≫ g i = a ≫ b := by
    rw [yoneda_map_app, yoneda_obj_map] at ht
    simpa using ht
  refine Scheme.fppfTopology.superset_covering ?_ (hcov₂ i Y t)
  refine iSup_le fun j => ?_
  intro Z a' ha'
  rw [Presheaf.imageSieve_apply] at ha'
  obtain ⟨t', ht''⟩ := ha'
  have ht'' : t' ≫ h i j = a' ≫ t := by
    rw [yoneda_map_app, yoneda_obj_map] at ht''
    simpa using ht''
  have hmem : Presheaf.imageSieve (yoneda.map (h i j ≫ g i)) b (a' ≫ a) := by
    rw [Presheaf.imageSieve_apply]
    refine ⟨t', ?_⟩
    have hcomp : t' ≫ (h i j ≫ g i) = (a' ≫ a) ≫ b := by
      rw [← Category.assoc, ht'', Category.assoc, ht', Category.assoc]
    simpa [yoneda_map_app, yoneda_obj_map] using hcomp
  exact le_iSup (fun p : Σ i, κ i =>
    Presheaf.imageSieve (yoneda.map (h p.1 p.2 ≫ g p.1)) b) ⟨i, j⟩ (a' ≫ a) hmem

end HodgeAtoms.Stack
