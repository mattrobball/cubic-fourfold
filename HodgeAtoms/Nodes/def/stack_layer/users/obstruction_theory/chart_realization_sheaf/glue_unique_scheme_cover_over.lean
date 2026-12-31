module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Over

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A family of morphisms of schemes over `Z` whose image sieves cover in the fppf topology
after every base change generates a covering sieve for the induced fppf topology on the
category of schemes over `Z`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_unique_scheme_cover_over"]
theorem chartRealization_glueUniqueSchemeCoverOver {Z A : Scheme.{u}} {ι : Type*}
    (pA : A ⟶ Z) (T : ι → Scheme.{u}) (g : ∀ i, T i ⟶ A)
    (hcov : ∀ (T₀ : Scheme.{u}) (b : (T₀ ⟶ A)),
      (⨆ i, Presheaf.imageSieve (yoneda.map (g i)) b) ∈ Scheme.fppfTopology T₀)
    (pB : ∀ i, T i ⟶ Z) (hg : ∀ i, g i ≫ pA = pB i) :
    Sieve.generate
        (Presieve.ofArrows (fun i => Over.mk (pB i))
          (fun i => Over.homMk (U := Over.mk (pB i)) (V := Over.mk pA) (g i) (hg i))) ∈
      (Scheme.fppfTopology.over Z) (Over.mk pA) := by
  rw [GrothendieckTopology.mem_over_iff]
  refine Scheme.fppfTopology.superset_covering ?_ (hcov A (𝟙 A))
  refine iSup_le fun i => ?_
  intro T₀ g₀ hg₀
  rw [Presheaf.imageSieve_apply] at hg₀
  obtain ⟨t, ht⟩ := hg₀
  have ht' : t ≫ g i = g₀ := by
    rw [yoneda_map_app, yoneda_obj_map] at ht
    simpa using ht
  refine ⟨Over.mk (pB i),
    Over.homMk (U := Over.mk (pB i)) (V := Over.mk pA) (g i) (hg i), t,
    ⟨Over.mk (pB i), 𝟙 _, Over.homMk (U := Over.mk (pB i)) (V := Over.mk pA) (g i) (hg i),
      .mk i, by simp⟩, ?_⟩
  show g₀ = t ≫ (Over.forget Z).map
    (Over.homMk (U := Over.mk (pB i)) (V := Over.mk pA) (g i) (hg i))
  have hmap_eq : (Over.forget Z).map
      (Over.homMk (U := Over.mk (pB i)) (V := Over.mk pA) (g i) (hg i)) = g i := rfl
  rw [hmap_eq]
  exact ht'.symm

end HodgeAtoms.Stack
