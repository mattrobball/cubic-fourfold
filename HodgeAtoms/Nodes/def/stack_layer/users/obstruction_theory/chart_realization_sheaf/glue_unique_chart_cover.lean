module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_unique_chart_cover_generator
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_unique_chart_cover_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_unique_chart_cover_compose_scheme

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Every covering sieve of the scheme-object étale site of an arbitrary scheme pseudofunctor
`S`, read at a scheme object `A`, refines to a family of arrows in the sieve whose induced
scheme-chart maps `h_i : T_i ⟶ A.U` cover `A.U` in the fppf topology. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_unique_chart_cover"]
theorem chartRealization_glueUnique_chartCover (S : SchPseudofunctor.{u}) :
    let I := InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object)
    ∀ (A : I) (Sv : Sieve A), Sv ∈ schemeObjectSite S A →
      ∃ (ι : Type u) (C : ι → I) (c : ∀ i, C i ⟶ A)
        (g : ∀ i, (C i).U ⟶ A.U),
        (∀ i, Sv.arrows (c i)) ∧
        (∀ i, g i = AlgSpace.ofScheme.preimage
          ((C i).chart.inv ≫ (c i).hom.φ ≫ A.chart.hom)) ∧
        (∀ (T₀ : Scheme.{u}) (b : (T₀ ⟶ A.U)),
          (⨆ i, Presheaf.imageSieve (yoneda.map (g i)) b) ∈ Scheme.fppfTopology T₀) := by
  have key : ∀ {Y : InducedCategory (AlgebraicSpaceEtaleObject S)
        (fun A : SchemeChartEtaleObjectData S => A.object)} {Sv : Sieve Y},
      (Precoverage.comap
        (inducedFunctor (fun A : SchemeChartEtaleObjectData S => A.object))
        (etalePrecoverage S)).Saturate Y Sv →
      ∃ (ι : Type u) (C : ι → InducedCategory (AlgebraicSpaceEtaleObject S)
          (fun A : SchemeChartEtaleObjectData S => A.object))
        (c : ∀ i, C i ⟶ Y) (g : ∀ i, (C i).U ⟶ Y.U),
        (∀ i, Sv.arrows (c i)) ∧
        (∀ i, g i = AlgSpace.ofScheme.preimage
          ((C i).chart.inv ≫ (c i).hom.φ ≫ Y.chart.hom)) ∧
        (∀ (T₀ : Scheme.{u}) (b : (T₀ ⟶ Y.U)),
          (⨆ i, Presheaf.imageSieve (yoneda.map (g i)) b) ∈ Scheme.fppfTopology T₀) := by
    intro Y Sv h
    induction h with
    | of Y R hR =>
      obtain ⟨ι, C, c, g, hR', hg, hcov⟩ :=
        chartRealization_glueUnique_chartCover_generator S Y R hR
      refine ⟨ι, C, c, g, fun i => ?_, hg, hcov⟩
      rw [Sieve.generate_apply]
      exact ⟨C i, 𝟙 (C i), c i, hR' i, Category.id_comp (c i)⟩
    | top Y =>
      refine ⟨PUnit.{u + 1}, fun _ => Y, fun _ => 𝟙 Y, fun _ => 𝟙 Y.U,
        fun _ => trivial, fun _ => ?_, fun T₀ b => ?_⟩
      · have hφ : EtaleSiteHom.φ (𝟙 Y.object) = 𝟙 Y.object.V := rfl
        simp [CategoryTheory.InducedCategory.id_hom, hφ]
      · refine Scheme.fppfTopology.superset_covering ?_
          (Scheme.fppfTopology.top_mem T₀)
        intro Z a _
        refine le_iSup (fun _ : PUnit.{u + 1} =>
          Presheaf.imageSieve (yoneda.map (𝟙 Y.U)) b) PUnit.unit a ?_
        rw [Presheaf.imageSieve_apply]
        exact ⟨a ≫ b, by simp⟩
    | pullback X Ss hSs Y f ih =>
      obtain ⟨ι, C, c, g, hSmem, hg, hcov⟩ := ih
      obtain ⟨P, d, p, g', hd, hg', hcov'⟩ :=
        chartRealization_glueUnique_chartCover_pullback S f hg hcov
      refine ⟨ι, P, d, g', fun i => ?_, hg', hcov'⟩
      rw [Sieve.pullback_apply, hd i]
      exact Ss.downward_closed (hSmem i) (p i)
    | transitive X Ss R hSs hR ihSs ihR =>
      obtain ⟨ι, C, c, g, hSmem, hg, hcov⟩ := ihSs
      have hex : ∀ i, ∃ (κ : Type u)
          (D : κ → InducedCategory (AlgebraicSpaceEtaleObject S)
            (fun A : SchemeChartEtaleObjectData S => A.object))
          (d : ∀ j, D j ⟶ C i) (h : ∀ j, (D j).U ⟶ (C i).U),
          (∀ j, (R.pullback (c i)).arrows (d j)) ∧
          (∀ j, h j = AlgSpace.ofScheme.preimage
            ((D j).chart.inv ≫ (d j).hom.φ ≫ (C i).chart.hom)) ∧
          (∀ (T₀ : Scheme.{u}) (b : (T₀ ⟶ (C i).U)),
            (⨆ j, Presheaf.imageSieve (yoneda.map (h j)) b) ∈
              Scheme.fppfTopology T₀) :=
        fun i => ihR (hSmem i)
      choose κ D d h hdmem hdform hdcov using hex
      refine ⟨Σ i, κ i, fun p => D p.1 p.2, fun p => d p.1 p.2 ≫ c p.1,
        fun p => h p.1 p.2 ≫ g p.1, fun p => ?_, fun p => ?_, fun T₀ b => ?_⟩
      · simpa only [Sieve.pullback_apply] using hdmem p.1 p.2
      · have hφcomp : (d p.1 p.2 ≫ c p.1).hom.φ =
            (d p.1 p.2).hom.φ ≫ (c p.1).hom.φ := rfl
        apply CategoryTheory.Functor.map_injective AlgSpace.ofScheme
        rw [Functor.map_comp, hdform p.1 p.2, hg p.1, hφcomp]
        simp only [CategoryTheory.Functor.map_preimage, Category.assoc]
        rw [Iso.hom_inv_id_assoc]
      · exact chartRealization_glueUnique_chartCover_composeScheme hcov hdcov T₀ b
  intro _ A Sv hSv
  have hsat : (Precoverage.comap
      (inducedFunctor (fun A : SchemeChartEtaleObjectData S => A.object))
      (etalePrecoverage S)).Saturate A Sv := hSv
  exact key hsat

end HodgeAtoms.Stack
