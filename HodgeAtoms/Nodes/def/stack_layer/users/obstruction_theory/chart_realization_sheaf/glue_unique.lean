module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_unique_chart_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_unique_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_unique_restriction_compare
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Sections of a chart realization that agree on a covering sieve are equal. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_unique"]
theorem chartRealization_glueUnique (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent) :
    Presieve.IsSeparated (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
      (((PresheafOfModules.toPresheaf
        ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor) ⋙
          forget₂ CommRingCat RingCat)).obj (chartRealization X Z g N hN)) ⋙
        forget AddCommGrpCat) := by
  let S := (ofAlgSpace X).toSchPseudofunctor
  let gT : S.StrongTrans (schemeStack Z).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom g.hom
  intro A Sv hSv x t₁ t₂ ht₁ ht₂
  obtain ⟨ι, C, c, gch, hSmem, hgEq, hcov⟩ :=
    chartRealization_glueUnique_chartCover S A Sv hSv
  let gpre : ∀ i, (C i).U ⟶ A.U :=
    fun i => AlgSpace.ofScheme.preimage ((C i).chart.inv ≫ (c i).hom.φ ≫ A.chart.hom)
  have hp : ∀ i, gpre i = gch i := fun i => (hgEq i).symm
  have hcov' : ∀ (T₀ : Scheme.{u}) (b : (T₀ ⟶ A.U)),
      (⨆ i, Presheaf.imageSieve (yoneda.map (gpre i)) b) ∈ Scheme.fppfTopology T₀ := by
    intro T₀ b
    simpa only [hp] using hcov T₀ b
  have key : ∀ i,
      Scheme.Modules.bigSectionsRestrict N
        (Over.homMk (U := Over.mk (schemeChartToBase (C i) gT))
          (V := Over.mk (schemeChartToBase A gT)) (gpre i)
          (chartRealizationRestrictionBaseCompatibility S Z (Opposite.op A) (Opposite.op (C i)) (c i).op gT))
        (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op A)) t₁) =
      Scheme.Modules.bigSectionsRestrict N
        (Over.homMk (U := Over.mk (schemeChartToBase (C i) gT))
          (V := Over.mk (schemeChartToBase A gT)) (gpre i)
          (chartRealizationRestrictionBaseCompatibility S Z (Opposite.op A) (Opposite.op (C i)) (c i).op gT))
        (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op A)) t₂) := by
    intro i
    have hfam := (ht₁ (Y := C i) (f := c i) (hSmem i)).trans
      (ht₂ (Y := C i) (f := c i) (hSmem i)).symm
    exact chartRealization_glueUnique_restrictionCompare X Z g N hN A (C i) (c i) t₁ t₂ hfam
  have hscheme := chartRealization_glueUnique_scheme
    (pA := schemeChartToBase A gT) (T := fun i => (C i).U) (g := gpre)
    (hcov := hcov')
    (pB := fun i => schemeChartToBase (C i) gT)
    (hg := fun i => chartRealizationRestrictionBaseCompatibility S Z (Opposite.op A) (Opposite.op (C i)) (c i).op gT)
    (N := N) _ _ key
  exact hscheme

end HodgeAtoms.Stack
