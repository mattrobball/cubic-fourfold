module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A single site restriction of the chart realization agrees with the scheme-level restriction
map on the chart scheme: two sections of a chart realization that have equal site restrictions
along one site arrow have equal images under TauCeti's `bigSectionsRestrict` along the induced
chart map, viewed as a morphism of schemes over `Z`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_unique_restriction_compare"]
theorem chartRealization_glueUnique_restrictionCompare (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let I := InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object)
    let gT : S.StrongTrans (schemeStack Z).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom g.hom
    let Q := ((PresheafOfModules.toPresheaf
      ((chartRealizationStructureRingPresheaf S) ⋙ forget₂ CommRingCat RingCat)).obj
      (chartRealization X Z g N hN)) ⋙ forget AddCommGrpCat
    ∀ (A B : I) (f : B ⟶ A) (t₁ t₂ : Q.obj (Opposite.op A)),
      Q.map f.op t₁ = Q.map f.op t₂ →
      Scheme.Modules.bigSectionsRestrict N
          (Over.homMk (U := Over.mk (schemeChartToBase B gT))
            (V := Over.mk (schemeChartToBase A gT))
            (AlgSpace.ofScheme.preimage (B.chart.inv ≫ f.hom.φ ≫ A.chart.hom))
            (chartRealizationRestrictionBaseCompatibility S Z (Opposite.op A) (Opposite.op B)
              f.op gT))
          (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op A)) t₁) =
        Scheme.Modules.bigSectionsRestrict N
          (Over.homMk (U := Over.mk (schemeChartToBase B gT))
            (V := Over.mk (schemeChartToBase A gT))
            (AlgSpace.ofScheme.preimage (B.chart.inv ≫ f.hom.φ ≫ A.chart.hom))
            (chartRealizationRestrictionBaseCompatibility S Z (Opposite.op A) (Opposite.op B)
              f.op gT))
          (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op A)) t₂) := by
  intro S I gT Q A B f t₁ t₂ h
  have hunfold : ∀ t : Q.obj (Opposite.op A),
      Q.map f.op t = (chartRealizationRestriction X Z g N hN
        (Opposite.op A) (Opposite.op B) f.op).hom t := fun _ => rfl
  rw [hunfold, hunfold] at h
  have hf1 := chartRealizationRestrictionFormula X Z g N hN
    (Opposite.op A) (Opposite.op B) f.op t₁
  have hf2 := chartRealizationRestrictionFormula X Z g N hN
    (Opposite.op A) (Opposite.op B) f.op t₂
  exact hf1.symm.trans (h.trans hf2)

end HodgeAtoms.Stack
