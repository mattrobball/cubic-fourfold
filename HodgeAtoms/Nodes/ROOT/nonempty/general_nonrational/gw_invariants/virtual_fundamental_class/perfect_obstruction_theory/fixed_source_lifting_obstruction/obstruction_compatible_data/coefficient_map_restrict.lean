module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.coefficient_map_core
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.chart_pullback_transport

public section

open CategoryTheory Limits MonoidalClosed Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false
set_option maxRecDepth 4096

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (Et X) RingCat)

#check chartPullbackTransport

/-- The chart-transported coefficient morphism of a square of étale charts, written
directly as a transport of pullback modules along the chart square. -/
theorem obstructionCompatiblePsi_eq_chartPullbackTransport
    {S Y T₁ T₁' T₂ T₂' : Scheme.{u}}
    (q : Y ⟶ S)
    (i₁ : T₁ ⟶ T₁') (b₁ : T₁' ⟶ S)
    (i₂ : T₂ ⟶ T₂') (b₂ : T₂' ⟶ S)
    (a : T₁ ⟶ T₂)
    {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (π₁ : X₁ ⟶ AlgSpace.ofScheme.obj T₁)
    (f₁ : X₁ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₁ : f₁ ≫ AlgSpace.ofScheme.map q = π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁))
    (π₂ : X₂ ⟶ AlgSpace.ofScheme.obj T₂)
    (f₂ : X₂ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₂ : f₂ ≫ AlgSpace.ofScheme.map q = π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂))
    (hcπ : c ≫ π₂ = π₁ ≫ AlgSpace.ofScheme.map a)
    (hcf : c ≫ f₂ = f₁)
    (J₂ : T₂.Modules) (hJ₂ : J₂.IsQuasicoherent)
    (J₁ : T₁.Modules) (hJ₁ : J₁.IsQuasicoherent)
    (mm : (Scheme.Modules.pullback a).obj J₂ ⟶ J₁)
    (W : (inverseImageSquareCategory X₁ X₂ c).1)
    (D₂ : ((SheafOfModules.toSheaf (O X₂)).obj (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)).obj.obj (op (squareRightChart c W))) :
    obstructionCompatiblePsi (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W D₂ =
      chartPullbackTransport
        (Ω := (HodgeAtoms.schemeDifferentialPair q).1) (J₂ := J₂) (J₁ := J₁)
        (AlgSpace.ofScheme.preimage
          (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom))
        (schemeChartToBase W.obj.right (algebraicSpaceStackMap f₂))
        (schemeChartToBase W.obj.left (algebraicSpaceStackMap f₁))
        (schemeChartToBase W.obj.right (algebraicSpaceStackMap π₂))
        (schemeChartToBase W.obj.left (algebraicSpaceStackMap π₁)) a
        ((schemeChartToBase_square_comp_y c W f₂).trans (by rw [hcf]))
        (schemeChartToBase_square_comp_t c W π₁ π₂ a hcπ)
        mm
        ((coefficientChartEquiv q (i₂ ≫ b₂) J₂ hJ₂ X₂
          (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂ W.obj.right) D₂) := by
  rw [obstructionCompatiblePsi_def]
  symm
  exact chartPullbackTransport_def
    (s := AlgSpace.ofScheme.preimage
      (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom))
    (y₂ := schemeChartToBase W.obj.right (algebraicSpaceStackMap f₂))
    (y₁ := schemeChartToBase W.obj.left (algebraicSpaceStackMap f₁))
    (t₂ := schemeChartToBase W.obj.right (algebraicSpaceStackMap π₂))
    (t₁ := schemeChartToBase W.obj.left (algebraicSpaceStackMap π₁)) (a := a)
    (ey := (schemeChartToBase_square_comp_y c W f₂).trans (by rw [hcf]))
    (et := schemeChartToBase_square_comp_t c W π₁ π₂ a hcπ)
    (Ω := (HodgeAtoms.schemeDifferentialPair q).1) (J₂ := J₂) (J₁ := J₁)
    (mm := mm)
    (φ := (coefficientChartEquiv q (i₂ ≫ b₂) J₂ hJ₂ X₂
      (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂ W.obj.right) D₂)

end HodgeAtoms.Stack
