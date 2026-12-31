module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_composite
public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_total_modification
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- Overlap transport factors through a single arrow to the common base. -/
theorem bigJFixed_overlap_arrows {T₁ T₂ S U : Scheme.{0}} {D : StackInGroupoids.{0}}
    (d₁ : St[schemeStack T₁] ⟶ St[D]) (d₂ : St[schemeStack T₂] ⟶ St[D])
    (f₁ : S ⟶ T₁) (f₂ : S ⟶ T₂) (r : U ⟶ S)
    (δ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := St[schemeStack S]) (G := St[D]))
      ((schemeStackMap f₁).vcomp d₁) ((schemeStackMap f₂).vcomp d₂)) :
    (CoGrothendieck.ι D.toSchPseudofunctor U).map ((δ.hom.as.app ⟨op U⟩).toNatTrans.app ⟨⟨r⟩⟩) ≫
      (CoGrothendieck.map d₂).map (nodeChartArrow (r ≫ f₂)) =
    (CoGrothendieck.map ((schemeStackMap f₁).vcomp d₁)).map (nodeChartArrow r) ≫
      (CoGrothendieck.ι D.toSchPseudofunctor S).map ((δ.hom.as.app ⟨op S⟩).toNatTrans.app ⟨⟨𝟙 S⟩⟩) ≫
      (CoGrothendieck.map d₂).map (nodeChartArrow (𝟙 S ≫ f₂)) := by
  have e := coGrothendieck_map_modification_naturality _ _ δ.hom (nodeChartArrow r)
  erw [bigJFixed_chart_composite d₂ f₂ r, ← Category.assoc, ← e, Category.assoc]
end HodgeAtoms.Stack
