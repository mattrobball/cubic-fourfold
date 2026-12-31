module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- At each stored scheme chart, the sections of the big fppf structure sheaf are the
lifted global functions of the chart scheme. -/
@[blueprint "big_flat_chart_sections_identification"]
theorem bigFlatChartSectionsIdentification
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T))) :
    let X := sliceExtension F
    let Rfl := site.structureSheafAsSmall.{0, 1, 1}
    let q := schemeChartToBigFlat F ⋙
      (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)
    ∀ (A : SchemeChartEtaleObjectData X),
      Rfl.obj.obj (op (q.obj A)) =
      CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op A.U))) := by
  intro X Rfl q A
  let a := (A.toX.app ⟨op A.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 A.U)))
  have hbase :
      ((Pseudofunctor.CoGrothendieck.forget F).obj
        a.1) = Over.mk (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g a) := by
    change a.1.base = _
    exact HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.base_eq a
  simp [Rfl, q, StackBigFlatSite.structureSheafAsSmall, commRingSheafUniverseLift,
    site.carrierSheaf_eq, schemeChartToBigFlat, schemeChartToBigFlatPrefunctor,
    sliceExtensionTotalComparison, sliceExtension]
  have hleft :
      ((Pseudofunctor.CoGrothendieck.forget F).obj a.1).left = A.U := by
    simp
  have hcomm :
      CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op ((Pseudofunctor.CoGrothendieck.forget F).obj a.1).left))) =
        CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op A.U))) :=
    congrArg (fun U : Scheme => CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op U)))) hleft
  simpa using hcomm

end HodgeAtoms.Stack
