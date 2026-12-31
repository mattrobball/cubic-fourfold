module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.coherent_summands
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.map_data

public noncomputable section

open CategoryTheory Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v₁ u₁

/-- Package summand strictness for use with a family of classifying maps. -/
theorem extensionWithCoherentSummands
    {C : Type u₁} [Category.{v₁} C] {S : C}
    (F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'})
    (α : F.StrongTrans G)
    (H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'})
    (ρ : (sliceExtension F).StrongTrans H)
    (hρ : ∀ (T : C), (ρ.app ⟨op T⟩).toFunctor.IsEquivalence) :
    ∃ (αExt : H.StrongTrans (sliceExtension G))
      (β : (sliceExtension F).StrongTrans (sliceExtension G)),
      ∃ hObj : ∀ (T : C) (g : T ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
        ((β.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk g x)) =
          SliceExtension.mk g ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x),
      CoherentSummands α β hObj ∧
      Nonempty (@Iso _
        (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension F)
          (G := sliceExtension G)) (ρ.vcomp αExt) β) ∧
      Nonempty
        ((sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map α) ≅
          (Pseudofunctor.CoGrothendieck.map (ρ.vcomp αExt) ⋙
            sliceExtensionTotalComparison G)) := by
  obtain ⟨αExt, β, hObj, hFun, hBC, hmod, htotal⟩ :=
    universalFamilyExtensionSummandStrict F G α H ρ hρ
  exact ⟨αExt, β, hObj, (coherentSummands_iff α β hObj).2 ⟨hFun, hBC hFun⟩, hmod, htotal⟩

end HodgeAtoms.Stack
