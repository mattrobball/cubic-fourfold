module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change

public section
open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

/-- Multiplying a kernel section multiplies its class by the image of the scalar. -/
theorem bigJFixed_kernel_smul {C : Type 1} [SmallCategory C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    {A B : Sheaf J CommRingCat.{1}} (φ : A ⟶ B) {V : C}
    (a : A.obj.obj (op V)) (s : (cotangentKernelInSourceRing φ).val.obj (op V)) :
    ∃ t : (cotangentKernelInSourceRing φ).val.obj (op V),
      cotangentKernelSectionValue φ t = a * cotangentKernelSectionValue φ s ∧
      cotangentKernelSectionClass φ t =
        (show (ringCatSheaf B).obj.obj (op V) from φ.hom.app (op V) a) •
          cotangentKernelSectionClass φ s := by
  let r : (ringCatSheaf A).obj.obj (op V) := a
  refine ⟨r • s, ?_, ?_⟩
  · unfold cotangentKernelSectionValue
    rw [map_smul]
    rfl
  · unfold cotangentKernelSectionClass
    rw [map_smul]
    rfl

end HodgeAtoms
