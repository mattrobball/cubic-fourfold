module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change

public section
open CategoryTheory Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u

/-- Evaluating a conormal class through a map normalized on the unit
of extension of scalars gives the original section in the ring. -/
theorem cotangentKernelSectionClass_value
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {A B : Sheaf J CommRingCat.{u+1}} (φ : A ⟶ B) {V : C}
    (s : (cotangentKernelInSourceRing φ).val.obj (op V))
    (m : (cotangentKernelInQuotientRing φ).val.obj (op V) → A.obj.obj (op V)) :
    let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{u+1})).map φ ≫
      (Functor.sheafPushforwardContinuousId RingCat.{u+1} J).inv.app (ringCatSheaf B)
    letI : (SheafOfModules.pushforward.{u+1} (F := 𝟭 C) ψ).IsRightAdjoint := by
      letI : (PresheafOfModules.pushforward.{u+1} (F := 𝟭 C) ψ.hom).IsRightAdjoint :=
        PresheafOfModules.instIsRightAdjointPushforward _
      exact SheafOfModules.instIsRightAdjointPushforward _
    m (((SheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) ψ).unit.app
      (cotangentKernelInSourceRing φ)).val.app (op V) s) =
        (kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C) ψ)).val.app (op V) s →
    m (cotangentKernelSectionClass φ s) = cotangentKernelSectionValue φ s := by
  intro ψ h
  exact h
end HodgeAtoms.Stack
