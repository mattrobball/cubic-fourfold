module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends.api
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits

public section
open CategoryTheory Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a derivation into a module over the target ring to the
kernel gives a linear map on the conormal module. -/
theorem cotangentKernelDerivation
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {T A B : Sheaf J CommRingCat.{u+1}} (α : T ⟶ A) (φ : A ⟶ B)
    (M : SheafOfModules.{u+1} (ringCatSheaf B)) :
    let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{u+1})).map φ ≫
      (Functor.sheafPushforwardContinuousId RingCat.{u+1} J).inv.app (ringCatSheaf B)
    let N := (SheafOfModules.pushforward.{u+1} (F := 𝟭 C) ψ).obj M
    ∀ d : PresheafOfModulesOfCommRing.Derivation' N.val α.hom,
    ∃ f : cotangentKernelInQuotientRing φ ⟶ M,
      ∀ (V : C) (s : (cotangentKernelInSourceRing φ).val.obj (op V)),
        (f.val.app (op V)).hom (cotangentKernelSectionClass φ s) =
          d.d (cotangentKernelSectionValue φ s) := by
  intro ψ N d
  have : (PresheafOfModules.pushforward.{u+1} (F := 𝟭 C) ψ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  have : (SheafOfModules.pushforward.{u+1} (F := 𝟭 C) ψ).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward _
  let I := cotangentKernelInSourceRing φ
  let ι := kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C) ψ)
  let m (V : Cᵒᵖ) : I.val.obj V ⟶ N.val.obj V :=
    ModuleCat.ofHom (X := I.val.obj V) (Y := N.val.obj V) {
      toFun := fun x => d.d ((ι.val.app V).hom x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => by
        let a : A.obj.obj V := (ι.val.app V).hom x
        let b : A.obj.obj V := r
        have hz : (φ.hom.app V).hom a = 0 :=
          map_cotangentKernelSectionValue φ (V := V.unop) x
        rw [map_smul]
        change d.d (b * a) = b • d.d a
        rw [d.d_mul]
        have hz' : a • d.d b = 0 := by
          change (show (ringCatSheaf B).obj.obj V from
            (φ.hom.app V).hom a) • (show M.val.obj V from d.d b) = 0
          rw [hz, zero_smul]
        rw [hz', add_zero] }
  have hn : ∀ (V W : Cᵒᵖ) (q : V ⟶ W), I.val.map q ≫
      (ModuleCat.restrictScalars ((ringCatSheaf A).obj.map q).hom).map (m W) =
      m V ≫ N.val.map q := by
    intro V W q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (congrArg d.d (PresheafOfModules.naturality_apply ι.val q x)).trans
      (d.d_map q ((ι.val.app V).hom x))
  let l : I ⟶ N := ⟨⟨m, fun {V W} q => hn V W q⟩⟩
  let adj := SheafOfModules.pullbackPushforwardAdjunction.{u+1} (F := 𝟭 C) ψ
  refine ⟨(adj.homEquiv I M).symm l, ?_⟩
  intro V s
  have h := (adj.homEquiv I M).apply_symm_apply l
  rw [Adjunction.homEquiv_unit] at h
  exact congrArg (fun z => (z.val.app (op V)).hom s) h

end HodgeAtoms.Stack
