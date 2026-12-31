module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_presheaf_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_pushforward_inline_iso
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- Sectionwise lifting commutes with direct image along the lifted inverse
image of opens. The comparison is the identity on lifted sections. -/
@[blueprint "native_zariski_presheaf_lift_pushforward"]
theorem nativeZariskiPresheafLift_pushforward {X S : Scheme.{u}} (f : X ⟶ S) :
    let eX : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let eS : S.Opens ≌ AsSmall.{u + 1} S.Opens := AsSmall.equiv
    let JS := Opens.grothendieckTopology S
    let JX := Opens.grothendieckTopology X
    let J := eS.inverse.inducedTopology JS
    let K := eX.inverse.inducedTopology JX
    let G := Opens.map f.base ⋙ eX.functor
    letI : G.IsContinuous JS K := Functor.isContinuous_comp _ _ JS JX K
    let F := eS.inverse ⋙ G
    letI : F.IsContinuous J K := Functor.isContinuous_comp _ _ J JS K
    let φZ := zariskiLiftedRingedToposMorphism.{u, u + 1} f
    let RS := (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
    let RX := (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
    let hg : φZ.geometric.R =
        F.sheafPushforwardContinuous (Type (max u (u + 1))) J K := rfl
    let e := Classical.choose (ringedDirectImage_precomposition F φZ.geometric hg)
    let forgetCR := forget₂ CommRingCat.{u + 1} RingCat.{u + 1}
    let ψ := moduleDirectImageRingMap φZ ≫
      (sheafCompose J forgetCR).map (e.inv.app RX)
    let R := (ringCatSheaf RS).obj
    let R' := (ringCatSheaf RX).obj
    let φ : R ⟶ F.op ⋙ R' := ψ.hom
    ∃ α : Scheme.Modules.pushforward f ⋙ nativeZariskiPresheafLift S ≅
        nativeZariskiPresheafLift X ⋙ PresheafOfModules.pushforward φ,
      ∀ (M : X.Modules) (U : (AsSmall.{u + 1} S.Opens)ᵒᵖ)
        (s : ((nativeZariskiPresheafLift S).obj ((Scheme.Modules.pushforward f).obj M)).obj U),
        HEq ((α.hom.app M).app U s) s := by
  intro eX eS JS JX J K G F φZ RS RX hg e forgetCR ψ R R' φ
  refine ⟨NatIso.ofComponents
    (fun M => PresheafOfModules.isoMk
      (fun U => Classical.choose (nativeZariskiPushforward_inline_iso f M U)) ?_) ?_, ?_⟩
  · intro U V a
    ext x
    simp only [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply]
    have hU := Classical.choose_spec (nativeZariskiPushforward_inline_iso f M U) x
    have hV := Classical.choose_spec (nativeZariskiPushforward_inline_iso f M V)
      (((Scheme.Modules.pushforward f ⋙ nativeZariskiPresheafLift S).obj M).map a x)
    rw [eq_of_heq hV, eq_of_heq hU]
    rfl
  · intro M N g
    ext U x
    simp only [PresheafOfModules.comp_app, PresheafOfModules.isoMk_hom_app,
      ModuleCat.comp_apply]
    have hM := Classical.choose_spec (nativeZariskiPushforward_inline_iso f M U) x
    have hN := Classical.choose_spec (nativeZariskiPushforward_inline_iso f N U)
      (((Scheme.Modules.pushforward f ⋙ nativeZariskiPresheafLift S).map g).app U x)
    rw [eq_of_heq hN, eq_of_heq hM]
    rfl
  · intro M U s
    exact Classical.choose_spec (nativeZariskiPushforward_inline_iso f M U) s

end HodgeAtoms.SchemeEtaleZariski
