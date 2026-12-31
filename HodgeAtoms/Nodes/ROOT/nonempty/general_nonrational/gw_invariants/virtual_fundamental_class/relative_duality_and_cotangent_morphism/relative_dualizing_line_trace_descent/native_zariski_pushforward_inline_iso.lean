module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_presheaf_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_pushforward_ring_map
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- On each lifted open, the two module-valued sections are isomorphic by the identity map. -/
@[blueprint "native_zariski_pushforward_inline_iso"]
theorem nativeZariskiPushforward_inline_iso {X S : Scheme.{u}} (f : X ⟶ S) :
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
    let R := (ringCatSheaf RS).obj
    let R' := (ringCatSheaf RX).obj
    let hg : φZ.geometric.R =
        F.sheafPushforwardContinuous (Type (max u (u + 1))) J K := rfl
    let e := Classical.choose (ringedDirectImage_precomposition F φZ.geometric hg)
    let ψ := moduleDirectImageRingMap φZ ≫
      (sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map (e.inv.app RX)
    let φ : R ⟶ F.op ⋙ R' := ψ.hom
    ∀ (M : X.Modules) (U : (AsSmall.{u + 1} S.Opens)ᵒᵖ),
      ∃ α : ((Scheme.Modules.pushforward f ⋙ nativeZariskiPresheafLift S).obj M).obj U ≅
          ((nativeZariskiPresheafLift X ⋙ PresheafOfModules.pushforward φ).obj M).obj U,
        ∀ s : ((Scheme.Modules.pushforward f ⋙ nativeZariskiPresheafLift S).obj M).obj U,
          HEq (α.hom s) s := by
  intro eX eS JS JX J K G F φZ RS RX R R' hg e ψ φ M U
  have hφ := nativeZariskiPushforward_ring_map f
  refine ⟨ModuleCat.isoMk (Iso.refl _) ?_, ?_⟩
  · intro r
    ext x
    let MU := ((nativeZariskiPresheafLift X).obj M).obj (F.op.obj U)
    exact congrArg
      (fun a : R.obj U ⟶ R'.obj (F.op.obj U) => (MU.smul (a r)).asHom x)
      (hφ U)
  · intro s
    exact HEq.rfl

end HodgeAtoms.SchemeEtaleZariski
