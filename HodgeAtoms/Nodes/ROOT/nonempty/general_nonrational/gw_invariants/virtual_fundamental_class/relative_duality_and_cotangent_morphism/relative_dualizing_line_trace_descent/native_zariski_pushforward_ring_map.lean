module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- On every lifted open the lifted ring map is the universe lift of the
structure-sheaf map. -/
@[blueprint "native_zariski_pushforward_ring_map"]
theorem nativeZariskiPushforward_ring_map {X S : Scheme.{u}} (f : X ⟶ S) :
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
    ∀ (U : (AsSmall.{u + 1} S.Opens)ᵒᵖ),
      φ.app U = RingCat.ofHom (f.toLRSHom.c.app (eS.inverse.op.obj U)).hom.ulift := by
  intro eX eS JS JX J K G F φZ RS RX hg e forgetCR ψ R R' φ
  intro U
  letI : G.IsContinuous JS K := Functor.isContinuous_comp _ _ JS JX K
  letI : F.IsContinuous J K := Functor.isContinuous_comp _ _ J JS K
  -- The structure map of `f` at the native open, universe lifted, as a ring-sheaf morphism.
  let h : RS ⟶ (F.sheafPushforwardContinuous CommRingCat J K).obj RX :=
    ⟨{ app := fun V => CommRingCat.ofHom
          (f.toLRSHom.c.app (eS.inverse.op.obj V)).hom.ulift
       naturality := by
         intro V W a
         ext s
         exact congrArg ULift.up (ConcreteCategory.congr_hom
           (f.toLRSHom.c.naturality (eS.inverse.op.map a)) s.down) }⟩
  -- Step 1: `moduleDirectImageRingMap φZ` composed with `e.inv` is a `sheafCompose` image.
  have hψ : (moduleDirectImageRingMap φZ ≫
      (sheafCompose J forgetCR).map (e.inv.app RX)) =
      (sheafCompose J forgetCR).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction φZ.geometric).homEquiv RS RX
            φZ.structureMap ≫ e.inv.app RX) := by
    rw [moduleDirectImageRingMap_def, Functor.map_comp]
  -- Step 2: the transposed structure map is `h ≫ δ.app`, and `δ = e`, so `e.inv` cancels.
  set_option backward.isDefEq.respectTransparency false in
  have hφ : (RingedToposMorphism.ringedInverseDirectAdjunction φZ.geometric).homEquiv RS RX
      φZ.structureMap ≫ e.inv.app RX = h := by
    subst RS
    subst RX
    dsimp only [φZ]
    simp only [zariskiLiftedRingedToposMorphism]
    rw [Equiv.apply_symm_apply, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  -- Step 3: the section component is the universe lift of the structure map.
  have hcomp : ((sheafCompose J forgetCR).map h).hom.app U =
      RingCat.ofHom (f.toLRSHom.c.app (eS.inverse.op.obj U)).hom.ulift := by
    rfl
  show ((moduleDirectImageRingMap φZ ≫
      (sheafCompose J forgetCR).map (e.inv.app RX))).hom.app U = _
  rw [hψ]
  rw [hφ]
  exact hcomp

end HodgeAtoms.SchemeEtaleZariski
