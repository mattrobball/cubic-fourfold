module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- On every lifted open, the adjoint ring map of the lifted ringed-topos morphism
of `f` sends a lifted section of the structure sheaf of `S` to the universe lift of
the value of the structure-sheaf map of `f` at the corresponding open. -/
@[blueprint "zariski_lifted_module_direct_image_ring_map_app"]
theorem zariskiLiftedModuleDirectImageRingMap_app {X S : Scheme.{u}} (f : X ⟶ S) :
    ∀ (U : (AsSmall.{u+1} S.Opens)ᵒᵖ)
      (r : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} S).1).obj.obj U),
      (RingCat.Hom.hom
        (((sheafCompose (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology S))
            (forget₂ CommRingCat RingCat.{u+1})).map
          ((RingedToposMorphism.ringedInverseDirectAdjunction
              (zariskiLiftedRingedToposMorphism.{u,u+1} f).geometric).homEquiv
            (zariskiLiftedCommRingSheaf.{u,u+1} S).1 (zariskiLiftedCommRingSheaf.{u,u+1} X).1
            (zariskiLiftedRingedToposMorphism.{u,u+1} f).structureMap)).hom.app U) r) =
      ULift.up ((f.toLRSHom.c.app (Opposite.op (AsSmall.down.obj U.unop))).hom r.down) := by
  intro U r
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
  let hring : RS ⟶ (F.sheafPushforwardContinuous CommRingCat.{u + 1} J K).obj RX :=
    ⟨{ app := fun V => CommRingCat.ofHom
          (f.toLRSHom.c.app (eS.inverse.op.obj V)).hom.ulift
       naturality := by
         intro V W a
         ext s
         exact congrArg ULift.up (ConcreteCategory.congr_hom
           (f.toLRSHom.c.naturality (eS.inverse.op.map a)) s.down) }⟩
  let δ := Classical.choose (ringedDirectImage_precomposition F φZ.geometric rfl)
  set_option backward.isDefEq.respectTransparency false in
  have hstruct : ((RingedToposMorphism.ringedInverseDirectAdjunction φZ.geometric).homEquiv RS RX)
      φZ.structureMap = hring ≫ δ.hom.app RX := by
    dsimp only [φZ, RS, RX]
    simp only [zariskiLiftedRingedToposMorphism]
    rw [Equiv.apply_symm_apply]
  have hδ := Classical.choose_spec (ringedDirectImage_precomposition F φZ.geometric rfl) RX
  let UJ := (sheafCommRingEquivCommRingObj J).functor ⋙
    CommRingObjCat.forget (Sheaf J (Type (u + 1)))
  have hδ' : UJ.map (δ.hom.app RX) = 𝟙 _ := by
    have h2 := hδ
    rw [eqToHom_refl, Category.id_comp] at h2
    have hid : (RingedToposMorphism.underlyingDirectImageIdentification φZ.geometric).inv.app RX
        ≫ (RingedToposMorphism.underlyingDirectImageIdentification φZ.geometric).hom.app RX
          = 𝟙 _ := Iso.inv_hom_id_app _ RX
    have hinv :
        (RingedToposMorphism.underlyingDirectImageIdentification φZ.geometric).inv.app RX
          = 𝟙 _ := rfl
    rw [hinv, Category.id_comp] at hid
    exact h2.trans hid
  have hchain :
      (RingCat.Hom.hom
        (((sheafCompose J (forget₂ CommRingCat RingCat.{u+1})).map
          ((RingedToposMorphism.ringedInverseDirectAdjunction φZ.geometric).homEquiv RS RX
            φZ.structureMap)).hom.app U) r) =
      (δ.hom.app RX).hom.app U (hring.hom.app U r) := by
    rw [hstruct, Functor.map_comp]
    rfl
  rw [hchain]
  have hdelta_val := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hδ') U) (hring.hom.app U r)
  exact hdelta_val

end HodgeAtoms.SchemeEtaleZariski
