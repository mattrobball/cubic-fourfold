module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.smul_app

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The forward sheaf direct-image comparison, characterized on sections. -/
@[blueprint "native_zariski_sheaf_lift_pushforward_hom"]
theorem nativeZariskiSheafLift_pushforward_hom {X S : Scheme.{u}} (f : X ⟶ S) :
    ∃ γ : Scheme.Modules.pushforward f ⋙ nativeZariskiSheafLift S ⟶
        nativeZariskiSheafLift X ⋙
          moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f),
      ∀ (M : X.Modules) (U : (AsSmall.{u+1} S.Opens)ᵒᵖ)
        (s : ((nativeZariskiSheafLift S).obj ((Scheme.Modules.pushforward f).obj M)).val.obj U),
        HEq ((γ.app M).val.app U s) s := by
  let eS : S.Opens ≌ AsSmall.{u + 1} S.Opens := AsSmall.equiv
  let eX : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let JS := Opens.grothendieckTopology S
  let JX := Opens.grothendieckTopology X
  let J := eS.inverse.inducedTopology JS
  let K := eX.inverse.inducedTopology JX
  let G := Opens.map f.base ⋙ eX.functor
  let : G.IsContinuous JS K := Functor.isContinuous_comp _ _ JS JX K
  let F := eS.inverse ⋙ G
  let : F.IsContinuous J K := Functor.isContinuous_comp _ _ J JS K
  let φZ := zariskiLiftedRingedToposMorphism.{u, u + 1} f
  let RS := (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
  let RX := (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
  let F1 := Scheme.Modules.pushforward f ⋙ nativeZariskiSheafLift S
  let F2 := nativeZariskiSheafLift X ⋙ moduleDirectImage φZ
  let : MonoidalCategory (Sheaf J (Type (u + 1))) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let : MonoidalCategory (Sheaf K (Type (u + 1))) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let : @BraidedCategory (Sheaf J (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : Limits.PreservesLimitsOfSize.{0, 0} φZ.geometric.R :=
    φZ.geometric.adj.rightAdjoint_preservesLimits
  let : Limits.PreservesFiniteProducts φZ.geometric.R := inferInstance
  let : φZ.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts φZ.geometric.R
  have hμ : ∀ (A B : Sheaf K (Type (u + 1))) (U : (AsSmall.{u + 1} S.Opens)ᵒᵖ)
      (a : (φZ.geometric.R.obj A).obj.obj U) (b : (φZ.geometric.R.obj B).obj.obj U),
      (Functor.LaxMonoidal.μ φZ.geometric.R A B).hom.app U (a, b) = (a, b) := by
    intro A B U a b
    have h₁ := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_fst φZ.geometric.R A B)) U) (a, b)
    have h₂ := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_snd φZ.geometric.R A B)) U) (a, b)
    exact Prod.ext h₁ h₂
  have hadd : ∀ (M : X.Modules) (U : (AsSmall.{u+1} S.Opens)ᵒᵖ)
      (x y : (F1.obj M).val.obj U),
      ((x + y : (F1.obj M).val.obj U) : (F2.obj M).val.obj U) =
        @Add.add ((F2.obj M).val.obj U) inferInstance x y := by
    intro M U x y
    let XM := (SheafOfModules.toSheaf (ringCatSheaf RX) ⋙
      sheafCompose K (forget AddCommGrpCat.{u + 1})).obj ((nativeZariskiSheafLift X).obj M)
    let : AddGrpObj XM := moduleSheafAdditiveObject RX ((nativeZariskiSheafLift X).obj M)
    change (AddMonObj.add (X := XM)).hom.app (F.op.obj U) (x, y) =
      (AddMonObj.add (X := XM)).hom.app (F.op.obj U)
        ((Functor.LaxMonoidal.μ φZ.geometric.R XM XM).hom.app U (x, y))
    exact congrArg (fun p => (AddMonObj.add (X := XM)).hom.app (F.op.obj U) p)
      (hμ XM XM U x y).symm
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
    dsimp only [φZ, zariskiLiftedRingedToposMorphism]
    exact Equiv.apply_symm_apply _ _
  have hδ_spec := Classical.choose_spec (ringedDirectImage_precomposition F φZ.geometric rfl) RX
  have hring_app : ∀ (U : (AsSmall.{u + 1} S.Opens)ᵒᵖ) (r : (ringCatSheaf RS).obj.obj U),
      ((((RingedToposMorphism.ringedInverseDirectAdjunction φZ.geometric).homEquiv RS RX)
        φZ.structureMap).hom.app U r :
        ((F.sheafPushforwardContinuous CommRingCat.{u + 1} J K).obj RX).obj.obj U) =
        hring.hom.app U r := by
    intro U r
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hstruct) U) r
    have h2 := ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hδ_spec) U) (hring.hom.app U r)
    exact h1.trans h2
  have hsmul : ∀ (M : X.Modules) (U : (AsSmall.{u+1} S.Opens)ᵒᵖ)
      (r : (ringCatSheaf RS).obj.obj U)
      (x : (F1.obj M).val.obj U),
      ((r • x : (F1.obj M).val.obj U) : (F2.obj M).val.obj U) =
        @SMul.smul ((ringCatSheaf RS).obj.obj U)
          ((F2.obj M).val.obj U) inferInstance r x := by
    intro M U r x
    let XM := (SheafOfModules.toSheaf (ringCatSheaf RX) ⋙
      sheafCompose K (forget AddCommGrpCat.{u + 1})).obj ((nativeZariskiSheafLift X).obj M)
    let SR := (sheafCompose K (forget CommRingCat.{u + 1})).obj RX
    have hsmul_rhs := moduleDirectImage_smul_app φZ ((nativeZariskiSheafLift X).obj M) U r x
    refine Eq.trans ?_ hsmul_rhs.symm
    let s : ((ringedDirectImage φZ.geometric).obj RX).obj.obj U :=
      (RingCat.Hom.hom
        (((sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map
          (((RingedToposMorphism.ringedInverseDirectAdjunction φZ.geometric).homEquiv RS RX)
            φZ.structureMap)).hom.app U)) r
    have hs : (s : SR.obj.obj (F.op.obj U)) = hring.hom.app U r := hring_app U r
    change (moduleSheafScalarAction RX ((nativeZariskiSheafLift X).obj M)).hom.app (F.op.obj U)
        (hring.hom.app U r, x) =
      (moduleSheafScalarAction RX ((nativeZariskiSheafLift X).obj M)).hom.app (F.op.obj U)
        ((Functor.LaxMonoidal.μ φZ.geometric.R SR XM).hom.app U (s, x))
    rw [hμ SR XM U s x, hs]
  let appM (M : X.Modules) : F1.obj M ⟶ F2.obj M :=
    { val :=
        { app := fun U => ModuleCat.ofHom
            (X := (F1.obj M).val.obj U) (Y := (F2.obj M).val.obj U)
            { toFun := fun x => x
              map_add' := fun x y => hadd M U x y
              map_smul' := fun r x => hsmul M U r x }
          naturality := fun {U V} g => by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro x
            rfl } }
  refine ⟨{ app := appM, naturality := fun {M N} g => by
              apply SheafOfModules.hom_ext
              ext U x
              rfl }, fun M U s => HEq.rfl⟩

end HodgeAtoms.SchemeEtaleZariski
