module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api

@[expose] public noncomputable section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}} {M N : SheafOfModules.{w} O}

/-- Scalar pushforward commutes with restriction along `g : V ⟶ U`, by an isomorphism sending
the class `[p, 0]` at `s` to the class `[p, 0]` at the restriction of `s`. -/
@[blueprint "module_scalar_restriction_comparison"]
theorem moduleScalar_restriction_comparison (δ : M ⟶ N) {U V : C} (g : V ⟶ U)
    (s : O.obj.obj (op U)) :
    let pullback := QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g
    ∃ ρ : moduleScalar δ U s ⋙ pullback ≅ pullback ⋙ moduleScalar δ V (O.obj.map g.op s),
      ∀ (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over V)
        (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
        (ρ.hom.app x).toIso.hom.hom.hom.app (op W)
            (moduleScalarGen δ U s x ((Over.map g).obj W) p) =
          moduleScalarGen δ V (O.obj.map g.op s)
            (pullback.obj x) W p := by
  intro pullback
  classical
  let A := (SheafOfModules.toSheaf O).obj M
  let sV := O.obj.map g.op s
  let φ₀U := SheafOfModules.sliceSMul M U s
  let φ₀V := SheafOfModules.sliceSMul M V sV
  have hscalar₀ (W : Over V) :
      φ₀V.hom.app (op W) = φ₀U.hom.app (op ((Over.map g).obj W)) := by
    ext (m : M.val.obj (op W.left))
    change (O.obj.map W.hom.op sV) • m = (O.obj.map (W.hom ≫ g).op s) • m
    rw [op_comp, Functor.map_comp]
    rfl
  let grpU := (abelianSheafToGrpSheaf (J.over U)).map φ₀U
  let grpV := (abelianSheafToGrpSheaf (J.over V)).map φ₀V
  have hu (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :
      let P := (pullback.obj x).torsor
      let R := (pullback.obj ((moduleScalar δ U s).obj x)).torsor
      let u : P.sheaf ⟶ R.sheaf := (J.overMapPullback (Type w) g).map (x.torsor.toMap grpU)
      ∀ (W : (Over V)ᵒᵖ) (a : ((abelianSheafToGrpSheaf (J.over V)).obj (A.over V)).obj.obj W)
        (p : P.sheaf.obj.obj W),
        u.hom.app W (a • p) = grpV.hom.app W a • u.hom.app W p := by
    intro P R u W a p
    obtain ⟨m, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over V) W).surjective a
    change (x.torsor.toMap _).hom.app (op ((Over.map g).obj W.unop))
        (Torsor.pullbackGroupEquiv J A g W
          (abelianSheafToGrpSheafObjEquiv (A.over V) W m) •
          (show x.torsor.sheaf.obj.obj (op ((Over.map g).obj W.unop)) from p)) =
      Torsor.pullbackGroupEquiv J A g W
          (grpV.hom.app W (abelianSheafToGrpSheafObjEquiv (A.over V) W m)) •
        (x.torsor.toMap grpU).hom.app (op ((Over.map g).obj W.unop))
          (show x.torsor.sheaf.obj.obj (op ((Over.map g).obj W.unop)) from p)
    rw [Torsor.pullbackGroupEquiv_apply, Sheaf.Torsor.toMap_smul,
      abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv,
      Torsor.pullbackGroupEquiv_apply]
    erw [abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv φ₀U
      (op ((Over.map g).obj W.unop)) m]
    rw [← hscalar₀ W.unop]
    rfl
  let forward (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :
      ((moduleScalar δ V sV).obj (pullback.obj x)).torsor ⟶
        ((pullback.obj ((moduleScalar δ U s).obj x))).torsor :=
    Sheaf.Torsor.mapLift (R := ((pullback.obj ((moduleScalar δ U s).obj x)).torsor))
      ((J.overMapPullback (Type w) g).map (x.torsor.toMap grpU))
      (fun W a p => hu x W a p)
  let φ₁U := SheafOfModules.sliceSMul N U s
  let φ₁V := SheafOfModules.sliceSMul N V sV
  have hscalar₁ (W : Over V) :
      φ₁V.hom.app (op W) = φ₁U.hom.app (op ((Over.map g).obj W)) := by
    ext (m : N.val.obj (op W.left))
    change (O.obj.map W.hom.op sV) • m = (O.obj.map (W.hom ≫ g).op s) • m
    rw [op_comp, Functor.map_comp]
    rfl
  have hcompat (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
      (W : Over V)
      (p : ((moduleScalar δ V sV).obj (pullback.obj x)).torsor.sheaf.obj.obj (op W)) :
      (pullback.obj ((moduleScalar δ U s).obj x)).toB W
          ((forward x).hom.hom.app (op W) p) =
        ((moduleScalar δ V sV).obj (pullback.obj x)).toB W p := by
    let x' := pullback.obj x
    let fwd := forward x
    let tV := x'.torsor.toMap grpV
    let tU := x.torsor.toMap grpU
    have hfw : ∀ (Y : Over V) (p' : x'.torsor.sheaf.obj.obj (op Y)),
        fwd.hom.hom.app (op Y) (tV.hom.app (op Y) p') =
          tU.hom.app (op ((Over.map g).obj Y)) p' := by
      intro Y p'
      have hlift := Sheaf.Torsor.toMap_mapLift (P := (pullback.obj x).torsor)
        (φ := grpV) (R := (pullback.obj ((moduleScalar δ U s).obj x)).torsor)
        ((J.overMapPullback (Type w) g).map tU) (fun W a p => hu x W a p)
      exact congrArg (fun k => k.hom.app (op Y) p') hlift
    have hb : ∀ (Y : Over V) (p' : x'.torsor.sheaf.obj.obj (op Y)),
        (pullback.obj ((moduleScalar δ U s).obj x)).toB Y
            (tU.hom.app (op ((Over.map g).obj Y)) p') =
          φ₁V.hom.app (op Y) (x'.toB Y p') := by
      intro Y p'
      have h1 := (Classical.choose_spec (x.exists_unique_pushforward_toB φ₀U φ₁U
        (sliceSMul_comm δ U s) ((Over.map g).obj Y)
        (tU.hom.app (op ((Over.map g).obj Y)) p'))).1 (𝟙 _) p' 0 (by simp; rfl)
      simp only [op_id, CategoryTheory.Functor.map_id, map_zero, add_zero] at h1
      rw [← hscalar₁ Y] at h1
      refine Eq.trans (QuotientObject.pushforwardToB_def φ₀U φ₁U (sliceSMul_comm δ U s) x ((Over.map g).obj Y) _) h1
    refine Eq.trans ?_ (QuotientObject.pushforwardToB_def φ₀V φ₁V (sliceSMul_comm δ V sV) x' W p).symm
    refine (Classical.choose_spec (x'.exists_unique_pushforward_toB φ₀V φ₁V
      (sliceSMul_comm δ V sV) W p)).2 _ ?_
    intro Y h p' ν hq
    rw [(pullback.obj ((moduleScalar δ U s).obj x)).toB_natural h
      ((forward x).hom.hom.app (op W) p)]
    have hn := NatTrans.naturality_apply (forward x).hom.hom h.op p
    erw [← hn, hq, (forward x).map_smul,
      (pullback.obj ((moduleScalar δ U s).obj x)).equivariant Y ν, hfw, hb, add_comm]
  have hsend (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
      (W : Over V) (p : (pullback.obj x).torsor.sheaf.obj.obj (op W)) :
      (forward x).hom.hom.app (op W)
          (((pullback.obj x).torsor.toMap grpV).hom.app (op W) p) =
        (x.torsor.toMap grpU).hom.app (op ((Over.map g).obj W)) p := by
    have hlift := Sheaf.Torsor.toMap_mapLift (P := (pullback.obj x).torsor) (φ := grpV)
      (R := (pullback.obj ((moduleScalar δ U s).obj x)).torsor)
      ((J.overMapPullback (Type w) g).map (x.torsor.toMap grpU)) (fun W a q => hu x W a q)
    exact congrArg (fun k => k.hom.app (op W) p) hlift
  let compHom (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :
      pullback.obj ((moduleScalar δ U s).obj x) ⟶ (moduleScalar δ V sV).obj (pullback.obj x) :=
    let fwd := forward x
    { toIso := (asIso fwd).symm
      compatible := fun W p => by
        have happ : fwd.hom.hom.app (op W)
            (((asIso fwd).symm).hom.hom.hom.app (op W) p) = p :=
          congrArg (fun k => k.hom.hom.app (op W) p) (asIso fwd).inv_hom_id
        have h := hcompat x W (((asIso fwd).symm).hom.hom.hom.app (op W) p)
        rw [happ] at h
        exact h.symm }
  have hcarrier {a b : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U}
      (u : a ⟶ b) (Y : (Over V)ᵒᵖ)
      (p : a.torsor.sheaf.obj.obj (op ((Over.map g).obj Y.unop))) :
      (pullback.map ((moduleScalar δ U s).map u)).toIso.hom.hom.hom.app Y
          ((a.torsor.toMap grpU).hom.app (op ((Over.map g).obj Y.unop)) p) =
        (b.torsor.toMap grpU).hom.app (op ((Over.map g).obj Y.unop))
          (u.toIso.hom.hom.hom.app (op ((Over.map g).obj Y.unop)) p) := by
    change ((moduleScalar δ U s).map u).toIso.hom.hom.hom.app
        (op ((Over.map g).obj Y.unop))
        ((a.torsor.toMap grpU).hom.app (op ((Over.map g).obj Y.unop)) p) = _
    exact congrArg (fun k => k.hom.app (op ((Over.map g).obj Y.unop)) p)
      (Sheaf.Torsor.toMap_mapLift _ _ :
        a.torsor.toMap grpU ≫ ((moduleScalar δ U s).map u).toIso.hom.hom = _)
  have hcarrierV {a b : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) V}
      (u : a ⟶ b) (Y : (Over V)ᵒᵖ) (p : a.torsor.sheaf.obj.obj Y) :
      ((moduleScalar δ V sV).map u).toIso.hom.hom.hom.app Y
          ((a.torsor.toMap grpV).hom.app Y p) =
        (b.torsor.toMap grpV).hom.app Y (u.toIso.hom.hom.hom.app Y p) :=
    congrArg (fun k => k.hom.app Y p)
      (Sheaf.Torsor.toMap_mapLift _ _ :
        a.torsor.toMap grpV ≫ ((moduleScalar δ V sV).map u).toIso.hom.hom = _)
  have hpull {a b : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U}
      (u : a ⟶ b) (Y : (Over V)ᵒᵖ)
      (p : a.torsor.sheaf.obj.obj (op ((Over.map g).obj Y.unop))) :
      (pullback.map u).toIso.hom.hom.hom.app Y p =
        u.toIso.hom.hom.hom.app (op ((Over.map g).obj Y.unop)) p := rfl
  have hsquare (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
      (f : x ⟶ y) :
      forward x ≫ (pullback.map ((moduleScalar δ U s).map f)).toIso.hom =
        ((moduleScalar δ V sV).map (pullback.map f)).toIso.hom ≫ forward y := by
    apply Sheaf.Torsor.map_hom_ext
    ext W p
    change (forward x ≫ (pullback.map ((moduleScalar δ U s).map f)).toIso.hom).hom.hom.app W
        (((pullback.obj x).torsor.toMap grpV).hom.app W p) =
      (((moduleScalar δ V sV).map (pullback.map f)).toIso.hom ≫ forward y).hom.hom.app W
        (((pullback.obj x).torsor.toMap grpV).hom.app W p)
    rw [Sheaf.Torsor.comp_hom, Sheaf.Torsor.comp_hom]
    change (pullback.map ((moduleScalar δ U s).map f)).toIso.hom.hom.hom.app W
        ((forward x).hom.hom.app W
          (((pullback.obj x).torsor.toMap grpV).hom.app W p)) =
      (forward y).hom.hom.app W
        (((moduleScalar δ V sV).map (pullback.map f)).toIso.hom.hom.hom.app W
          (((pullback.obj x).torsor.toMap grpV).hom.app W p))
    rw [hsend x W.unop p]
    rw [hcarrier f W p]
    rw [← hsend y W.unop (f.toIso.hom.hom.hom.app (op ((Over.map g).obj W.unop)) p)]
    rw [← hpull f W p]
    rw [← hcarrierV (pullback.map f) W p]
  refine ⟨NatIso.ofComponents (fun x => asIso (compHom x)) (fun {x y} f => by
    apply QuotientIso.ext
    apply Iso.ext
    apply Sheaf.Torsor.hom_ext
    apply (cancel_epi (forward x).hom).1
    change (forward x).hom ≫
        ((pullback.map ((moduleScalar δ U s).map f)).toIso.hom.hom ≫
          (compHom y).toIso.hom.hom) =
      (forward x).hom ≫
        ((compHom x).toIso.hom.hom ≫
          ((moduleScalar δ V sV).map (pullback.map f)).toIso.hom.hom)
    have hx : (forward x).hom ≫ (compHom x).toIso.hom.hom = 𝟙 _ :=
      congrArg Sheaf.Torsor.Hom.hom (asIso (forward x)).hom_inv_id
    have hy : (compHom y).toIso.hom.hom ≫ (forward y).hom = 𝟙 _ :=
      congrArg Sheaf.Torsor.Hom.hom (asIso (forward y)).inv_hom_id
    conv_rhs => rw [← Category.assoc, hx, Category.id_comp]
    apply (cancel_mono (forward y).hom).1
    rw [Category.assoc, Category.assoc, hy, Category.comp_id]
    exact congrArg Sheaf.Torsor.Hom.hom (hsquare x y f)), ?_⟩
  intro x W p
  unfold moduleScalarGen
  have hfi : ((asIso (forward x)).symm).hom.hom.hom.app (op W)
      ((forward x).hom.hom.app (op W)
        (((pullback.obj x).torsor.toMap grpV).hom.app (op W) p)) =
      ((pullback.obj x).torsor.toMap grpV).hom.app (op W) p :=
    congrArg (fun k => k.hom.hom.app (op W)
      (((pullback.obj x).torsor.toMap grpV).hom.app (op W) p)) (asIso (forward x)).hom_inv_id
  rw [hsend x W p] at hfi
  exact hfi

end HodgeAtoms.Stack
