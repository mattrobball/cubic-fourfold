module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity_sum_part.pushforward_tensor_map_generator_action
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api

@[expose] public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

@[blueprint "def.stack_layer.users.normal_cone.local_additivity.sum_part"]
theorem QuotientObject.pushforward_local_additive_sum_part
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d : A ⟶ B} {d' : A' ⟶ B'} (U : C)
    (φ₀ ψ₀ : A.over U ⟶ A'.over U) (φ₁ ψ₁ : B.over U ⟶ B'.over U)
    (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (comm' : ((J.overPullback AddCommGrpCat U).map d) ≫ ψ₁ =
      ψ₀ ≫ ((J.overPullback AddCommGrpCat U).map d')) :
    let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
    let S := Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))
    let μ := Classical.choose (Classical.choose_spec (Classical.choose_spec
      (abelianQuotientStack_picardStructure J A B d)))
    let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
    let S' := Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure J A' B' d'))
    let μ' := Classical.choose (Classical.choose_spec (Classical.choose_spec
      (abelianQuotientStack_picardStructure J A' B' d')))
    letI := M U; letI := M' U; letI := S U; letI := S' U
    (∃ e : QuotientObject.pushforward (φ₀ + ψ₀) (φ₁ + ψ₁)
          (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm']) ≅
        (QuotientObject.pushforward φ₀ φ₁ comm).prod'
          (QuotientObject.pushforward ψ₀ ψ₁ comm') ⋙
          tensor (sliceQuotientObjects J A' B' d' U),
      ∀ (x : sliceQuotientObjects J A B d U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
        (ν ν' : (A'.over U).obj.obj (op W)),
        (e.inv.app x).toIso.hom.hom.hom.app (op W)
            (μ' U _ _ W
              (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν) •
                (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
              (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν') •
                (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W) p)) =
          abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd (ν + ν')) •
            (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))).hom.app (op W)
              p) := by
  classical
  let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
  let S' := Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))
  let μ' := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (abelianQuotientStack_picardStructure J A' B' d')))
  letI := M' U
  letI := S' U
  have hcomm : ((J.overPullback AddCommGrpCat U).map d) ≫ (φ₁ + ψ₁) =
      (φ₀ + ψ₀) ≫ ((J.overPullback AddCommGrpCat U).map d') := by
    rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm']
  let F := QuotientObject.pushforward (φ₀ + ψ₀) (φ₁ + ψ₁) hcomm
  let G := (QuotientObject.pushforward φ₀ φ₁ comm).prod'
    (QuotientObject.pushforward ψ₀ ψ₁ comm') ⋙ tensor (sliceQuotientObjects J A' B' d' U)
  let componentData : ∀ x, {e : F.obj x ≅ G.obj x //
      ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
        e.hom.toIso.hom.hom.hom.app (op W)
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))).hom.app
            (op W) p) =
          μ' U ((QuotientObject.pushforward φ₀ φ₁ comm).obj x)
            ((QuotientObject.pushforward ψ₀ ψ₁ comm').obj x) W
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W) p)} := fun x => by
    let xφ := (QuotientObject.pushforward φ₀ φ₁ comm).obj x
    let xψ := (QuotientObject.pushforward ψ₀ ψ₁ comm').obj x
    let y := xφ ⊗ xψ
    have hμData := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (abelianQuotientStack_picardStructure J A' B' d')))).1 U
    have hμNat := hμData.1
    have hμSmul := hμData.2.1
    let qφ := x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)
    let qψ := x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)
    let qsum := x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))
    let u : x.torsor.sheaf ⟶ y.torsor.sheaf := ObjectProperty.homMk
      { app := fun W => ↾fun p => μ' U xφ xψ W.unop (qφ.hom.app W p) (qψ.hom.app W p)
        naturality := by
          intro W W' f
          ext p
          calc
            μ' U xφ xψ W'.unop
                (qφ.hom.app W' (x.torsor.sheaf.obj.map f p))
                (qψ.hom.app W' (x.torsor.sheaf.obj.map f p)) =
              μ' U xφ xψ W'.unop
                (xφ.torsor.sheaf.obj.map f (qφ.hom.app W p))
                (xψ.torsor.sheaf.obj.map f (qψ.hom.app W p)) := by
                  rw [NatTrans.naturality_apply qφ.hom f p,
                    NatTrans.naturality_apply qψ.hom f p]
                  rfl
            _ = y.torsor.sheaf.obj.map f
                (μ' U xφ xψ W.unop (qφ.hom.app W p) (qψ.hom.app W p)) :=
                  (hμNat xφ xψ f.unop _ _).symm }
    have huEq : ∀ (W : (Over U)ᵒᵖ)
        (g : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj W)
        (p : x.torsor.sheaf.obj.obj W),
        u.hom.app W (g • p) =
          ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀)).hom.app W g • u.hom.app W p := by
      intro W g p
      obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) W).surjective g
      let eA := abelianSheafToGrpSheafObjEquiv (A.over U) W
      let eA' := abelianSheafToGrpSheafObjEquiv (A'.over U) W
      have hφ : ((abelianSheafToGrpSheaf (J.over U)).map φ₀).hom.app W (eA a) =
          eA' (Multiplicative.ofAdd (φ₀.hom.app W a.toAdd)) := by
        rw [abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv]
      have hψ : ((abelianSheafToGrpSheaf (J.over U)).map ψ₀).hom.app W (eA a) =
          eA' (Multiplicative.ofAdd (ψ₀.hom.app W a.toAdd)) := by
        rw [abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv]
      have hsum : ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀)).hom.app W (eA a) =
          eA' (Multiplicative.ofAdd (φ₀.hom.app W a.toAdd + ψ₀.hom.app W a.toAdd)) := by
        rw [abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv]
        congr 1
      have hadd : eA' (Multiplicative.ofAdd (φ₀.hom.app W a.toAdd + ψ₀.hom.app W a.toAdd)) =
          eA' (Multiplicative.ofAdd (φ₀.hom.app W a.toAdd)) *
            eA' (Multiplicative.ofAdd (ψ₀.hom.app W a.toAdd)) := by
        simp only [ofAdd_add, map_mul]
      change μ' U xφ xψ W.unop
          (qφ.hom.app W (eA a • p)) (qψ.hom.app W (eA a • p)) =
        ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀)).hom.app W (eA a) •
          μ' U xφ xψ W.unop (qφ.hom.app W p) (qψ.hom.app W p)
      rw [Sheaf.Torsor.toMap_smul, Sheaf.Torsor.toMap_smul, hφ, hψ]
      calc
        μ' U xφ xψ W.unop
            (eA' (Multiplicative.ofAdd (φ₀.hom.app W a.toAdd)) • qφ.hom.app W p)
            (eA' (Multiplicative.ofAdd (ψ₀.hom.app W a.toAdd)) • qψ.hom.app W p) =
          eA' (Multiplicative.ofAdd (φ₀.hom.app W a.toAdd)) •
            (eA' (Multiplicative.ofAdd (ψ₀.hom.app W a.toAdd)) •
              μ' U xφ xψ W.unop (qφ.hom.app W p) (qψ.hom.app W p)) := by
                have h1 := hμSmul xφ xψ W.unop (φ₀.hom.app W a.toAdd)
                  (qφ.hom.app W p)
                  (eA' (Multiplicative.ofAdd (ψ₀.hom.app W a.toAdd)) • qψ.hom.app W p)
                have h2 := hμSmul xφ xψ W.unop (ψ₀.hom.app W a.toAdd)
                  (qφ.hom.app W p) (qψ.hom.app W p)
                exact h1.1.trans (congrArg
                  (eA' (Multiplicative.ofAdd (φ₀.hom.app W a.toAdd)) • ·) h2.2)
        _ = (eA' (Multiplicative.ofAdd (φ₀.hom.app W a.toAdd)) *
            eA' (Multiplicative.ofAdd (ψ₀.hom.app W a.toAdd))) •
              μ' U xφ xψ W.unop (qφ.hom.app W p) (qψ.hom.app W p) := by
                rw [mul_smul]
        _ = ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀)).hom.app W (eA a) •
              μ' U xφ xψ W.unop (qφ.hom.app W p) (qψ.hom.app W p) := by
                exact congrArg (fun z => z • μ' U xφ xψ W.unop
                  (qφ.hom.app W p) (qψ.hom.app W p)) (hadd.symm.trans hsum.symm)
    let f : (F.obj x).torsor ⟶ (G.obj x).torsor := x.torsor.mapLift u huEq
    have hfgen : ∀ (W : (Over U)ᵒᵖ) (p : x.torsor.sheaf.obj.obj W),
        f.hom.hom.app W (qsum.hom.app W p) =
          μ' U xφ xψ W.unop (qφ.hom.app W p) (qψ.hom.app W p) := by
      intro W p
      calc
        f.hom.hom.app W (qsum.hom.app W p) = u.hom.app W p := by
          exact congrArg (fun k => k.hom.app W p) (Sheaf.Torsor.toMap_mapLift u huEq)
        _ = μ' U xφ xψ W.unop (qφ.hom.app W p) (qψ.hom.app W p) := rfl
    let q : F.obj x ⟶ G.obj x := by
      refine ⟨@asIso _ _ _ _ f (IsGroupoid.all_isIso _), ?_⟩
      intro W s
      let hsource := x.exists_unique_pushforward_toB
        (φ₀ + ψ₀) (φ₁ + ψ₁) hcomm W s
      have huniq := (Classical.choose_spec hsource).2
      have htarget : ∀ {V : Over U} (g : V ⟶ W)
          (p : x.torsor.sheaf.obj.obj (op V)) (ν : (A'.over U).obj.obj (op V)),
          (F.obj x).torsor.sheaf.obj.map g.op s =
              abelianSheafToGrpSheafObjEquiv (A'.over U) (op V) (Multiplicative.ofAdd ν) •
                (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))).hom.app
                  (op V) p →
            (B'.over U).obj.map g.op ((G.obj x).toB W (f.hom.hom.app (op W) s)) =
              (φ₁ + ψ₁).hom.app (op V) (x.toB V p) +
                (((J.overPullback AddCommGrpCat U).map d').hom.app (op V)) ν := by
        intro V g p ν h
        have hφB : xφ.toB V (qφ.hom.app (op V) p) = φ₁.hom.app (op V) (x.toB V p) := by
          change x.pushforwardToB φ₀ φ₁ comm V (qφ.hom.app (op V) p) = _
          let e := x.exists_unique_pushforward_toB φ₀ φ₁ comm V (qφ.hom.app (op V) p)
          have hh := (Classical.choose_spec e).1 (𝟙 V) p 0 (by simp [qφ])
          have hmap : (B'.over U).obj.map (𝟙 V).op (Classical.choose e) = Classical.choose e := by
            simpa only [← op_id] using (B'.over U).obj.map_id_apply (op V) (Classical.choose e)
          rw [hmap] at hh
          rw [QuotientObject.pushforwardToB_def]
          simpa using hh
        have hψB : xψ.toB V (qψ.hom.app (op V) p) = ψ₁.hom.app (op V) (x.toB V p) := by
          change x.pushforwardToB ψ₀ ψ₁ comm' V (qψ.hom.app (op V) p) = _
          let e := x.exists_unique_pushforward_toB ψ₀ ψ₁ comm' V (qψ.hom.app (op V) p)
          have hh := (Classical.choose_spec e).1 (𝟙 V) p 0 (by simp [qψ])
          have hmap : (B'.over U).obj.map (𝟙 V).op (Classical.choose e) = Classical.choose e := by
            simpa only [← op_id] using (B'.over U).obj.map_id_apply (op V) (Classical.choose e)
          rw [hmap] at hh
          rw [QuotientObject.pushforwardToB_def]
          simpa using hh
        have hμB := hμData.2.2.1 xφ xψ V (qφ.hom.app (op V) p) (qψ.hom.app (op V) p)
        have hfgenV := hfgen (op V) p
        calc
          (B'.over U).obj.map g.op ((G.obj x).toB W (f.hom.hom.app (op W) s)) =
              (G.obj x).toB V
                ((G.obj x).torsor.sheaf.obj.map g.op (f.hom.hom.app (op W) s)) := by
            simpa using (G.obj x).toB_natural (X := V) (Y := W) g
              (f.hom.hom.app (op W) s)
          _ = (G.obj x).toB V
                (f.hom.hom.app (op V) ((F.obj x).torsor.sheaf.obj.map g.op s)) := by
            rw [NatTrans.naturality_apply f.hom.hom g.op s]
          _ = (G.obj x).toB V (f.hom.hom.app (op V)
                (abelianSheafToGrpSheafObjEquiv (A'.over U) (op V)
                  (Multiplicative.ofAdd ν) •
                  (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                    (φ₀ + ψ₀))).hom.app (op V) p)) := by rw [h]
          _ = (G.obj x).toB V
                (abelianSheafToGrpSheafObjEquiv (A'.over U) (op V)
                  (Multiplicative.ofAdd ν) •
                  μ' U xφ xψ V (qφ.hom.app (op V) p) (qψ.hom.app (op V) p)) := by
            exact congrArg ((G.obj x).toB V)
              ((f.map_smul (op V)
                (abelianSheafToGrpSheafObjEquiv (A'.over U) (op V)
                  (Multiplicative.ofAdd ν))
                ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                  (φ₀ + ψ₀))).hom.app (op V) p)).trans
                (congrArg
                  (abelianSheafToGrpSheafObjEquiv (A'.over U) (op V)
                    (Multiplicative.ofAdd ν) • ·) hfgenV))
          _ = (((J.overPullback AddCommGrpCat U).map d').hom.app (op V) ν) +
                (xφ.toB V (qφ.hom.app (op V) p) + xψ.toB V (qψ.hom.app (op V) p)) := by
            have hμB' : (G.obj x).toB V
                (μ' U xφ xψ V (qφ.hom.app (op V) p) (qψ.hom.app (op V) p)) =
                xφ.toB V (qφ.hom.app (op V) p) + xψ.toB V (qψ.hom.app (op V) p) := by
              simpa [G] using hμB
            rw [(G.obj x).equivariant V ν, hμB']
          _ = (φ₁ + ψ₁).hom.app (op V) (x.toB V p) +
                (((J.overPullback AddCommGrpCat U).map d').hom.app (op V)) ν := by
            rw [hφB, hψB]
            rw [Sheaf.Hom.add_app, AddCommGrpCat.hom_add_apply]
            abel
      change (G.obj x).toB W (f.hom.hom.app (op W) s) = x.pushforwardToB (φ₀ + ψ₀) (φ₁ + ψ₁) hcomm W s
      have hdef : x.pushforwardToB (φ₀ + ψ₀) (φ₁ + ψ₁) hcomm W s = Classical.choose hsource :=
        QuotientObject.pushforwardToB_def _ _ _ _ _ _
      rw [hdef]
      exact huniq _ (by
        intro V g p ν h
        exact htarget (V := V) g p ν h)
    let qInv : G.obj x ⟶ F.obj x :=
      { toIso := q.toIso.symm
        compatible := fun W s => by
          change (F.obj x).toB W (q.toIso.inv.hom.hom.app (op W) s) = (G.obj x).toB W s
          have hi : q.toIso.hom.hom.hom.app (op W)
              (q.toIso.inv.hom.hom.app (op W) s) = s :=
            congrArg (fun k => k.hom.hom.app (op W) s) q.toIso.inv_hom_id
          calc
            (F.obj x).toB W (q.toIso.inv.hom.hom.app (op W) s) =
                (G.obj x).toB W
                  (q.toIso.hom.hom.hom.app (op W)
                    (q.toIso.inv.hom.hom.app (op W) s)) :=
              (q.compatible W (q.toIso.inv.hom.hom.app (op W) s)).symm
            _ = (G.obj x).toB W s := congrArg ((G.obj x).toB W) hi }
    let e : F.obj x ≅ G.obj x :=
      { hom := q
        inv := qInv
        hom_inv_id := QuotientIso.ext q.toIso.self_symm_id
        inv_hom_id := QuotientIso.ext q.toIso.symm_self_id }
    exact ⟨e, fun W p => hfgen (op W) p⟩
  let component : ∀ x, F.obj x ≅ G.obj x := fun x => (componentData x).1
  let e := NatIso.ofComponents component (by
    intro x y α
    apply QuotientIso.ext
    apply Iso.ext
    apply Sheaf.Torsor.map_hom_ext
    let φgrp := (abelianSheafToGrpSheaf (J.over U)).map φ₀
    let ψgrp := (abelianSheafToGrpSheaf (J.over U)).map ψ₀
    let sumgrp := (abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀)
    let xφ := (QuotientObject.pushforward φ₀ φ₁ comm).obj x
    let yφ := (QuotientObject.pushforward φ₀ φ₁ comm).obj y
    let xψ := (QuotientObject.pushforward ψ₀ ψ₁ comm').obj x
    let yψ := (QuotientObject.pushforward ψ₀ ψ₁ comm').obj y
    let hφ := (QuotientObject.pushforward φ₀ φ₁ comm).map α
    let hψ := (QuotientObject.pushforward ψ₀ ψ₁ comm').map α
    let qsumX := x.torsor.toMap sumgrp
    let qsumY := y.torsor.toMap sumgrp
    let qφX := x.torsor.toMap φgrp
    let qφY := y.torsor.toMap φgrp
    let qψX := x.torsor.toMap ψgrp
    let qψY := y.torsor.toMap ψgrp
    ext X p
    let tensorGenX := μ' U xφ xψ X.unop (qφX.hom.app X p) (qψX.hom.app X p)
    change (component y).hom.toIso.hom.hom.hom.app X
          ((F.map α).toIso.hom.hom.hom.app X (qsumX.hom.app X p)) =
        (G.map α).toIso.hom.hom.hom.app X
          ((component x).hom.toIso.hom.hom.hom.app X (qsumX.hom.app X p))
    have hsum : (F.map α).toIso.hom.hom.hom.app X (qsumX.hom.app X p) =
        qsumY.hom.app X (α.toIso.hom.hom.hom.app X p) := by
      change (α.pushforwardCarrierMap (φ₀ + ψ₀)).hom.hom.app X (qsumX.hom.app X p) = _
      exact congrArg (fun k => k.hom.app X p)
        (Sheaf.Torsor.toMap_mapLift _ _ :
          x.torsor.toMap sumgrp ≫ (α.pushforwardCarrierMap (φ₀ + ψ₀)).hom =
            α.toIso.hom.hom ≫ qsumY)
    have hφgen : hφ.toIso.hom.hom.hom.app X (qφX.hom.app X p) =
        qφY.hom.app X (α.toIso.hom.hom.hom.app X p) := by
      change (α.pushforwardCarrierMap φ₀).hom.hom.app X (qφX.hom.app X p) = _
      exact congrArg (fun k => k.hom.app X p)
        (Sheaf.Torsor.toMap_mapLift _ _ :
          x.torsor.toMap φgrp ≫ (α.pushforwardCarrierMap φ₀).hom =
            α.toIso.hom.hom ≫ qφY)
    have hψgen : hψ.toIso.hom.hom.hom.app X (qψX.hom.app X p) =
        qψY.hom.app X (α.toIso.hom.hom.hom.app X p) := by
      change (α.pushforwardCarrierMap ψ₀).hom.hom.app X (qψX.hom.app X p) = _
      exact congrArg (fun k => k.hom.app X p)
        (Sheaf.Torsor.toMap_mapLift _ _ :
          x.torsor.toMap ψgrp ≫ (α.pushforwardCarrierMap ψ₀).hom =
            α.toIso.hom.hom ≫ qψY)
    have hTensor : (G.map α).toIso.hom.hom.hom.app X tensorGenX =
        μ' U yφ yψ X.unop (hφ.toIso.hom.hom.hom.app X (qφX.hom.app X p))
          (hψ.toIso.hom.hom.hom.app X (qψX.hom.app X p)) := by
      exact QuotientObject.pushforward_tensor_map_generator_action
        U φ₀ ψ₀ φ₁ ψ₁ comm comm' x y α X.unop p
    have hφgenInv := Eq.symm hφgen
    have hψgenInv := Eq.symm hψgen
    rw [hsum]
    rw [(componentData y).2 X.unop (α.toIso.hom.hom.hom.app X p)]
    rw [(componentData x).2 X.unop p]
    rw [hφgenInv]
    rw [hψgenInv]
    rw [hTensor]
  )
  refine ⟨e, fun x W p ν ν' => ?_⟩
  let xφ := (QuotientObject.pushforward φ₀ φ₁ comm).obj x
  let xψ := (QuotientObject.pushforward ψ₀ ψ₁ comm').obj x
  let qφ := x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)
  let qψ := x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)
  let qsum := x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ + ψ₀))
  let eA := abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
  let θ := eA (Multiplicative.ofAdd (ν + ν'))
  let f := (component x).hom
  have hμData := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (abelianQuotientStack_picardStructure J A' B' d')))).1 U
  have hμSmul := hμData.2.1
  have hinput : μ' U xφ xψ W (eA (Multiplicative.ofAdd ν) • qφ.hom.app (op W) p)
        (eA (Multiplicative.ofAdd ν') • qψ.hom.app (op W) p) =
      θ • μ' U xφ xψ W (qφ.hom.app (op W) p) (qψ.hom.app (op W) p) := by
    have h1 := hμSmul xφ xψ W ν (qφ.hom.app (op W) p)
      (eA (Multiplicative.ofAdd ν') • qψ.hom.app (op W) p)
    have h2 := hμSmul xφ xψ W ν' (qφ.hom.app (op W) p) (qψ.hom.app (op W) p)
    have hcoeff : eA (Multiplicative.ofAdd ν) * eA (Multiplicative.ofAdd ν') = θ := by
      rw [← map_mul]
      congr 1
    calc
      _ = eA (Multiplicative.ofAdd ν) •
          (eA (Multiplicative.ofAdd ν') • μ' U xφ xψ W
            (qφ.hom.app (op W) p) (qψ.hom.app (op W) p)) :=
            h1.1.trans (congrArg (eA (Multiplicative.ofAdd ν) • ·) h2.2)
      _ = (eA (Multiplicative.ofAdd ν) * eA (Multiplicative.ofAdd ν')) •
          μ' U xφ xψ W (qφ.hom.app (op W) p) (qψ.hom.app (op W) p) := by rw [mul_smul]
      _ = θ • μ' U xφ xψ W (qφ.hom.app (op W) p) (qψ.hom.app (op W) p) :=
            congrArg (fun z => z • μ' U xφ xψ W (qφ.hom.app (op W) p)
              (qψ.hom.app (op W) p)) hcoeff
  have hgen : f.toIso.hom.hom.hom.app (op W) (qsum.hom.app (op W) p) =
      μ' U xφ xψ W (qφ.hom.app (op W) p) (qψ.hom.app (op W) p) := by
    simpa [f, component] using (componentData x).2 W p
  have hcancel : f.toIso.inv.hom.hom.app (op W)
      (f.toIso.hom.hom.hom.app (op W) (qsum.hom.app (op W) p)) = qsum.hom.app (op W) p :=
    congrArg (fun k => k.hom.hom.app (op W) (qsum.hom.app (op W) p)) f.toIso.hom_inv_id
  have hinvsmul := f.toIso.inv.map_smul (op W) θ
    (f.toIso.hom.hom.hom.app (op W) (qsum.hom.app (op W) p))
  change f.toIso.inv.hom.hom.app (op W)
      (μ' U xφ xψ W (eA (Multiplicative.ofAdd ν) • qφ.hom.app (op W) p)
        (eA (Multiplicative.ofAdd ν') • qψ.hom.app (op W) p)) =
    θ • qsum.hom.app (op W) p
  rw [hinput, ← hgen]
  exact hinvsmul.trans (congrArg (fun z => θ • z) hcancel)

end HodgeAtoms.Stack
