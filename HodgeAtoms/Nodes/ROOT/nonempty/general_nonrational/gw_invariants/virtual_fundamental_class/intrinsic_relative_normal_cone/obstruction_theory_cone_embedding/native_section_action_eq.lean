module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwines

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.action_domain_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_action_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Limits TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


open Pseudofunctor.CoGrothendieck (map mapCompIso)
open HodgeAtoms.Cones
set_option quotPrecheck false

local notation "fibre(" Z ", " T ")" => (Z).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "pullScalar(" A ", " q ", " p ", " f ", " c ", " x ")" =>
  scalarActionPullbackAt q p (A).action f c ((A).restrictSection f c) x

set_option cleanup.letToHave false in
theorem nativeLift_sectionActionEquation {Base : Scheme.{0}}
    {Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom Y (schemeStack Base)}
    {X : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (bc : Y.toSchPseudofunctor.CoGrothendieck ⥤ X.CoGrothendieck) [bc.IsEquivalence]
    {N V : StackInGroupoids.{0}}
    {πN : StackInGroupoids.Hom N Y}
    {πV : StackInGroupoids.Hom V Y}
    (A : Cones.PointedContractingA1Action Y N πN p)
    (B : Cones.PointedContractingA1Action Y V πV p) :
    let R : Sheaf J CommRingCat.{1} := ⟨_, hR⟩
    ∀ {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1,2}}
      (a : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck)
      (b : V.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Q).CoGrothendieck)
      (LP : StructureSheafLinearPicardStack J R P)
      (LQ : StructureSheafLinearPicardStack J R Q),
      ∀ (ca : IntrinsicConeActionComparisonMaps A LP bc a),
      ∀ (cb : IntrinsicConeActionComparisonMaps B LQ bc b),
      ∀ (M : PicardStackMorphism P Q
        (fun z => LP.monoidal z.as.unop) (fun z => LQ.monoidal z.as.unop)
        (fun z => LP.symmetric z.as.unop) (fun z => LQ.symmetric z.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f)),
      ∀ K : PicardStackScalarCompatibility LP LQ M,
      ∀ φ : N.toSchPseudofunctor ⟶ V.toSchPseudofunctor,
      ∀ τ : Pseudofunctor.CoGrothendieck.map φ ⋙ b.functor ≅
        a.functor ⋙ Pseudofunctor.CoGrothendieck.map (totalStackMorphism M.toStrongTrans),
  ∀ σ : φ ≫ πV ≅ πN,
  let f := map (totalStackMorphism M.toStrongTrans)
  let g := HodgeAtoms.actionDomainMapOfOver (πX := p) φ σ
  let r := (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj
  let d := map (scalarDomainMorphism (R := r) M.toStrongTrans)
  ∀ δ : ca.domain.functor ⋙ d ≅ map g ⋙ cb.domain.functor,
  let β := (mapCompIso (nativeScalarAction LP) (totalStackMorphism M.toStrongTrans)).symm ≪≫
    coGrothendieckMapIso (totalStackEquivariance LP LQ M K) ≪≫
    mapCompIso (scalarDomainMorphism (R := r) M.toStrongTrans) (nativeScalarAction LQ)
  ∀ θ : map (A.action ≫ φ) ⋙ b.functor ≅ map (g ≫ B.action) ⋙ b.functor,
  θ = (
    Functor.isoWhiskerRight (mapCompIso A.action φ) b.functor ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (map A.action) τ ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ca.action f ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft ca.domain.functor β ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight δ (map (nativeScalarAction LQ)) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (map g) cb.action.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (mapCompIso g B.action).symm b.functor) →
  ∀ γ : A.action ≫ φ ≅ g ≫ B.action,
    (∀ x, b.functor.map (totalModificationComponent γ x).hom = θ.hom.app x) →
  ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : fibre(N, T)),
  let x := (Pseudofunctor.CoGrothendieck.ι (actionDomain Y N πN p) T).obj
    ((scalarSectionOnTest πN p T s).obj z)
  let y := (Pseudofunctor.CoGrothendieck.ι (actionDomain Y V πV p) T).obj
    ((scalarSectionOnTest πV p T s).obj (atTest(φ, T).obj z))
  ∀ k : (map g).obj x ≅ y,
  ∀ m : A.m T s ⋙ atTest(φ, T) ≅ atTest(φ, T) ⋙ B.m T s,
  let i := Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor T
  let j := Pseudofunctor.CoGrothendieck.ι V.toSchPseudofunctor T
  j.map (m.hom.app z) = (totalModificationComponent γ x).hom ≫ (map B.action).map k.hom →
  let u := intrinsicConeActionCompareAt ca T s z
  let v := intrinsicConeActionCompareAt cb T s (atTest(φ, T).obj z)
  ∀ e : d.obj u.point ≅ v.point,
    HEq e (δ.app x ≪≫ cb.domain.functor.mapIso k) →
    b.functor.map (j.map (m.hom.app z)) ≫ v.action.hom =
    τ.hom.app (i.obj ((A.m T s).obj z)) ≫ f.map u.action.hom ≫
      (coGrothendieckMapIso (totalStackEquivariance LP LQ M K)).hom.app u.point ≫
      (map (nativeScalarAction LQ)).map e.hom := by
  refine fun {P Q} a b LP LQ ca cb M K φ τ σ δ θ hθ γ hγ T s z k m hmk => ?_
  have past := nativeLift_pastingComponent (C := Over Base) A.action φ
    (HodgeAtoms.actionDomainMapOfOver (πX := p) φ σ) B.action
    (nativeScalarAction LP)
    (totalStackMorphism M.toStrongTrans)
    (scalarDomainMorphism
      (R := (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)
      M.toStrongTrans)
    (nativeScalarAction LQ) ca.domain.functor a.functor cb.domain.functor b.functor
    ca.action cb.action τ δ (coGrothendieckMapIso (totalStackEquivariance LP LQ M K))
  have h₁ := past θ hθ γ hγ
  rw [intrinsicConeActionCompareAt_eq ca T s z,
    intrinsicConeActionCompareAt_eq cb T s (atTest(φ, T).obj z)]
  intro u v e he
  have hτ : (map A.action).obj
        ((Pseudofunctor.CoGrothendieck.ι (actionDomain Y N πN p) T).obj
          ((scalarSectionOnTest πN p T s).obj z)) =
      (Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor T).obj ((A.m T s).obj z) := rfl
  have hu_pt : u.point = ca.domain.functor.obj
      ((Pseudofunctor.CoGrothendieck.ι (actionDomain Y N πN p) T).obj
        ((scalarSectionOnTest πN p T s).obj z)) := rfl
  have hv_pt : v.point = cb.domain.functor.obj
      ((Pseudofunctor.CoGrothendieck.ι (actionDomain Y V πV p) T).obj
        ((scalarSectionOnTest πV p T s).obj (atTest(φ, T).obj z))) := rfl
  have hu_act : HEq u.action (ca.action.app
      ((Pseudofunctor.CoGrothendieck.ι (actionDomain Y N πN p) T).obj
        ((scalarSectionOnTest πN p T s).obj z))) := HEq.rfl
  have hv_act : HEq v.action (cb.action.app
      ((Pseudofunctor.CoGrothendieck.ι (actionDomain Y V πV p) T).obj
        ((scalarSectionOnTest πV p T s).obj (atTest(φ, T).obj z)))) := HEq.rfl
  have transfer : ∀ {C0 C1 C2 C3 : Type 1} [Category.{0, 1} C0] [Category.{0, 1} C1]
      [Category.{0, 1} C2] [Category.{0, 1} C3]
      {Ccat : Type 1} [Category.{0} Ccat]
      {PD0 PD1 PD2 PD0q : Pseudofunctor (LocallyDiscrete Ccatᵒᵖ) Cat.{1, 2}}
      {MP : PD0 ⟶ PD1} {MF : PD1 ⟶ PD2} {MD : PD0 ⟶ PD0q} {MQ : PD0q ⟶ PD2}
      {uF : C0 ⥤ PD0.CoGrothendieck} {aF : C1 ⥤ PD1.CoGrothendieck}
      {vF : C3 ⥤ PD0q.CoGrothendieck} {bF : C2 ⥤ PD2.CoGrothendieck}
      {FA : C0 ⥤ C1} {FB : C3 ⥤ C2} {gF : C0 ⥤ C3} {Fφ : C1 ⥤ C2}
      {caAct : FA ⋙ aF ≅ uF ⋙ map MP} {cbAct : FB ⋙ bF ≅ vF ⋙ map MQ}
      {τt : Fφ ⋙ bF ≅ aF ⋙ map MF} {δt : uF ⋙ map MD ≅ gF ⋙ vF}
      {ηt : map (MP ≫ MF) ≅ map (MD ≫ MQ)}
      {x : C0} {y : C3} {pA : C1} {ptU : PD0.CoGrothendieck} {ptV : PD0q.CoGrothendieck}
      {k : gF.obj x ≅ y} {mm : bF.obj (Fφ.obj pA) ⟶ bF.obj (FB.obj y)}
      {actU : (aF.obj pA) ≅ (map MP).obj ptU} {actV : (bF.obj (FB.obj y)) ≅ (map MQ).obj ptV}
      {e : (map MD).obj ptU ≅ ptV},
      FA.obj x = pA → ptU = uF.obj x → ptV = vF.obj y →
      HEq actU (caAct.app x) → HEq actV (cbAct.app y) →
      HEq e (δt.app x ≪≫ vF.mapIso k) →
      HEq (mm ≫ cbAct.hom.app y)
        (τt.hom.app (FA.obj x) ≫ (map MF).map (caAct.hom.app x) ≫ ηt.hom.app (uF.obj x) ≫
          (map MQ).map (δt.app x ≪≫ vF.mapIso k).hom) →
      mm ≫ actV.hom =
        τt.hom.app pA ≫ (map MF).map actU.hom ≫ ηt.hom.app ptU ≫ (map MQ).map e.hom := by
    intro C0 C1 C2 C3 _ _ _ _ Ccat _ PD0 PD1 PD2 PD0q MP MF MD MQ uF aF vF bF FA FB gF
      Fφ caAct cbAct τt δt ηt x y pA ptU ptV k mm actU actV e hτt hu_ptt hv_ptt
      hu_actt hv_actt het hpaste
    subst hτt
    subst hu_ptt
    subst hv_ptt
    have h1u := eq_of_heq hu_actt
    subst h1u
    have h1v := eq_of_heq hv_actt
    subst h1v
    have h1e := eq_of_heq het
    subst h1e
    exact eq_of_heq hpaste
  exact transfer (uF := ca.domain.functor) (aF := a.functor) (vF := cb.domain.functor)
    (bF := b.functor) (MP := nativeScalarAction LP)
    (MF := totalStackMorphism M.toStrongTrans)
    (MD := scalarDomainMorphism
      (R := (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)
      M.toStrongTrans)
    (MQ := nativeScalarAction LQ)
    (FA := map A.action) (FB := map B.action)
    (gF := map (HodgeAtoms.actionDomainMapOfOver (πX := p) φ σ))
    (caAct := ca.action) (cbAct := cb.action) (τt := τ) (δt := δ)
    (ηt := coGrothendieckMapIso (totalStackEquivariance LP LQ M K))
    (x := (Pseudofunctor.CoGrothendieck.ι (actionDomain Y N πN p) T).obj
      ((scalarSectionOnTest πN p T s).obj z))
    (y := (Pseudofunctor.CoGrothendieck.ι (actionDomain Y V πV p) T).obj
      ((scalarSectionOnTest πV p T s).obj (atTest(φ, T).obj z)))
    (pA := (Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor T).obj ((A.m T s).obj z))
    (ptU := u.point) (ptV := v.point) (k := k)
    (mm := b.functor.map ((Pseudofunctor.CoGrothendieck.ι V.toSchPseudofunctor T).map (m.hom.app z)))
    (actU := u.action) (actV := v.action) (e := e)
    hτ hu_pt hv_pt hu_act hv_act he (heq_of_eq (h₁ _ _ k _ hmk))

end HodgeAtoms.Stack
