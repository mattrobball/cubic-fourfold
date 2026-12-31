module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_morphism_identifies.exists_iso_lift_of_fibrewiseFF

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Cancel a right square along fibrewise fully faithful maps: if the outer
rectangle is 2-Cartesian and the two right-hand maps `j` and `v` are fibrewise
fully faithful, then the left square is 2-Cartesian. -/
@[blueprint "two_cartesian_cancel_full"]
theorem isTwoCartesian_cancel_full
    {P C D A V Vi : StackInGroupoids.{u}}
    {qV : StackInGroupoids.Hom P Vi} {i : StackInGroupoids.Hom P A}
    {c : StackInGroupoids.Hom C D} {t : StackInGroupoids.Hom A V}
    {v : StackInGroupoids.Hom V D} {r : StackInGroupoids.Hom Vi V}
    {j : StackInGroupoids.Hom Vi C}
    (hj : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (j.app b).toFunctor.Full ∧ (j.app b).toFunctor.Faithful)
    (hv : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (v.app b).toFunctor.Full ∧ (v.app b).toFunctor.Faithful)
    (eR : @Iso (Vi.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (j.vcomp c) (r.vcomp v))
    (hOuter : IsTwoCartesian (qV.vcomp j) i c (t.vcomp v)) :
    IsTwoCartesian qV i r t := by
  obtain ⟨cell, hlift⟩ := hOuter.exists_lift_isEquivalence
  let qVs : P.toSchPseudofunctor ⟶ Vi.toSchPseudofunctor := qV
  let is : P.toSchPseudofunctor ⟶ A.toSchPseudofunctor := i
  let rs : Vi.toSchPseudofunctor ⟶ V.toSchPseudofunctor := r
  let ts : A.toSchPseudofunctor ⟶ V.toSchPseudofunctor := t
  let vs : V.toSchPseudofunctor ⟶ D.toSchPseudofunctor := v
  let js : Vi.toSchPseudofunctor ⟶ C.toSchPseudofunctor := j
  let cs : C.toSchPseudofunctor ⟶ D.toSchPseudofunctor := c
  let eR' : js ≫ cs ≅ rs ≫ vs := eR
  let cell' : (qVs ≫ js) ≫ cs ≅ is ≫ (ts ≫ vs) := cell
  let α : (qVs ≫ rs) ≫ vs ≅ (is ≫ ts) ≫ vs :=
    α_ qVs rs vs ≪≫ Bicategory.whiskerLeftIso qVs eR'.symm ≪≫ (α_ qVs js cs).symm ≪≫
      cell' ≪≫ (α_ is ts vs).symm
  obtain ⟨β, hβ⟩ := IntrinsicConeDescent.exists_iso_lift_of_fibrewiseFF vs hv α
  -- component form of the two cells
  have key : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : P.toSchPseudofunctor.obj b),
      (cell.hom.as.app b).toNatTrans.app x =
        (eR.hom.as.app b).toNatTrans.app ((qV.app b).toFunctor.obj x) ≫
          (v.app b).toFunctor.map ((β.hom.as.app b).toNatTrans.app x) := by
    intro b x
    have h1 := congrArg (fun m => (m.as.app b).toNatTrans.app x) hβ
    have h2 : (v.app b).toFunctor.map ((β.hom.as.app b).toNatTrans.app x) =
        (eR.inv.as.app b).toNatTrans.app ((qV.app b).toFunctor.obj x) ≫
          (cell.hom.as.app b).toNatTrans.app x := by
      refine h1.trans ?_
      simp [α, eR', cell', qVs, is, rs, ts, vs, js, cs]
      exact congrArg (fun m => (eR.inv.as.app b).toNatTrans.app
        ((qV.app b).toFunctor.obj x) ≫ m) (Category.comp_id _)
    have h3 : (eR.hom.as.app b).toNatTrans.app ((qV.app b).toFunctor.obj x) ≫
        (eR.inv.as.app b).toNatTrans.app ((qV.app b).toFunctor.obj x) = 𝟙 _ :=
      congrArg (fun m => (m.as.app b).toNatTrans.app ((qV.app b).toFunctor.obj x))
        eR.hom_inv_id
    exact ((congrArg (fun m => (eR.hom.as.app b).toNatTrans.app
        ((qV.app b).toFunctor.obj x) ≫ m) h2).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun m => m ≫ (cell.hom.as.app b).toNatTrans.app x) h3).trans
          (Category.id_comp _)))).symm
  have natR : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) {y z : Vi.toSchPseudofunctor.obj b}
      (m : y ⟶ z),
      (c.app b).toFunctor.map ((j.app b).toFunctor.map m) ≫
          (eR.hom.as.app b).toNatTrans.app z =
        (eR.hom.as.app b).toNatTrans.app y ≫
          (v.app b).toFunctor.map ((r.app b).toFunctor.map m) := by
    intro b y z m
    exact (eR.hom.as.app b).toNatTrans.naturality m
  refine ⟨{
    apex := P.toSchPseudofunctor
    fst := qV
    snd := i
    comm := β
    isGroupoidValued_source := fun T => Vi.isGroupoid_obj _
    isGroupoidValued_target := fun T => V.isGroupoid_obj _
    isGroupoidValued_base := fun T => A.isGroupoid_obj _
    isEquivalence := by
      intro b
      haveI := (hj ⟨b⟩).1
      haveI := (hj ⟨b⟩).2
      haveI := (hv ⟨b⟩).1
      haveI := (hv ⟨b⟩).2
      haveI := hlift b
      set L := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
        c (t.vcomp v) (qV.vcomp j) i cell).app ⟨b⟩).toFunctor with hL
      refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
      · intro x y φ ψ h
        have h1 := congrArg Limits.CategoricalPullback.Hom.fst h
        have h2 := congrArg Limits.CategoricalPullback.Hom.snd h
        apply L.map_injective
        apply Limits.CategoricalPullback.hom_ext
        · exact congrArg (fun m => (j.app ⟨b⟩).toFunctor.map m) h1
        · exact h2
      · intro x y m
        have hβ1 : (Pseudofunctor.StrongTrans.isoApp β ⟨b⟩).hom = β.hom.as.app ⟨b⟩ :=
          Pseudofunctor.StrongTrans.isoApp_hom _ _
        have hmw0 : (r.app ⟨b⟩).toFunctor.map m.fst ≫
              (Pseudofunctor.StrongTrans.isoApp β ⟨b⟩).hom.toNatTrans.app y =
            (Pseudofunctor.StrongTrans.isoApp β ⟨b⟩).hom.toNatTrans.app x ≫
              (t.app ⟨b⟩).toFunctor.map m.snd := m.w
        have hmw : (r.app ⟨b⟩).toFunctor.map m.fst ≫ (β.hom.as.app ⟨b⟩).toNatTrans.app y =
            (β.hom.as.app ⟨b⟩).toNatTrans.app x ≫ (t.app ⟨b⟩).toFunctor.map m.snd := by
          rw [hβ1] at hmw0
          exact hmw0
        have hw : (c.app ⟨b⟩).toFunctor.map ((j.app ⟨b⟩).toFunctor.map m.fst) ≫
              (cell.hom.as.app ⟨b⟩).toNatTrans.app y =
            (cell.hom.as.app ⟨b⟩).toNatTrans.app x ≫
              (v.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map m.snd) := by
          refine (congrArg (fun n => (c.app ⟨b⟩).toFunctor.map
            ((j.app ⟨b⟩).toFunctor.map m.fst) ≫ n) (key ⟨b⟩ y)).trans ?_
          refine Eq.trans ?_ (congrArg (fun n => n ≫ (v.app ⟨b⟩).toFunctor.map
            ((t.app ⟨b⟩).toFunctor.map m.snd)) (key ⟨b⟩ x)).symm
          refine (Category.assoc _ _ _).symm.trans ?_
          refine (congrArg (fun n => n ≫ (v.app ⟨b⟩).toFunctor.map
            ((β.hom.as.app ⟨b⟩).toNatTrans.app y)) (natR ⟨b⟩ m.fst)).trans ?_
          refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
          refine congrArg (fun n => (eR.hom.as.app ⟨b⟩).toNatTrans.app
            ((qV.app ⟨b⟩).toFunctor.obj x) ≫ n) ?_
          exact ((v.app ⟨b⟩).toFunctor.map_comp _ _).symm.trans
            ((congrArg (fun n => (v.app ⟨b⟩).toFunctor.map n) hmw).trans
              ((v.app ⟨b⟩).toFunctor.map_comp _ _))
        let n : L.obj x ⟶ L.obj y :=
          ⟨(j.app ⟨b⟩).toFunctor.map m.fst, m.snd, hw⟩
        obtain ⟨g, hg⟩ := L.map_surjective n
        have hg1 := congrArg Limits.CategoricalPullback.Hom.fst hg
        have hg2 := congrArg Limits.CategoricalPullback.Hom.snd hg
        refine ⟨g, ?_⟩
        apply Limits.CategoricalPullback.hom_ext
        · apply (j.app ⟨b⟩).toFunctor.map_injective
          exact hg1
        · exact hg2
      · intro z
        let o : Limits.CategoricalPullback (c.app ⟨b⟩).toFunctor
            ((t.vcomp v).app ⟨b⟩).toFunctor :=
          ⟨(j.app ⟨b⟩).toFunctor.obj z.fst, z.snd,
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eR ⟨b⟩)).app z.fst) ≪≫
              (v.app ⟨b⟩).toFunctor.mapIso z.iso⟩
        let x := L.objPreimage o
        let κ : L.obj x ≅ o := L.objObjPreimageIso o
        let κ1 : (j.app ⟨b⟩).toFunctor.obj ((qV.app ⟨b⟩).toFunctor.obj x) ≅
            (j.app ⟨b⟩).toFunctor.obj z.fst :=
          ⟨κ.hom.fst, κ.inv.fst,
            congrArg Limits.CategoricalPullback.Hom.fst κ.hom_inv_id,
            congrArg Limits.CategoricalPullback.Hom.fst κ.inv_hom_id⟩
        let κ2 : (i.app ⟨b⟩).toFunctor.obj x ≅ z.snd :=
          ⟨κ.hom.snd, κ.inv.snd,
            congrArg Limits.CategoricalPullback.Hom.snd κ.hom_inv_id,
            congrArg Limits.CategoricalPullback.Hom.snd κ.inv_hom_id⟩
        let a : (qV.app ⟨b⟩).toFunctor.obj x ≅ z.fst := (j.app ⟨b⟩).toFunctor.preimageIso κ1
        have ha : (j.app ⟨b⟩).toFunctor.map a.hom = κ.hom.fst :=
          (j.app ⟨b⟩).toFunctor.map_preimage κ1.hom
        have ho : o.iso.hom = (eR.hom.as.app ⟨b⟩).toNatTrans.app z.fst ≫
            (v.app ⟨b⟩).toFunctor.map z.iso.hom := by
          have h0 : o.iso.hom =
              (Pseudofunctor.StrongTrans.isoApp eR ⟨b⟩).hom.toNatTrans.app z.fst ≫
                (v.app ⟨b⟩).toFunctor.map z.iso.hom := rfl
          rw [Pseudofunctor.StrongTrans.isoApp_hom] at h0
          exact h0
        have hx : (L.obj x).iso.hom = (cell.hom.as.app ⟨b⟩).toNatTrans.app x :=
          (congrArg Iso.hom (TauCeti.Stack.twoFiberProduct.liftApp_obj_iso c (t.vcomp v)
              (qV.vcomp j) i cell ⟨b⟩ x)).trans
            (TauCeti.Stack.twoFiberProduct.liftIso_hom c (t.vcomp v)
              (qV.vcomp j) i cell ⟨b⟩ x)
        have hκ0 : (c.app ⟨b⟩).toFunctor.map κ.hom.fst ≫ o.iso.hom =
            (L.obj x).iso.hom ≫
              (v.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map κ.hom.snd) := κ.hom.w
        have hκ : (c.app ⟨b⟩).toFunctor.map κ.hom.fst ≫
              ((eR.hom.as.app ⟨b⟩).toNatTrans.app z.fst ≫
                (v.app ⟨b⟩).toFunctor.map z.iso.hom) =
            (cell.hom.as.app ⟨b⟩).toNatTrans.app x ≫
              (v.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map κ.hom.snd) := by
          rw [ho, hx] at hκ0
          exact hκ0
        have hgoal : (r.app ⟨b⟩).toFunctor.map a.hom ≫ z.iso.hom =
            (β.hom.as.app ⟨b⟩).toNatTrans.app x ≫ (t.app ⟨b⟩).toFunctor.map κ.hom.snd := by
          apply (v.app ⟨b⟩).toFunctor.map_injective
          refine ((v.app ⟨b⟩).toFunctor.map_comp _ _).trans
            (Eq.trans ?_ ((v.app ⟨b⟩).toFunctor.map_comp _ _).symm)
          haveI : IsIso ((eR.hom.as.app ⟨b⟩).toNatTrans.app
              ((qV.app ⟨b⟩).toFunctor.obj x)) := by
            rw [← Pseudofunctor.StrongTrans.isoApp_hom]
            exact ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eR ⟨b⟩)).app
              ((qV.app ⟨b⟩).toFunctor.obj x)).isIso_hom
          apply (cancel_epi ((eR.hom.as.app ⟨b⟩).toNatTrans.app
            ((qV.app ⟨b⟩).toFunctor.obj x))).mp
          refine (Category.assoc _ _ _).symm.trans ?_
          refine (congrArg (fun n => n ≫ (v.app ⟨b⟩).toFunctor.map z.iso.hom)
            (natR ⟨b⟩ a.hom).symm).trans ?_
          refine (Category.assoc _ _ _).trans ?_
          refine (congrArg (fun n => (c.app ⟨b⟩).toFunctor.map n ≫
            ((eR.hom.as.app ⟨b⟩).toNatTrans.app z.fst ≫
              (v.app ⟨b⟩).toFunctor.map z.iso.hom)) ha).trans ?_
          refine hκ.trans ?_
          exact (congrArg (fun n => n ≫ (v.app ⟨b⟩).toFunctor.map
            ((t.app ⟨b⟩).toFunctor.map κ.hom.snd)) (key ⟨b⟩ x)).trans (Category.assoc _ _ _)
        refine ⟨x, ⟨Limits.CategoricalPullback.mkIso a κ2 ?_⟩⟩
        have hx2 : (Pseudofunctor.StrongTrans.isoApp β ⟨b⟩).hom = β.hom.as.app ⟨b⟩ :=
          Pseudofunctor.StrongTrans.isoApp_hom _ _
        change (r.app ⟨b⟩).toFunctor.map a.hom ≫ z.iso.hom =
          (Pseudofunctor.StrongTrans.isoApp β ⟨b⟩).hom.toNatTrans.app x ≫
            (t.app ⟨b⟩).toFunctor.map κ.hom.snd
        rw [hx2]
        exact hgoal }, rfl, HEq.rfl, HEq.rfl⟩

end HodgeAtoms.Stack
