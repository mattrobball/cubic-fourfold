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

/-- Postcomposing both legs of a 2-Cartesian square with a fibrewise fully
faithful map keeps it 2-Cartesian. -/
@[blueprint "two_cartesian_comp_full"]
theorem isTwoCartesian_comp_full
    {P B C V D : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom P B} {g : StackInGroupoids.Hom P C}
    {r : StackInGroupoids.Hom B V} {s : StackInGroupoids.Hom C V}
    {v : StackInGroupoids.Hom V D}
    (hv : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (v.app b).toFunctor.Full ∧ (v.app b).toFunctor.Faithful)
    (h : IsTwoCartesian f g r s) :
    IsTwoCartesian f g (r.vcomp v) (s.vcomp v) := by
  obtain ⟨cell, hlift⟩ := h.exists_lift_isEquivalence
  let fs : P.toSchPseudofunctor ⟶ B.toSchPseudofunctor := f
  let gs : P.toSchPseudofunctor ⟶ C.toSchPseudofunctor := g
  let rs : B.toSchPseudofunctor ⟶ V.toSchPseudofunctor := r
  let ss : C.toSchPseudofunctor ⟶ V.toSchPseudofunctor := s
  let vs : V.toSchPseudofunctor ⟶ D.toSchPseudofunctor := v
  let cell0 : fs ≫ rs ≅ gs ≫ ss := cell
  let β : fs ≫ (rs ≫ vs) ≅ gs ≫ (ss ≫ vs) :=
    (α_ fs rs vs).symm ≪≫ Bicategory.whiskerRightIso cell0 vs ≪≫ α_ gs ss vs
  have key : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : P.toSchPseudofunctor.obj b),
      (β.hom.as.app b).toNatTrans.app x =
        (v.app b).toFunctor.map ((cell.hom.as.app b).toNatTrans.app x) := by
    intro b x
    simp [β, cell0, fs, gs, rs, ss, vs]
    rfl
  refine ⟨{
    apex := P.toSchPseudofunctor
    fst := f
    snd := g
    comm := β
    isGroupoidValued_source := fun T => B.isGroupoid_obj _
    isGroupoidValued_target := fun T => D.isGroupoid_obj _
    isGroupoidValued_base := fun T => C.isGroupoid_obj _
    isEquivalence := by
      intro b
      haveI := (hv ⟨b⟩).1
      haveI := (hv ⟨b⟩).2
      haveI := hlift b
      set L := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
        r s f g cell).app ⟨b⟩).toFunctor with hL
      have hx : ∀ x, (L.obj x).iso.hom = (cell.hom.as.app ⟨b⟩).toNatTrans.app x := by
        intro x
        exact (congrArg Iso.hom (TauCeti.Stack.twoFiberProduct.liftApp_obj_iso r s
              f g cell ⟨b⟩ x)).trans
            (TauCeti.Stack.twoFiberProduct.liftIso_hom r s f g cell ⟨b⟩ x)
      have hβ1 : (Pseudofunctor.StrongTrans.isoApp β ⟨b⟩).hom = β.hom.as.app ⟨b⟩ :=
        Pseudofunctor.StrongTrans.isoApp_hom _ _
      refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
      · intro x y φ ψ h
        have h1 := congrArg Limits.CategoricalPullback.Hom.fst h
        have h2 := congrArg Limits.CategoricalPullback.Hom.snd h
        apply L.map_injective
        apply Limits.CategoricalPullback.hom_ext
        · exact h1
        · exact h2
      · intro x y m
        have hmw0 : (v.app ⟨b⟩).toFunctor.map ((r.app ⟨b⟩).toFunctor.map m.fst) ≫
              (Pseudofunctor.StrongTrans.isoApp β ⟨b⟩).hom.toNatTrans.app y =
            (Pseudofunctor.StrongTrans.isoApp β ⟨b⟩).hom.toNatTrans.app x ≫
              (v.app ⟨b⟩).toFunctor.map ((s.app ⟨b⟩).toFunctor.map m.snd) := m.w
        rw [hβ1] at hmw0
        have hmw : (r.app ⟨b⟩).toFunctor.map m.fst ≫
              (cell.hom.as.app ⟨b⟩).toNatTrans.app y =
            (cell.hom.as.app ⟨b⟩).toNatTrans.app x ≫
              (s.app ⟨b⟩).toFunctor.map m.snd := by
          apply (v.app ⟨b⟩).toFunctor.map_injective
          refine ((v.app ⟨b⟩).toFunctor.map_comp _ _).trans
            (Eq.trans ?_ ((v.app ⟨b⟩).toFunctor.map_comp _ _).symm)
          exact (congrArg (fun n => (v.app ⟨b⟩).toFunctor.map
              ((r.app ⟨b⟩).toFunctor.map m.fst) ≫ n) (key ⟨b⟩ y)).symm.trans
            (hmw0.trans (congrArg (fun n => n ≫ (v.app ⟨b⟩).toFunctor.map
              ((s.app ⟨b⟩).toFunctor.map m.snd)) (key ⟨b⟩ x)))
        have hw : (r.app ⟨b⟩).toFunctor.map m.fst ≫ (L.obj y).iso.hom =
            (L.obj x).iso.hom ≫ (s.app ⟨b⟩).toFunctor.map m.snd := by
          rw [hx x, hx y]
          exact hmw
        let n : L.obj x ⟶ L.obj y := ⟨m.fst, m.snd, hw⟩
        obtain ⟨k, hk⟩ := L.map_surjective n
        have hk1 := congrArg Limits.CategoricalPullback.Hom.fst hk
        have hk2 := congrArg Limits.CategoricalPullback.Hom.snd hk
        refine ⟨k, ?_⟩
        apply Limits.CategoricalPullback.hom_ext
        · exact hk1
        · exact hk2
      · intro z
        let e : (r.app ⟨b⟩).toFunctor.obj z.fst ≅ (s.app ⟨b⟩).toFunctor.obj z.snd :=
          (v.app ⟨b⟩).toFunctor.preimageIso z.iso
        have he : (v.app ⟨b⟩).toFunctor.map e.hom = z.iso.hom :=
          (v.app ⟨b⟩).toFunctor.map_preimage z.iso.hom
        let o : Limits.CategoricalPullback (r.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor :=
          ⟨z.fst, z.snd, e⟩
        let x := L.objPreimage o
        let κ : L.obj x ≅ o := L.objObjPreimageIso o
        let κ1 : (f.app ⟨b⟩).toFunctor.obj x ≅ z.fst :=
          ⟨κ.hom.fst, κ.inv.fst,
            congrArg Limits.CategoricalPullback.Hom.fst κ.hom_inv_id,
            congrArg Limits.CategoricalPullback.Hom.fst κ.inv_hom_id⟩
        let κ2 : (g.app ⟨b⟩).toFunctor.obj x ≅ z.snd :=
          ⟨κ.hom.snd, κ.inv.snd,
            congrArg Limits.CategoricalPullback.Hom.snd κ.hom_inv_id,
            congrArg Limits.CategoricalPullback.Hom.snd κ.inv_hom_id⟩
        have hκ : (r.app ⟨b⟩).toFunctor.map κ.hom.fst ≫ e.hom =
            (cell.hom.as.app ⟨b⟩).toNatTrans.app x ≫
              (s.app ⟨b⟩).toFunctor.map κ.hom.snd := by
          have h0 : (r.app ⟨b⟩).toFunctor.map κ.hom.fst ≫ e.hom =
              (L.obj x).iso.hom ≫ (s.app ⟨b⟩).toFunctor.map κ.hom.snd := κ.hom.w
          rw [hx x] at h0
          exact h0
        refine ⟨x, ⟨Limits.CategoricalPullback.mkIso κ1 κ2 ?_⟩⟩
        change (v.app ⟨b⟩).toFunctor.map ((r.app ⟨b⟩).toFunctor.map κ.hom.fst) ≫ z.iso.hom =
          (Pseudofunctor.StrongTrans.isoApp β ⟨b⟩).hom.toNatTrans.app x ≫
            (v.app ⟨b⟩).toFunctor.map ((s.app ⟨b⟩).toFunctor.map κ.hom.snd)
        rw [hβ1]
        refine (congrArg (fun n => (v.app ⟨b⟩).toFunctor.map
          ((r.app ⟨b⟩).toFunctor.map κ.hom.fst) ≫ n) he.symm).trans ?_
        refine ((v.app ⟨b⟩).toFunctor.map_comp _ _).symm.trans ?_
        refine (congrArg (fun n => (v.app ⟨b⟩).toFunctor.map n) hκ).trans ?_
        refine ((v.app ⟨b⟩).toFunctor.map_comp _ _).trans ?_
        exact (congrArg (fun n => n ≫ (v.app ⟨b⟩).toFunctor.map
          ((s.app ⟨b⟩).toFunctor.map κ.hom.snd)) (key ⟨b⟩ x)).symm }, rfl, HEq.rfl, HEq.rfl⟩

end HodgeAtoms.Stack
