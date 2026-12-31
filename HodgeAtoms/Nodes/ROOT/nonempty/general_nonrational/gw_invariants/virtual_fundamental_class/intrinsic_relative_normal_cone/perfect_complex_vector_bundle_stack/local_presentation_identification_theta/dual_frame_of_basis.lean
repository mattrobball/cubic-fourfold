module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

/-- If a family of sections `s` of a sheaf of modules `E` has values at a terminal object
`X0` forming a basis of `E(X0)` over `R(X0)`, and `E` is free on a finite index type `I`,
then the map `free I ⟶ E` sending the `i`-th basis vector to the section `s i` is an
isomorphism. -/
theorem isIso_freeHomEquiv_symm_of_basis
    {X0 : C} (hX0 : Limits.IsTerminal X0) {I : Type u} [Finite I]
    (E : SheafOfModules.{u} (ringCatSheaf R))
    (t : SheafOfModules.free (R := ringCatSheaf R) I ≅ E)
    (s : I → E.sections)
    (b : Module.Basis I (R.obj.obj (op X0)) (E.val.obj (op X0)))
    (hs : ∀ k, (s k).eval (op X0) = b k) :
    IsIso (E.freeHomEquiv.symm s) := by
  classical
  let Rr := ringCatSheaf R
  let F : SheafOfModules.{u} Rr := SheafOfModules.free (R := Rr) I
  let f : F ⟶ E := E.freeHomEquiv.symm s
  change IsIso f
  let A : Type u := R.obj.obj (op X0)
  let V := F.val.obj (op X0)
  let M := E.val.obj (op X0)
  let e : Module.Basis I A V :=
    TauCeti.SheafOfModules.freeBasis (R := R) I (op X0)
  have he_apply : ∀ k : I,
      e k = (SheafOfModules.freeSection (R := Rr) k).eval (op X0) := by
    intro k
    exact TauCeti.SheafOfModules.freeBasis_apply (R := R) (I := I) (W := op X0) (i := k)
  have hfree_eval : ∀ {X : SheafOfModules.{u} Rr} (q : F ⟶ X) (k : I),
      (X.freeHomEquiv q k).eval (op X0) = q.val.app (op X0) (e k) := by
    intro X q k
    rw [SheafOfModules.freeHomEquiv_apply]
    change (PresheafOfModules.sectionsMap q.val
      (SheafOfModules.freeSection (R := Rr) k)).eval (op X0) = q.val.app (op X0) (e k)
    rw [he_apply k]
    exact PresheafOfModules.sectionsMap_coe q.val
      (SheafOfModules.freeSection (R := Rr) k) (op X0)
  have hf_eval : ∀ k : I, f.val.app (op X0) (e k) = b k := by
    intro k
    calc f.val.app (op X0) (e k)
        = (E.freeHomEquiv f k).eval (op X0) := (hfree_eval f k).symm
      _ = (s k).eval (op X0) := by
            have h1 : E.freeHomEquiv f = s := E.freeHomEquiv.apply_symm_apply s
            rw [h1]
      _ = b k := hs k
  let mkSec : V → F.sections := fun x =>
    PresheafOfModules.sectionsMk
      (fun Y => F.val.map (hX0.from Y.unop).op x)
      (by
        intro Y Y' g
        rw [← PresheafOfModules.map_comp_apply F.val]
        have hgf : (hX0.from Y.unop).op ≫ g = (hX0.from Y'.unop).op := by
          apply Quiver.Hom.unop_inj
          exact hX0.hom_ext _ _
        rw [hgf])
  have mkSec_eval : ∀ x : V, (mkSec x).eval (op X0) = x := by
    intro x
    change (F.val.map (hX0.from X0).op) x = x
    have hid : (hX0.from X0).op = 𝟙 (op X0) := by
      rw [hX0.hom_ext (hX0.from X0) (𝟙 X0)]
      rfl
    rw [hid]
    change (F.val.map (𝟙 (op X0))) x = x
    exact ConcreteCategory.congr_hom (F.val.map_id (op X0)) x
  have hEvalTerminal : ∀ {M' : SheafOfModules.{u} Rr} (u v : M'.sections),
      u.eval (op X0) = v.eval (op X0) → u = v := by
    intro M' u v huv
    refine PresheafOfModules.sections_ext u v fun Y => ?_
    have hu := PresheafOfModules.sections_property (M := M'.val) u (hX0.from Y.unop).op
    have hv := PresheafOfModules.sections_property (M := M'.val) v (hX0.from Y.unop).op
    have huv' : u.val (op X0) = v.val (op X0) := huv
    rw [← hu, ← hv, huv']
  have freeExt : ∀ {X : SheafOfModules.{u} Rr} (a b : F ⟶ X),
      (∀ k, (X.freeHomEquiv a k).eval (op X0) =
        (X.freeHomEquiv b k).eval (op X0)) → a = b := by
    intro X a b h
    apply X.freeHomEquiv.injective
    funext k
    exact hEvalTerminal _ _ (h k)
  let mkMap (L : V ≃ₗ[A] V) : F ⟶ F :=
    F.freeHomEquiv.symm (fun k => mkSec (L (e k)))
  have hmap_eval : ∀ (L : V ≃ₗ[A] V) (k : I),
      (mkMap L).val.app (op X0) (e k) = L (e k) := by
    intro L k
    have hsec : F.freeHomEquiv (mkMap L) k = mkSec (L (e k)) := by
      dsimp only [mkMap]
      rw [Equiv.apply_symm_apply]
    calc (mkMap L).val.app (op X0) (e k)
        = (F.freeHomEquiv (mkMap L) k).eval (op X0) := (hfree_eval (mkMap L) k).symm
      _ = (mkSec (L (e k))).eval (op X0) := by rw [hsec]
      _ = L (e k) := mkSec_eval _
  have hmap_fun : ∀ (L : V ≃ₗ[A] V) (x : V),
      (mkMap L).val.app (op X0) x = L x := by
    intro L x
    have hlin : ((mkMap L).val.app (op X0)).hom = L.toLinearMap := by
      refine e.ext (fun k => ?_)
      exact hmap_eval L k
    exact congrArg (fun φ : V →ₗ[A] V => φ x) hlin
  have mkMap_iso : ∀ L : V ≃ₗ[A] V, IsIso (mkMap L) := by
    intro L
    have hone : ∀ k : I, (F.freeHomEquiv (𝟙 F) k).eval (op X0) = e k := by
      intro k
      rw [hfree_eval (𝟙 F) k]
      rfl
    have hcomp1 : mkMap L ≫ mkMap L.symm = 𝟙 F := by
      refine freeExt _ _ (fun k => ?_)
      rw [hfree_eval (mkMap L ≫ mkMap L.symm) k]
      have hq : (mkMap L ≫ mkMap L.symm).val.app (op X0) =
          (mkMap L).val.app (op X0) ≫ (mkMap L.symm).val.app (op X0) := rfl
      rw [hq, ModuleCat.comp_apply, hmap_fun L, hmap_fun L.symm,
        LinearEquiv.symm_apply_apply, hone k]
    have hcomp2 : mkMap L.symm ≫ mkMap L = 𝟙 F := by
      refine freeExt _ _ (fun k => ?_)
      rw [hfree_eval (mkMap L.symm ≫ mkMap L) k]
      have hq : (mkMap L.symm ≫ mkMap L).val.app (op X0) =
          (mkMap L.symm).val.app (op X0) ≫ (mkMap L).val.app (op X0) := rfl
      rw [hq, ModuleCat.comp_apply, hmap_fun L.symm, hmap_fun L,
        LinearEquiv.apply_symm_apply, hone k]
    exact IsIso.mk ⟨mkMap L.symm, hcomp1, hcomp2⟩
  haveI : IsIso ((SheafOfModules.evaluation Rr (op X0)).map t.inv) :=
    Functor.map_isIso (SheafOfModules.evaluation Rr (op X0)) t.inv
  let tinvX : M ≃ₗ[A] V :=
    (asIso ((SheafOfModules.evaluation Rr (op X0)).map t.inv)).toLinearEquiv
  have htinvX_apply : ∀ x : M, t.inv.val.app (op X0) x = tinvX x := by
    intro x
    exact (CategoryTheory.Iso.toLinearEquiv_apply
      (asIso ((SheafOfModules.evaluation Rr (op X0)).map t.inv)) x).symm
  let c : Module.Basis I A V := b.map tinvX
  have hc_apply : ∀ k : I, c k = tinvX (b k) := by
    intro k
    change (b.map tinvX) k = tinvX (b k)
    rw [Module.Basis.map_apply]
  let L : V ≃ₗ[A] V := e.equivFun.trans c.equivFun.symm
  have hL_e : ∀ k : I, L (e k) = c k := by
    intro k
    have hsingle_e : e.equivFun (e k) = Pi.single k (1 : A) := by
      funext j
      rw [Module.Basis.equivFun_self]
      simp only [Pi.single_apply, eq_comm]
    have hsingle_c : c.equivFun (c k) = Pi.single k (1 : A) := by
      funext j
      rw [Module.Basis.equivFun_self]
      simp only [Pi.single_apply, eq_comm]
    change c.equivFun.symm (e.equivFun (e k)) = c k
    rw [hsingle_e, ← hsingle_c]
    exact c.equivFun.symm_apply_apply (c k)
  let a : F ⟶ F := f ≫ t.inv
  have ha_eval : ∀ k : I, a.val.app (op X0) (e k) = c k := by
    intro k
    calc a.val.app (op X0) (e k)
        = (f.val.app (op X0) ≫ t.inv.val.app (op X0)) (e k) := rfl
      _ = t.inv.val.app (op X0) (f.val.app (op X0) (e k)) :=
            ModuleCat.comp_apply _ _ _
      _ = t.inv.val.app (op X0) (b k) := by rw [hf_eval k]
      _ = tinvX (b k) := htinvX_apply (b k)
      _ = c k := (hc_apply k).symm
  have ha_eq : a = mkMap L := by
    refine freeExt _ _ (fun k => ?_)
    rw [hfree_eval a k, hfree_eval (mkMap L) k]
    rw [ha_eval k, hmap_eval L k]
    exact (hL_e k).symm
  have hIsoA : IsIso a := by
    rw [ha_eq]
    exact mkMap_iso L
  haveI : IsIso a := hIsoA
  have hf_eq : a ≫ t.hom = f := by
    dsimp only [a]
    rw [Category.assoc, t.inv_hom_id, Category.comp_id]
  rw [← hf_eq]
  infer_instance

end HodgeAtoms.Stack
