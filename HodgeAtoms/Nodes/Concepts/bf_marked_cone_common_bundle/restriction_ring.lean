module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.reindex_point
public section
open CategoryTheory CategoryTheory.Sheaf Opposite
namespace HodgeAtoms.Stack
universe u
variable {C : Type (u + 1)} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]

set_option backward.isDefEq.respectTransparency false in
/-- If every pulled-back ring section at the sheafified identity point is
fixed, the structure map is the comparison isomorphism `e` at the underlying
sheaf of rings, hence an isomorphism. -/
theorem markedRestrictionRing (R : Sheaf J CommRingCat.{u + 1}) (U : C)
    (r : RingedToposMorphism R (R.over U)) (e : r.geometric.L ≅ J.overPullback (Type (u + 1)) U)
    (h : ∀ (W : Over U)
      (p : (r.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W.left))).obj.obj (op W)),
      (e.hom.app ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W.left))).hom.app (op W) p =
      (toSheafify J (yoneda.obj W.left)).app (op W.left) (𝟙 W.left) →
      ∀ c : R.obj.obj (op W.left), cotangentPulledBackRingSections r.geometric r.structureMap p c = c) :
    IsIso r.structureMap ∧ ∀ V z, r.structureMap.hom.app V z =
      (e.hom.app ((sheafCompose J (forget CommRingCat.{u+1})).obj R)).hom.app V z := by
  let A := (sheafCompose J (forget CommRingCat.{u+1})).obj R
  let B := (sheafCompose (J.over U) (forget CommRingCat.{u+1})).obj (R.over U)
  have key : ∀ (W : Over U) (c : R.obj.obj (op W.left)),
      r.structureMap.hom.app (op W) ((e.inv.app A).hom.app (op W) c) = c := by
    intro W c
    let T := (presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W.left)
    let u : T.obj.obj (op W.left) :=
      (toSheafify J (yoneda.obj W.left)).app (op W.left) (𝟙 W.left)
    let p := (e.inv.app T).hom.app (op W) u
    have hp : (e.hom.app T).hom.app (op W) p = u :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (fun f : (J.overPullback (Type (u+1)) U).obj T ⟶
          (J.overPullback (Type (u+1)) U).obj T => f.hom)
        (e.inv_hom_id_app T)) (op W)) u
    have hc := h W p hp c
    rw [← evaluateDirectImageSection_ring] at hc
    have hsec : (((RingedToposMorphism.ringedInverseDirectAdjunction
        r.geometric).homEquiv R (R.over U) r.structureMap).hom.app (op W.left)) c
        = ((r.geometric.adj.homEquiv A B
          ((sheafCompose (J.over U) (forget CommRingCat.{u+1})).map
            r.structureMap)).hom.app (op W.left)) c := by
      have h1 := congrArg (fun φ => φ.hom.app (op W.left) c)
        (RingedToposMorphism.ringedInverseDirectAdjunction_homEquiv_forget
          r.geometric R (R.over U) r.structureMap)
      exact h1
    rw [hsec, evaluateDirectImageSection_transpose] at hc
    let b := ((sheafificationAdjunction J (Type (u+1))).homEquiv
      (yoneda.obj W.left) A).symm (yonedaEquiv.symm c)
    have hb : b.hom.app (op W.left) u = c := by
      have h1 := ((sheafificationAdjunction J (Type (u+1))).homEquiv
        (yoneda.obj W.left) A).apply_symm_apply (yonedaEquiv.symm c)
      rw [Adjunction.homEquiv_unit] at h1
      have h2 := congrArg (fun k : yoneda.obj W.left ⟶ A.obj => k.app (op W.left) (𝟙 W.left)) h1
      have h3 : ((yonedaEquiv (F := A.obj) (X := W.left)).symm c).app (op W.left) (𝟙 W.left) = c :=
        (yonedaEquiv (F := A.obj) (X := W.left)).apply_symm_apply c
      exact h2.trans h3
    have hn : (e.inv.app A).hom.app (op W) (((J.overPullback (Type (u+1)) U).map b).hom.app (op W) u)
        = (r.geometric.L.map b).hom.app (op W) p :=
      congrArg (fun k : (J.overPullback (Type (u+1)) U).obj T ⟶ r.geometric.L.obj A =>
        k.hom.app (op W) u) (e.inv.naturality b)
    have hb2 : ((J.overPullback (Type (u+1)) U).map b).hom.app (op W) u = c := hb
    rw [hb2] at hn
    have heq : (r.geometric.L.map b ≫ (sheafCompose (J.over U) (forget CommRingCat.{u+1})).map
        r.structureMap).hom.app (op W) p
        = r.structureMap.hom.app (op W) ((e.inv.app A).hom.app (op W) c) := by
      show ((sheafCompose (J.over U) (forget CommRingCat.{u+1})).map r.structureMap).hom.app (op W)
        ((r.geometric.L.map b).hom.app (op W) p) = _
      rw [hn.symm]
      exact rfl
    exact heq.symm.trans hc
  have hmain : ∀ V z, r.structureMap.hom.app V z =
      (e.hom.app A).hom.app V z := by
    intro ⟨V⟩ z
    have hcancel : (e.inv.app A).hom.app (op V) ((e.hom.app A).hom.app (op V) z) = z :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (fun f : r.geometric.L.obj A ⟶ r.geometric.L.obj A => f.hom)
        (e.hom_inv_id_app A)) (op V)) z
    have hk := key V ((e.hom.app A).hom.app (op V) z)
    rw [hcancel] at hk
    exact hk
  have hbij : ∀ V : Over U, Function.Bijective (r.structureMap.hom.app (op V)) := by
    intro V
    have hfun : (r.structureMap.hom.app (op V) :
        (r.geometric.L.obj A).obj.obj (op V) → R.obj.obj (op V.left))
        = (e.hom.app A).hom.app (op V) := funext (hmain (op V))
    rw [hfun]
    exact ConcreteCategory.bijective_of_isIso _
  have hisoHom : IsIso r.structureMap.hom := by
    haveI : ∀ V : (Over U)ᵒᵖ, IsIso (r.structureMap.hom.app V) := by
      intro V
      rw [ConcreteCategory.isIso_iff_bijective]
      exact hbij V.unop
    exact NatIso.isIso_of_isIso_app _
  have hiso : IsIso r.structureMap := by
    haveI : IsIso ((sheafToPresheaf (J.over U) CommRingCat.{u+1}).map r.structureMap) := hisoHom
    exact isIso_of_reflects_iso r.structureMap (sheafToPresheaf (J.over U) CommRingCat.{u+1})
  exact ⟨hiso, hmain⟩

end HodgeAtoms.Stack
