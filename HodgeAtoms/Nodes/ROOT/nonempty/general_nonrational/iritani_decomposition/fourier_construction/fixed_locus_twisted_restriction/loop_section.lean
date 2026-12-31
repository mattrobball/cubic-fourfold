module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_pulled
public section
set_option autoImplicit false
open CategoryTheory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option quotPrecheck false
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
local notation "I(" A ")" => Pseudofunctor.StrongTrans.id (StackInGroupoids.toSchPseudofunctor A)
variable {Q D C L : StackInGroupoids.{0}} {q : StackInGroupoids.Hom Q D}

/-- A section pulled from the base is fixed by the loop action over the identity. -/
theorem bigJFixed_loop_section {π : StackInGroupoids.Hom C D}
    (e : Cell(Q,D; I(Q).vcomp q,q)) (s : StackInGroupoids.Hom D C)
    (d : Cell(D,D; I(D),s.vcomp π)) :
    let z := pulledCurveSection q s d
    let k := pulledCurveBaseMap π I(Q) e
    let c := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) fst(q,π)).symm ≪≫
      (pulledCurveBaseMap_over π I(Q) e).symm
    ∃ n : Cell(Q,twoFibreProductStack q π; z,z.vcomp k),
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) n fst(q,π) ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) z k fst(q,π) =
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) z c := by
  intro z k c
  obtain ⟨κ,hκ⟩ := pulledCurveSection_baseChange I(Q) e s d
  refine ⟨((κ ≪≫ Bicategory.leftUnitor (B := SchPseudofunctor.{0}) z)).symm,?_⟩
  apply Iso.ext
  ext t x
  have h := congrArg (fun i => (i.hom.as.app t).toNatTrans.app x) hκ
  let P := (fst(q,π).app t).toFunctor
  let a := ((pulledCurveSection_over q s d).hom.as.app t).toNatTrans.app x
  let b := ((pulledCurveBaseMap_over π I(Q) e).inv.as.app t).toNatTrans.app ((z.app t).toFunctor.obj x)
  let f := (κ.hom.as.app t).toNatTrans.app x
  let g := (κ.inv.as.app t).toNatTrans.app x
  let pf := P.map f
  let pg := P.map g
  change a ≫ 𝟙 _ ≫ b ≫ 𝟙 _ ≫ pf = 𝟙 _ ≫ 𝟙 _ ≫ a ≫ 𝟙 _ at h
  change (𝟙 _ ≫ pg) ≫ 𝟙 _ = 𝟙 _ ≫ b
  have fg : f ≫ g = 𝟙 _ := congrArg (fun i => (i.as.app t).toNatTrans.app x) κ.hom_inv_id
  have ha : ((pulledCurveSection_over q s d).inv.as.app t).toNatTrans.app x ≫ a = 𝟙 _ :=
    congrArg (fun i => (i.as.app t).toNatTrans.app x) (pulledCurveSection_over q s d).inv_hom_id
  simp only [Category.id_comp, Category.comp_id] at h ⊢
  have h' := congrArg (fun i => ((pulledCurveSection_over q s d).inv.as.app t).toNatTrans.app x ≫ i) h
  have h'' := h'.trans ha
  erw [← Category.assoc, ha, Category.id_comp] at h''
  repeat erw [Category.id_comp] at h''
  have hfg : pf ≫ pg = 𝟙 _ := by
    exact (P.map_comp f g).symm.trans ((congrArg P.map fg).trans (P.map_id _))
  erw [← Category.id_comp pg, ← h'', Category.assoc, hfg, Category.comp_id]

end HodgeAtoms.Stack
