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


/-- A fixed section on an invariant piece gives a fixed section on the
whole curve, with its specified comparison over the base. -/
theorem bigJFixed_loop_composite {Q U V : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U Q) (ϖ : StackInGroupoids.Hom V Q)
    (m : StackInGroupoids.Hom V U) (c : Cell(V,Q; ϖ,m.vcomp π))
    (k : StackInGroupoids.Hom U U) (k' : StackInGroupoids.Hom V V)
    (a : Cell(U,Q; π,k.vcomp π)) (a' : Cell(V,Q; ϖ,k'.vcomp ϖ))
    (κ : Cell(V,U; m.vcomp k,k'.vcomp m))
    (hπ : (c ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) m a ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) m k π).symm) ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ π =
      a' ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) k' c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) k' m π).symm)
    (z : StackInGroupoids.Hom Q V) (n : Cell(Q,V; z,z.vcomp k'))
    (hc : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) n ϖ ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) z k' ϖ =
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) z a') :
    let N := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) n m ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) z k' m ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) z κ.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) z m k).symm
    ∃ n' : Cell(Q,U; z.vcomp m,(z.vcomp m).vcomp k),
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) n' π ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) (z.vcomp m) k π =
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (z.vcomp m) a ∧ n' = N := by
  intro N
  refine ⟨N,?_,rfl⟩
  apply Iso.ext
  ext t x
  let P := (π.app t).toFunctor
  let R := (ϖ.app t).toFunctor
  let M := (m.app t).toFunctor
  let y := (z.app t).toFunctor.obj x
  let f := (n.hom.as.app t).toNatTrans.app x
  let b := (a.hom.as.app t).toNatTrans.app (M.obj y)
  let b' := (a'.hom.as.app t).toNatTrans.app y
  let g := (κ.hom.as.app t).toNatTrans.app y
  let h := (κ.inv.as.app t).toNatTrans.app y
  let u := (c.hom.as.app t).toNatTrans.app y
  let v := (c.hom.as.app t).toNatTrans.app ((k'.app t).toFunctor.obj y)
  have H := congrArg (fun i => (i.hom.as.app t).toNatTrans.app y) hπ
  have J := congrArg (fun i => (i.hom.as.app t).toNatTrans.app x) hc
  have T := (c.hom.as.app t).toNatTrans.naturality f
  have gh : g ≫ h = 𝟙 _ := congrArg (fun i => (i.as.app t).toNatTrans.app y) κ.hom_inv_id
  have ui : (c.inv.as.app t).toNatTrans.app y ≫ u = 𝟙 _ :=
    congrArg (fun i => (i.as.app t).toNatTrans.app y) c.inv_hom_id
  change (u ≫ b ≫ 𝟙 _) ≫ P.map g = b' ≫ v ≫ 𝟙 _ at H
  change R.map f ≫ 𝟙 _ = b' at J
  change R.map f ≫ v = u ≫ P.map (M.map f) at T
  change P.map (M.map f ≫ 𝟙 _ ≫ h ≫ 𝟙 _) ≫ 𝟙 _ = b
  erw [Category.comp_id,Category.comp_id,Category.id_comp,P.map_comp]
  erw [Category.comp_id, Category.comp_id, ← J, Category.comp_id, T] at H
  have h' := congrArg (fun i => (c.inv.as.app t).toNatTrans.app y ≫ i) H
  erw [Category.assoc u] at h'
  erw [← Category.assoc, ui, Category.id_comp, ← Category.assoc ((c.inv.as.app t).toNatTrans.app y), ui, Category.id_comp] at h'
  erw [← h', Category.assoc, ← P.map_comp, gh, P.map_id, Category.comp_id]

end HodgeAtoms.Stack
