module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.chart_lift
public section
namespace HodgeAtoms.Stack
open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans
variable {D : Type*} [Category* D] {U M S Y B : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{0,1}}
  {π : U ⟶ M} {g : S ⟶ M} {k : Y ⟶ U} {f : Y ⟶ S}

theorem projection_cell_lifted (sq : TwoCartesianSquareAt π g k f)
    (p q : M ⟶ B) (δ : π ≫ p ≅ π ≫ q) (T : LocallyDiscrete Dᵒᵖ)
    (h : ∀ (x y : Y.obj T) (a : (f.app T).toFunctor.obj x ⟶ (f.app T).toFunctor.obj y),
      let r := (sq.comm.hom.as.app T).toNatTrans.app x ≫ (g.app T).toFunctor.map a ≫
        (sq.comm.inv.as.app T).toNatTrans.app y
      (p.app T).toFunctor.map r ≫ (δ.hom.as.app T).toNatTrans.app ((k.app T).toFunctor.obj y) =
        (δ.hom.as.app T).toNatTrans.app ((k.app T).toFunctor.obj x) ≫ (q.app T).toFunctor.map r)
    (x y : U.obj T) (a : (π.app T).toFunctor.obj x ≅ (π.app T).toFunctor.obj y)
    (t : S.obj T) (e : (π.app T).toFunctor.obj y ≅ (g.app T).toFunctor.obj t) :
    (p.app T).toFunctor.map a.hom ≫ (δ.hom.as.app T).toNatTrans.app y =
      (δ.hom.as.app T).toNatTrans.app x ≫ (q.app T).toFunctor.map a.hom := by
  obtain ⟨z,i,j,hi⟩ := square_lift_obj sq T x t (a ≪≫ e)
  obtain ⟨w,l,m,hl⟩ := square_lift_obj sq T y t e
  let F := (π.app T).toFunctor
  let G := (g.app T).toFunctor
  let P := (p.app T).toFunctor
  let Q := (q.app T).toFunctor
  let d : F ⋙ P ⟶ F ⋙ Q := (δ.hom.as.app T).toNatTrans
  have nat {x y : U.obj T} (b : x ≅ y) :
      P.map (F.mapIso b).inv ≫ d.app x ≫ Q.map (F.mapIso b).hom = d.app y := by
    have hb : P.map (F.map b.hom) ≫ d.app y = d.app x ≫ Q.map (F.map b.hom) :=
      d.naturality b.hom
    change P.map (F.map b.inv) ≫ d.app x ≫ Q.map (F.map b.hom) = _
    rw [← hb, ← Functor.map_comp_assoc, ← Functor.map_comp, b.inv_hom_id, F.map_id,
      P.map_id, Category.id_comp]
  have H := h z w (j.hom ≫ m.inv)
  dsimp only at H
  have he : F.map i.hom ≫ a.hom ≫ F.map l.inv =
      (sq.comm.hom.as.app T).toNatTrans.app z ≫ G.map (j.hom ≫ m.inv) ≫
        (sq.comm.inv.as.app T).toNatTrans.app w := by
    let c : (k ≫ π).app T ≅ (f ≫ g).app T :=
      ⟨sq.comm.hom.as.app T, sq.comm.inv.as.app T,
        congrArg (fun b => b.as.app T) sq.comm.hom_inv_id,
        congrArg (fun b => b.as.app T) sq.comm.inv_hom_id⟩
    let C := Cat.Hom.toNatIso c
    change F.map i.hom ≫ a.hom ≫ e.hom = (C.app z).hom ≫ G.map j.hom at hi
    change F.map l.hom ≫ e.hom = (C.app w).hom ≫ G.map m.hom at hl
    change _ = (C.app z).hom ≫ G.map (j.hom ≫ m.inv) ≫ (C.app w).inv
    apply (cancel_mono (F.map l.hom ≫ e.hom)).mp
    conv => rhs; rw [hl]
    erw [G.map_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, ← G.map_comp, m.inv_hom_id, G.map_id,
      Category.comp_id, ← F.map_comp_assoc, l.inv_hom_id, F.map_id, Category.id_comp]
    exact hi
  have v := (projection_cell_conjugate P Q (F.mapIso i) (F.mapIso l)
    (d.app _) (d.app _) a.hom)
  rw [nat i, nat l] at v
  apply v.mpr
  change P.map (F.map i.hom ≫ a.hom ≫ F.map l.inv) ≫ _ = _ ≫ Q.map (F.map i.hom ≫ a.hom ≫ F.map l.inv)
  rw [he]
  exact H

end HodgeAtoms.Stack
