module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_orbit
public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Matching sections under reindexing can be compared in both
directions at the same point of an essentially surjective test family. -/
theorem markedChartPairOrbit {C X Y : Type*} [Category* C] [Category* X] [Category* Y]
    (P : C ⥤ X) (Q : C ⥤ Y) [Q.EssSurj] (R : Y ⥤ X) (i : Q ⋙ R ≅ P)
    {F : Xᵒᵖ ⥤ AddCommGrpCat.{1}} {G : Yᵒᵖ ⥤ AddCommGrpCat.{1}}
    (b : R.op ⋙ F ≅ G) {U : X} {V : Y} (u : F.obj (op U)) (v : G.obj (op V))
    (k : R.obj V ≅ U) (h : b.hom.app (op V) (F.map k.hom.op u) = v) :
    let a : P.op ⋙ F ≅ Q.op ⋙ G :=
      Functor.isoWhiskerRight (NatIso.op i) F ≪≫ Functor.isoWhiskerLeft Q.op b
    ∃ (x : C) (r : U ≅ P.obj x) (s : V ≅ Q.obj x),
      a.hom.app (op x) (F.map r.inv.op u) = G.map s.inv.op v ∧
      a.inv.app (op x) (G.map s.inv.op v) = F.map r.inv.op u := by
  intro a
  let x := Q.objPreimage V
  let s : V ≅ Q.obj x := (Q.objObjPreimageIso V).symm
  let r : U ≅ P.obj x := k.symm ≪≫ R.mapIso s ≪≫ i.app x
  have hr : i.hom.app x ≫ r.inv = R.map s.inv ≫ k.hom := by simp [r]
  have hf : F.map (i.hom.app x).op (F.map r.inv.op u) =
      F.map (R.map s.inv).op (F.map k.hom.op u) := by
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp, hr, op_comp,
      F.map_comp, ConcreteCategory.comp_apply]
    rfl
  have ha : a.hom.app (op x) (F.map r.inv.op u) = G.map s.inv.op v := by
    change b.hom.app (op (Q.obj x)) (F.map (i.hom.app x).op (F.map r.inv.op u)) = _
    rw [hf, ← h]
    exact NatTrans.naturality_apply b.hom s.inv.op _
  refine ⟨x,r,s,ha,?_⟩
  rw [← ha, ← ConcreteCategory.comp_apply, a.hom_inv_id_app]
  rfl

end HodgeAtoms.Stack
