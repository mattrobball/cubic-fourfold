module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (St A).obj ⟨op S⟩
local notation "pt(" e "," S "," x ")" => ((e).hom.as.app ⟨op S⟩).toNatTrans.app x

/-- Every section of an object of the curve model comes from a point
of the universal curve, with its identification over the given base. -/
theorem bigJFixed_prefix_section {n : ℕ} {B C : StackInGroupoids.{0}}
    {q : St C ⟶ St B} {s : St B ⟶ St (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (S : Scheme.{0}) (d : ob(B,S))
    (r : SplitEpi (m.family d).space.hom) :
    ∃ (v : ob(C,S)) (f : (ap(q,S)).obj v ≅ d),
      ((ap(m.c,S)).obj v).val.section_ ≫
        (familyHom (pt(m.comm.symm,S,v))).left ≫ m.familyMap f.hom = r.section_ := by
  have := m.curve_equiv ⟨op S⟩
  have := m.base_equiv ⟨op S⟩
  let L := (ap(m.c,S)).prod' (ap(q.vcomp s,S))
  let K := (ap(m.b,S)).prod' (ap(s,S))
  let y : Curve n S := ⟨(show (sections n S).obj ((ap(m.b,S)).obj d) from r)⟩
  let v := L.objPreimage (y, (ap(s,S)).obj d)
  let e : L.obj v ≅ (y, (ap(s,S)).obj d) := L.objObjPreimageIso _
  let i : K.obj ((ap(q,S)).obj v) ⟶ K.obj d :=
    (pt(m.comm,S,v) ≫ e.hom.1.1, e.hom.2)
  have := B.isGroupoid S
  let f := K.preimage i
  refine ⟨v,asIso f,?_⟩
  have hf : (ap(m.b,S)).map f = pt(m.comm,S,v) ≫ e.hom.1.1 :=
    congrArg (fun a => a.1) (K.map_preimage i)
  have hc : pt(m.comm.symm,S,v) ≫ pt(m.comm,S,v) = 𝟙 _ :=
    congrArg (fun a => (a.as.app ⟨op S⟩).toNatTrans.app v) m.comm.inv_hom_id
  have he : pt(m.comm.symm,S,v) ≫ (ap(m.b,S)).map f = e.hom.1.1 := by
    erw [hf, ← Category.assoc, hc, Category.id_comp]
  have hh := congrArg (fun a => (familyHom a).left) he
  erw [familyHom_comp] at hh
  erw [show (familyHom (pt(m.comm.symm,S,v))).left ≫ m.familyMap (asIso f).hom =
    (familyHom e.hom.1.1).left from hh]
  exact congrArg (fun a => a.section_) e.hom.1.2
end HodgeAtoms.Stack
