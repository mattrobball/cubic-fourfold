module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_value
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
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "U(" T ")" => twoFibreProductStack (PrestableTheory.p T) (PrestableTheory.q T)

/-- Evaluation of a stable map on a represented section agrees with
the universal evaluation on the corresponding fibre product object. -/
theorem bigJFixed_prefix_at {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n : ℕ}
    {T : PrestableTheory Y n β} (m : T.CurveModel) (S : Scheme.{0})
    (w : ob(U(T),S)) {d : ob(T.B,S)} (b : (ap(T.p,S)).obj w.fst ⟶ d)
    (f : (ap(T.q,S)).obj w.snd ⟶ d) (r : SplitEpi (m.family d).space.hom)
    (hr : ((ap(m.c,S)).obj w.snd).val.section_ ≫
        (familyHom (pt(m.comm.symm,S,w.snd))).left ≫ m.familyMap f = r.section_)
    (hw : w.iso.hom ≫ f = b) :
    r.section_.hom ≫ m.domainValue w.fst b =
      yoneda.map ((ap(T.theory.F,S)).obj w).down.as := by
  have := T.B.isGroupoid S
  have e : w.iso.inv = f ≫ inv b := by
    apply (cancel_mono b).mp
    erw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← hw, Iso.inv_hom_id_assoc]
  have hp : m.point T.p S w = r.section_ ≫ m.familyMap (inv b) := by
    erw [m.toCurveStackModel.point_eq, ← hr, Category.assoc, Category.assoc]
    have he : m.familyMap w.iso.inv = m.familyMap f ≫ m.familyMap (inv b) := by
      unfold CurveStackModel.familyMap
      erw [e, CategoryTheory.Functor.map_comp, familyHom_comp]
      rfl
    exact congrArg (fun a => ((ap(m.c,S)).obj w.snd).val.section_ ≫
      (familyHom (pt(m.comm.symm,S,w.snd))).left ≫ a) he
  have hv := m.value S w
  erw [hp] at hv
  unfold PrestableTheory.CurveModel.domainValue
  erw [hv, ← Category.assoc r.section_.hom]
end HodgeAtoms.Stack
