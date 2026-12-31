module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_natural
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

open CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "tot(" m "," d "," f ")" => HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map ((d).vcomp (m).b)).map f)

seal stableMapDMRealization in
/-- The target value on the identified marked domain is natural in
the parameter of the family, including changes of the test scheme. -/
theorem bigJFixed_prefix_natural {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n : ℕ}
    {T : PrestableTheory Y n β} (m : T.CurveModel) {Q : StackInGroupoids.{0}}
    (x : St Q ⟶ St M(Y,n,β).X) (d : St Q ⟶ St T.B) (c : x ≫ T.p ≅ d)
    {z w : CoGrothendieck (St Q)} (f : z ⟶ w) :
    tot(m,d,f) ≫ m.domainValue ((ap(x,w.base)).obj w.fiber) (pt(c,w.base,w.fiber)) =
      m.domainValue ((ap(x,z.base)).obj z.fiber) (pt(c,z.base,z.fiber)) := by
  let l := TauCeti.Stack.twoFiberProduct.lift T.p d x (𝟙 _) (c ≪≫ (λ_ d).symm)
  let g := (CoGrothendieck.map l).map f
  let s := TauCeti.Stack.twoFiberProduct.snd.{1,0} T.p d
  have hs : (CoGrothendieck.map s).map g = f := by
    refine CoGrothendieck.Hom.ext _ _ rfl ?_
    change (f.fiber ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = f.fiber ≫ 𝟙 _
    simp only [Category.comp_id]
  have h := m.domainValue_natural d (w := (CoGrothendieck.map l).obj w |>.fiber)
    (w' := (CoGrothendieck.map l).obj z |>.fiber) g
  erw [hs] at h
  have hv (r : CoGrothendieck (St Q)) :
      m.domainValue ((CoGrothendieck.map l).obj r).fiber.fst ((CoGrothendieck.map l).obj r).fiber.iso.hom =
      m.domainValue ((ap(x,r.base)).obj r.fiber) (pt(c,r.base,r.fiber)) :=
    congrArg (fun k => m.domainValue ((ap(x,r.base)).obj r.fiber) k) (Category.comp_id (pt(c,r.base,r.fiber)))
  erw [hv w,hv z] at h
  exact h
end HodgeAtoms.Stack
