module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marks_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.section_map
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections


local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
/-- A marked section in the section stack after base change. -/
theorem bigJFixed_section_marked {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {Q U : StackInGroupoids.{0}} (x : StackInGroupoids.Hom Q (stableMapDMRealization Y n β).X)
    (p : StackInGroupoids.Hom U Q)
    (A : SectionStack (CoGrothendieck.map x ⋙ stableMapCurve Y n β)
      (fun z => stableMapCurveBase ((CoGrothendieck.map x).obj z))
      (fun f => stableMapCurve_isPullback ((CoGrothendieck.map x).map f))
      (U := U.toSchPseudofunctor) p) (j : Fin n) :
    ∃ (r : StackInGroupoids.Hom Q U)
      (_ : Cell(Q,Q; Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor,r.vcomp p)),
      ∀ (S : Scheme.{0}) (w : Q.toSchPseudofunctor.obj ⟨op S⟩),
        (A.point ⟨S,fib[r,⟨op S⟩].obj w⟩).1 =
          (stableMapCurveMark j ((CoGrothendieck.map x).obj
            ((CoGrothendieck.map p).obj ⟨S,fib[r,⟨op S⟩].obj w⟩))).1 := by
  let g := Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor
  let F := CoGrothendieck.map x
  obtain ⟨r,c,h⟩ := A.exists_map_of_sections (F := Q) g
    (fun z => (stableMapCurveMark j (F.obj ((CoGrothendieck.map g).obj z))).1)
    (fun z => (stableMapCurveMark j (F.obj ((CoGrothendieck.map g).obj z))).2)
    (fun f => stableMapCurveMark_natural j (F.map ((CoGrothendieck.map g).map f)))
  refine ⟨r,c,fun S w => ?_⟩
  let u := (CoGrothendieck.ι Q.toSchPseudofunctor S).map ((c.hom.as.app ⟨op S⟩).toNatTrans.app w)
  exact (h S w).symm.trans ((stableMapCurveMark_natural j (F.map u)).trans (Category.id_comp _))

end HodgeAtoms.Stack
