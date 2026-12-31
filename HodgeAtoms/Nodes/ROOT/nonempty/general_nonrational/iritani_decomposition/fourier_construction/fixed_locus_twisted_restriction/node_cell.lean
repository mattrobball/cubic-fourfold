module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_mark
public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

open HodgeAtoms.DmSquare

/-- The tautological comparison of the glued node with its base uses
the two specified projection isomorphisms of the left marking. -/
theorem bigJFixed_node_cell {B C D L R : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {γ : StackInGroupoids.Hom D B}
    {l : StackInGroupoids.Hom L D} {r : StackInGroupoids.Hom R D}
    (N : OneNodeFamily (pulledCurves γ q) l r) :
    let u := (N.s.vcomp N.l).vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} γ q)
    ∃ c : Cell(D,B; u.vcomp q,γ), ∀ V t,
      let z := fib[N.s,V].obj t
      let w := fib[N.l,V].obj z
      cellAt c.hom V t = w.iso.inv ≫ fib[γ,V].map
        ((N.overL.inv.as.app V).toNatTrans.app z ≫ (N.sectionL.inv.as.app V).toNatTrans.app t) := by
  intro u
  let k := N.s.vcomp N.l
  let o : Cell(D,D; k.vcomp (pulledCurves γ q),Pseudofunctor.StrongTrans.id D.toSchPseudofunctor) :=
    (Bicategory.associator (B := SchPseudofunctor.{0}) N.s N.l (pulledCurves γ q)) ≪≫ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) N.s N.overL.symm) ≪≫ N.sectionL.symm
  let c : Cell(D,B;u.vcomp q,γ) :=
    (Bicategory.associator (B := SchPseudofunctor.{0}) k (TauCeti.Stack.twoFiberProduct.snd.{1,0} γ q) q) ≪≫
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) k (TauCeti.Stack.twoFiberProduct.iso.{1,0} γ q).symm) ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) k (pulledCurves γ q) γ).symm ≪≫ (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) o γ) ≪≫ (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) γ)
  refine ⟨c,fun V t => ?_⟩
  simp only [c,o,cellAt_trans_hom,cellAt_whiskerLeftIso_hom,cellAt_whiskerRightIso_hom,
    Iso.symm_hom]
  erw [Category.id_comp,Category.id_comp,Category.id_comp,Category.comp_id]
  rfl
end HodgeAtoms.Stack
