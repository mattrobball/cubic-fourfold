module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.families_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.lift_families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.slice_total.families.api

/-! # Total spaces of families in the small stack and in the large groupoids -/

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {n : ℕ}

/-- The total spaces of the families given by a transformation into the small stack of marked
families, read in the large groupoids. -/
theorem exists_familiesTotal_iso {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp (markedCurveStack.{0} n)) :
    let q := Pseudofunctor.CoGrothendieck.map
        (liftStrongTrans.{1} j ≫ markedCurveStackLiftToFamilies n S) ⋙
      coGrothendieckPrecomp (Over.forget S) (markedCurveFamilies.{0} n)
    ∃ ψ : sliceTotalDown j ⋙ familyTotal n ≅ q ⋙ familiesTotal n,
      (∀ x, (familyTotalBase n).app ((sliceTotalDown j).obj x) ≫
          yoneda.map ((sliceTotalDownBase j).hom.app x) =
        ψ.hom.app x ≫ (familiesTotalBase n).app (q.obj x)) ∧
      ∀ i x, (familyTotalMarking n i).app ((sliceTotalDown j).obj x) ≫ ψ.hom.app x =
        yoneda.map ((sliceTotalDownBase j).hom.app x) ≫
          (familiesTotalMarking n i).app (q.obj x) := by
  intro q
  refine sliceTotalDown_cases j (fun G b =>
    ∃ ψ : G ⋙ familyTotal n ≅ q ⋙ familiesTotal n,
      (∀ x, (familyTotalBase n).app (G.obj x) ≫ yoneda.map (b x) =
        ψ.hom.app x ≫ (familiesTotalBase n).app (q.obj x)) ∧
      ∀ i x, (familyTotalMarking n i).app (G.obj x) ≫ ψ.hom.app x =
        yoneda.map (b x) ≫ (familiesTotalMarking n i).app (q.obj x)) ?_
  refine ⟨NatIso.ofComponents (fun x => Iso.refl _) ?_, fun x => ?_, fun i x => ?_⟩
  · intro x y f
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg (fun t => t.hom.iso.hom.1.left.hom ≫ pullback.fst _
      (AlgSpace.ofScheme.map f.base.left).hom) (map_liftToFamilies_fiber j f).symm
  · refine ((congrArg (_ ≫ ·) (yoneda.map_id _)).trans (Category.comp_id _)).trans
      (Eq.trans ?_ (Category.id_comp _).symm)
    exact (familyTotalBase_app n _).trans (familiesTotalBase_app n (q.obj x)).symm
  · refine (Category.comp_id _).trans (Eq.trans ?_
      ((congrArg (· ≫ _) (yoneda.map_id _)).trans (Category.id_comp _)).symm)
    exact (familyTotalMarking_app n i _).trans (familiesTotalMarking_app n i (q.obj x)).symm

end HodgeAtoms.Stack
