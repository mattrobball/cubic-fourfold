module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.section_family
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.slice_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.slice_total_equivalence

/-!
# Chart points for the stack of a pseudofunctor over a slice
-/

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- A presentation over a slice of the curves with a point gives chart points for the stack on all
schemes of the slice pseudofunctor and for every stack equivalent to the extension of the
presentation. -/
theorem pointSectionCharts_of_sliceInclusion {S : Scheme.{0}} {n : ℕ} (i : Fin n)
    {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (π₀ : U₀ ⟶ M₀.comp catULift.{1}) (σ₀ : M₀.comp catULift.{1} ⟶ U₀)
    (d : M₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n))
    (F₀ : SectionFamily (Pseudofunctor.CoGrothendieck.map π₀)
      (Pseudofunctor.CoGrothendieck.map d ⋙ sliceFamiliesBase S n)
      (Pseudofunctor.CoGrothendieck.map d ⋙ sliceFamiliesTotal S n)
      (Functor.whiskerLeft (Pseudofunctor.CoGrothendieck.map d) (sliceFamiliesTotalBase S n)))
    (κ₀ : Pseudofunctor.CoGrothendieck.map σ₀ ⋙ Pseudofunctor.CoGrothendieck.map π₀ ⟶ 𝟭 _)
    (hκ₀b : ∀ z, (κ₀.app z).base = 𝟙 z.base)
    (hκ₀ : ∀ z, F₀.sec ((Pseudofunctor.CoGrothendieck.map σ₀).obj z) ≫
        (Pseudofunctor.CoGrothendieck.map d ⋙ sliceFamiliesTotal S n).map (κ₀.app z) =
      yoneda.map ((Pseudofunctor.CoGrothendieck.map d ⋙ sliceFamiliesBase S n).map (κ₀.app z)) ≫
        (familiesTotalMarking n i).app ((coGrothendieckPrecomp (Over.forget S)
          (markedCurveFamilies.{0} n)).obj ((Pseudofunctor.CoGrothendieck.map d).obj z)))
    (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (M₀.obj ⟨T⟩))
    (hS : M₀.IsStack (Scheme.fppfTopology.over S)) {U : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U (StackOver.ofSlice M₀ hG hS).X)
    (σ : StackInGroupoids.Hom (StackOver.ofSlice M₀ hG hS).X U)
    (g : (StackOver.ofSlice M₀ hG hS).X.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
    (j iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀))
    (hj : IsSliceInclusion.{1, 0, 0, 1} M₀ j) (hiM : IsSliceInclusion.{1, 0, 0, 1} M₀ iM)
    (jM : M₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp ((sliceExtension M₀).comp catULift.{1}))
    (hjM : ∃ e : ∀ T, jM.app T ≅ (liftStrongTrans.{1} iM).app T,
      ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
        (M₀.comp catULift.{1}).map f ◁ (e b).hom ≫ ((liftStrongTrans.{1} iM).naturality f).hom =
          (jM.naturality f).hom ≫ (e a).hom ▷
            ((Over.forget S).op.toPseudofunctor.comp
              ((sliceExtension M₀).comp catULift.{1})).map f)
    (iU : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U₀))
    (hiU : IsSliceInclusion.{1, 0, 1, 1} U₀ iU)
    (eU : sliceExtension U₀ ⟶ U.toSchPseudofunctor.comp catULift.{1})
    (heU : ∀ T : Scheme.{0}, (eU.app ⟨op T⟩).toFunctor.IsEquivalence)
    (hπ : Nonempty ((iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft eU) ≫
      (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1}
        (F := U.toSchPseudofunctor) (G := sliceExtension M₀) π) ≅ π₀ ≫ jM))
    (hσ : Nonempty (jM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1}
        (F := sliceExtension M₀) (G := U.toSchPseudofunctor) σ) ≅
      σ₀ ≫ (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft eU)))
    (hg : Nonempty (liftStrongTrans.{1}
      (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g) ≫
        markedCurveStackLiftToFamilies n S ≅ d)) :
    Nonempty (pointSectionCharts π σ i g) := by
  have hA : (sliceTotalDown (X := sliceExtension M₀) j).IsEquivalence :=
    sliceTotalDown_isEquivalence hj
  have hB : (sliceTotal (X := U.toSchPseudofunctor)
      (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft eU)).IsEquivalence :=
    sliceTotal_isEquivalence_of_equivalence hiU eU heU
  obtain ⟨e, he⟩ := hjM
  obtain ⟨a, ha⟩ := exists_slice_lift_iso (X := sliceExtension M₀) (j := j) e he
    (isoOfIsSliceInclusion hiM hj)
  exact pointSectionCharts_of_slice i π₀ σ₀ d F₀ κ₀ hκ₀b hκ₀
    (X := (StackOver.ofSlice M₀ hG hS).X) π σ g j jM a ha
    (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft eU) hπ hσ hg

end HodgeAtoms.Stack
