module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.spec_algClosed_invertible_iso_unit
import StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.MapOutOfAConstantComplex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- A constant point on a smooth curve gives a trivial marked cotangent line
after arbitrary Deligne-Mumford base change, including non-strict section lifts. -/
theorem trivial_section_of_constant_coordinate
    (K : Type 0) [Field K] [IsAlgClosed K] (X : Scheme.{0})
    (q : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 1 q]
    (z : Spec (CommRingCat.of K) ⟶ X)
    {M P : StackInGroupoids.{0}} (hM : IsDeligneMumford M) (hP : IsDeligneMumford P)
    (s : StackInGroupoids.Hom M (schemeStack (Spec (CommRingCat.of K))))
    (π : StackInGroupoids.Hom P M) (g : StackInGroupoids.Hom P (schemeStack X))
    (cart : IsTwoCartesian g π (HodgeAtoms.schemeStackMap q) s)
    (t : StackInGroupoids.Hom M P) (ht : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.toSchPseudofunctor) (G := (schemeStack X).toSchPseudofunctor))
      (t.vcomp g) (s.vcomp (HodgeAtoms.schemeStackMap z))) :
    Nonempty ((SheafOfModules.restrictScalars.{1} (structureSheafComparison M).inv).obj
      (stackSectionCotangentModule hM hP π t) ≅
        SheafOfModules.unit (structureSheaf M.toSchPseudofunctor)) := by
  let hS := schemeStack_isDeligneMumford (Spec (CommRingCat.of K))
  obtain ⟨e⟩ := section_cotangent_cartesian hS (schemeStack_isDeligneMumford X) hM hP
    (HodgeAtoms.schemeStackMap q) (HodgeAtoms.schemeStackMap z) s π g cart t ht
  obtain ⟨ez⟩ := schemeStackSectionCotangent_iso_unit_of_smooth_spec_algClosed K X q z
  have ep := e ≪≫ (HodgeAtoms.dmModulePullback s hS hM).mapIso ez
  rw [HodgeAtoms.dmModulePullback_def] at ep
  obtain ⟨u⟩ := modulePullback_unitIso
    (structureSheafCommRing (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor)
    (structureSheafCommRing M.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism s hS hM)
  exact ⟨(SheafOfModules.restrictScalars.{1} (structureSheafComparison M).inv).mapIso
    (ep ≪≫ u.symm) ≪≫ Stacks.SheafOfModules.restrictScalarsUnitIso (structureSheafComparison M)⟩

end HodgeAtoms.Stack
