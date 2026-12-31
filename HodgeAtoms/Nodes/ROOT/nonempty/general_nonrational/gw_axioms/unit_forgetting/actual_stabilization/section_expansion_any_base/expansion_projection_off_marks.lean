module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.ProjectiveBundle.RankOne
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.curry_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.cokernel_lift_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_bundle_pullback

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

/-- Eliminate the second summand when the second component is an isomorphism. -/
theorem cokernel_biprodLift_iso_fst {C : Type*} [Category* C] [Preadditive C]
    {A B D : C} [HasBinaryBiproducts C] (f : A ⟶ B) (g : A ⟶ D) [IsIso g]
    [HasCokernel (biprod.lift f g)] [HasCokernel (biprod.lift g f)] :
    Nonempty (cokernel (biprod.lift f g) ≅ B) := by
  obtain ⟨e⟩ := cokernel_biprodLift_iso_snd g f
  refine ⟨cokernel.mapIso _ _ (Iso.refl A) (biprod.braiding B D) ?_ ≪≫ e⟩
  apply biprod.hom_ext <;> simp

/-- With no markings the expansion sheaf of an effective Cartier divisor is invertible. -/
theorem expansionSheaf_isInvertible_top {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : I.IsEffectiveCartier) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (expansionSheaf X I ⊤) := by
  let L : InvertibleSheaf X := ⟨I.sheaf, hI.isInvertible_sheaf⟩
  have hL := L.dual.property
  rw [InvertibleSheaf.dual_obj] at hL
  have hi : IsIso (idealDualSection (⊤ : X.IdealSheafData)) := by
    rw [idealDualSection_def]
    exact isIso_curry_rightUnitor_comp_of_isIso (C := X.Modules)
      (⊤ : X.IdealSheafData).sheafι
  rw [expansionSheaf_def, expansionSheafMap_def]
  obtain ⟨e⟩ := cokernel_biprodLift_iso_fst (C := X.Modules)
    (idealDualSection I) (idealDualSection (⊤ : X.IdealSheafData))
  exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso e.symm hL

/-- The projection of the expansion is an isomorphism over a flat chart which misses the markings and
on which the section is an effective Cartier divisor. -/
theorem expansionProjection_isIso_off_marks {C U : Scheme.{u}} (I J : C.IdealSheafData)
    [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    (t : U ⟶ C) [Flat t] (hI : (I.comap t).IsEffectiveCartier) (ht : J.comap t = ⊤) :
    IsIso (pullback.snd (projectiveBundle.projection C (expansionSheaf C I J)) t) := by
  have hK := (Scheme.IdealSheafData.isEffectiveCartier_top U).isInvertible_sheaf
  have hL := hI.isInvertible_sheaf
  have hKt := Scheme.Modules.isFinitePresentation_of_isInvertible (⊤ : U.IdealSheafData).sheaf
  have hLt := Scheme.Modules.isFinitePresentation_of_isInvertible (I.comap t).sheaf
  obtain ⟨q, sq⟩ := expansionSheaf_projectiveBundle_isPullback t I J (I.comap t) ⊤ rfl ht
  have hi := expansionSheaf_isInvertible_top (I.comap t) hI
  have hp : IsIso (projectiveBundle.projection U (expansionSheaf U (I.comap t) ⊤)) :=
    projectiveBundle.isIso_projection_of_isInvertible
  rw [← sq.isoPullback_inv_snd]
  infer_instance

end HodgeAtoms.Stack
