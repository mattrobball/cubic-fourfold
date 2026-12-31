module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_global_section_order
import all HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_global_section_order
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_global_frame.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_pullback_hom.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback.api.pullback_domain
import StacksFrontier.AlgebraicGeometry.Crystalline.FirstOrderIdealAffine.BaseChangeSplitting
public import Mathlib.CategoryTheory.Comma.Arrow

import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.map_section_arrow_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local irreducible] inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism
  structureSheafCommRing rationalSectionRepresentative.pullback

/-- Pullback of a global representative is represented everywhere by a global
section, isomorphic as an arrow to the ordinary module pullback of the section. -/
theorem pullback_global_section_arrow
    {X Y : StackInGroupoids.{0}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : AlgebraicGeometry.Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' A))
    (F : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
    (s : SheafOfModules.unit _ ⟶ F) :
    let G := (SheafOfModules.restrictScalars.{1} (structureSheafComparison Y).inv).obj F
    let t := restrictScalarsSection Y F s
    let M := rationalSectionPullbackTarget φ hX hY G
    let v := rationalSectionRepresentative.pullback φ hX hY G fPts hfPts hfPtsEq hPullDense
      (rationalSectionRepresentativeOfHom G t)
    let Q := Sheaf.modulePullback.{1} (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism φ hY hX)
    let R := SheafOfModules.restrictScalars.{1} (structureSheafComparison X).inv
    ∃ σ : SheafOfModules.unit (structureSheaf X.toSchPseudofunctor) ⟶ M,
      Nonempty (Arrow.mk σ ≅ Arrow.mk (R.map (Q.map s))) ∧
      ∀ (A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) hA,
        (M.unitHomEquiv σ).val (op A) = v.sectionData.val (op ⟨A, hA⟩) := by
  intro G t M v Q R
  let O := SheafOfModules.unit.{1} (structureSheaf Y.toSchPseudofunctor)
  let B := SheafOfModules.restrictScalars.{1} (structureSheafComparison Y).hom
  let C := SheafOfModules.restrictScalars.{1} (structureSheafComparison Y).inv
  let P := B ⋙ Q ⋙ R
  obtain ⟨e, he⟩ := pullback_global_unit_frame φ hX hY fPts hfPts hfPtsEq hPullDense
  refine ⟨e.hom ≫ P.map t, ?_, ?_⟩
  · have left {D : Type 2} [Category.{1} D] {a b c : D} (i : a ⟶ b) (f : b ⟶ c) [IsIso i] :
        Nonempty (Arrow.mk (i ≫ f) ≅ Arrow.mk f) :=
      ⟨Arrow.isoMk' _ _ (asIso i) (Iso.refl _) (Category.comp_id _).symm⟩
    have ht : Nonempty (Arrow.mk t ≅ Arrow.mk (C.map s)) := by
      unfold t restrictScalarsSection
      dsimp only
      apply left
    obtain ⟨et⟩ := ht
    obtain ⟨ee⟩ := left e.hom (P.map t)
    let ε := (Stacks.SheafOfModules.restrictScalarsAdjunctionOfIso
      (structureSheafComparison Y)).counit
    let ec : Arrow.mk (B.map (C.map s)) ≅ Arrow.mk s :=
      Arrow.isoMk' _ _ (asIso (ε.app (SheafOfModules.unit _))) (asIso (ε.app F)) (ε.naturality s).symm
    obtain ⟨w⟩ := map_section_arrow_iso B (Q ⋙ R) t (C.map s) s et ec
    exact ⟨ee ≪≫ w⟩
  · intro A hA
    let w := rationalSectionRepresentative.pullback φ hX hY O fPts hfPts hfPtsEq hPullDense
      (rationalSectionRepresentativeOfHom O (𝟙 O))
    have hw : w.denseOpen.val = Set.univ := by
      dsimp only [w]
      rw [rationalSectionRepresentative.pullback_domain]
      rfl
    have h := pullback_global_representative_comp φ hX hY O G fPts hfPts hfPtsEq hPullDense
      (𝟙 O) t A
    rw [Category.id_comp] at h
    have ha := he A (fun _ _ _ => by rw [show _ = Set.univ from hw]; trivial)
    exact (congrArg (fun x => (P.map t).val.app (op A) x) ha).trans
      (h (fun _ _ _ => by rw [show _ = Set.univ from hw]; trivial) hA).symm

end HodgeAtoms.Stack
