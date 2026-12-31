module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.projective_analytification_complex_points_homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.LocallyFree
import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf_public.holomorphicFormSheaf
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.FintypeCat

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- GAGA for global holomorphic forms, nonvanishing form: let `V` be a smooth projective complex
variety (`SmoothProjectiveComplexVariety`) of relative dimension `m` over `ℂ` and `p` a natural
number. Its complex points carry a Hausdorff second-countable complex manifold structure of
dimension `m`. If it carries a nonzero global holomorphic `p`-form (a nonzero section over the
whole space), then the sheaf `Ω^p_{V/ℂ} = ⋀^p Ω¹_{V/ℂ}` of algebraic `p`-forms has a nonzero
section over the whole space. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic"]
theorem holomorphicFormAlgebraic (V : SmoothProjectiveComplexVariety) (m p : ℕ)
    [SmoothOfRelativeDimension m V.structureMap] :
    haveI : SecondCountableTopology (ComplexPoint V.over) :=
      AlgebraicGeometry.ComplexPoint.secondCountableTopology V.over
    ∀ s : (HodgeAtoms.holomorphicFormSheaf m p (ComplexPoint V.over)).val.obj
        (op (⊤ : Opens (ComplexPoint V.over))), s ≠ 0 →
      ∃ t : (((SheafOfModules.exteriorPower V.scheme.sheaf p).obj
          (letI : V.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨V.structureMap⟩
           V.scheme.relativeDifferentials ℂ)).val.obj
          (op (⊤ : Opens V.scheme))), t ≠ 0 := by
  let _ : V.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨V.structureMap⟩
  let _ : Smooth (V.scheme ↘ Spec (CommRingCat.of ℂ)) := V.smooth
  let _ : SecondCountableTopology (ComplexPoint V.over) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology V.over
  intro s hs
  let Ω := (SheafOfModules.exteriorPower V.scheme.sheaf p).obj
    (V.scheme.relativeDifferentials ℂ)
  have hfl := SheafOfModules.isFiniteLocallyFree_exteriorPower (V.scheme.relativeDifferentials ℂ) p
    (TauCeti.AlgebraicGeometry.isFiniteLocallyFree_relativeDifferentials ℂ V.scheme)
  have : Ω.IsFinitePresentation := hfl.2
  have hΩ : SheafOfModules.IsCoherent Ω := qc_finite_type_is_coherent_module (X := V.scheme) Ω
  have hLFT : LocallyOfFiniteType V.over.hom := inferInstance
  let T := schemeLFTOfOverComplex V.over hLFT
  obtain ⟨P⟩ := V.projective.nonempty_presentation
  have hY : «def.projective_variety» V.scheme V.structureMap := ⟨V.isIntegral, V.projective⟩
  have hG : Function.Bijective (ComplexAnalytic.gagaMap T Ω 0) :=
    («ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections»
      (Y := V.over) hY P Ω).1 hΩ
  obtain ⟨e, he⟩ := projectiveAnalytificationComplexPointsHomeomorph V.over hLFT
  obtain ⟨i⟩ := smoothAnalytificationModulesOnComplexPoints V.over m hLFT e he Ω
  let iTop := ((sheafToPresheaf _ AddCommGrpCat).mapIso i).app (op ⊤)
  let _ : IsIso (canonicalSheafAnalytificationMap V.over m p) :=
    (canonicalSheafAnalytification V.over m p).1
  let forms := ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).mapIso
    (asIso (canonicalSheafAnalytificationMap V.over m p))).app (op ⊤)
  let sections := ((LocallyRingedSpace.H.equiv₀ Ω).symm.trans
    (AddEquiv.ofBijective (ComplexAnalytic.gagaMap T Ω 0) hG)).trans
    ((LocallyRingedSpace.H.equiv₀ ((ComplexAnalytic.analytificationModules T).obj Ω)).trans
      (iTop ≪≫ forms).addCommGroupIsoToAddEquiv)
  exact ⟨sections.symm s, (map_ne_zero_iff sections.symm sections.symm.injective).2 hs⟩

end HodgeAtoms
