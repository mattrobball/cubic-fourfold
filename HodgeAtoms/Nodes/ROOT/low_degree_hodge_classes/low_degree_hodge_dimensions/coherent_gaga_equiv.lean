module

public meta import HodgeAtoms.Blueprint.Attr
public import Oka.Analytification.GAGA.CohomologyComparisonLinear
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Field.ULift
public import Oka.AlgebraicGeometry.Modules.AffineVanishing
public import Oka.Analytification.GAGA.ComparisonAdditive
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.scheme_lft_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module
import Oka.Analytification.GAGA.ProjectiveGAGA
import Oka.AlgebraicGeometry.Modules.Coherent
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_gaga_equiv.base_module_agree

@[expose] public section

open AlgebraicGeometry CategoryTheory HodgeAtoms
open TauCeti.AlgebraicGeometry.Scheme.Modules _root_.AlgebraicGeometry.Scheme.Modules
open ComplexAnalytic

namespace HodgeAtoms

/-- The GAGA comparison map `Hᵠ(X, F) → Hᵠ(X^an, F^an)` (Oka, `ComplexAnalytic.gagaMap`) as a map
linear for TauCeti's base-induced `ℂ`-action on the algebraic side; linearity is Oka's
`ComplexAnalytic.gagaMap_smul` read through
`cohomologyBaseModule_smul_eq_H_map`. -/
private noncomputable def gagaBaseLinearMap (X : Over (Spec (CommRingCat.of ℂ)))
    (hLFT : LocallyOfFiniteType X.hom) (F : X.left.Modules) (q : ℕ) :
    letI : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
    letI := AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left F q
    Cohomology F q →ₗ[ℂ] LocallyRingedSpace.H
      ((ComplexAnalytic.analytificationModules (schemeLFTOfOverComplex X hLFT)).obj
        (F : SheafOfModules.{0}
          (schemeLFTOfOverComplex X hLFT).obj.left.toLocallyRingedSpace.ringSheaf)) q :=
  letI : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
  letI := AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left F q
  { toFun := ComplexAnalytic.gagaMap (schemeLFTOfOverComplex X hLFT) F q
    map_add' := map_add _
    map_smul' := fun c x =>
      (congrArg (ComplexAnalytic.gagaMap (schemeLFTOfOverComplex X hLFT) F q)
        (cohomologyBaseModule_smul_eq_H_map X hLFT F q c x)).trans <|
      (congrArg (ComplexAnalytic.gagaMap (schemeLFTOfOverComplex X hLFT) F q)
        ((LocallyRingedSpace.H.smul_def
            (M := (F : SheafOfModules.{0}
              (schemeLFTOfOverComplex X hLFT).obj.left.toLocallyRingedSpace.ringSheaf))
            (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex X hLFT) c) x).symm.trans
          (ComplexAnalytic.SchemeLFTℂ.smul_H_def
            (X := schemeLFTOfOverComplex X hLFT) c x).symm)).trans <|
      (ComplexAnalytic.gagaMap_smul (X := schemeLFTOfOverComplex X hLFT) F c x) }

/-- The underlying function of `gagaBaseLinearMap` is that of Oka's `ComplexAnalytic.gagaMapₗ`. -/
private theorem gagaBaseLinearMap_coe (X : Over (Spec (CommRingCat.of ℂ)))
    (hLFT : LocallyOfFiniteType X.hom) (F : X.left.Modules) (q : ℕ) :
    ⇑(gagaBaseLinearMap X hLFT F q) =
      ⇑(ComplexAnalytic.gagaMapₗ (X := schemeLFTOfOverComplex X hLFT)
        (F : SheafOfModules.{0}
          (schemeLFTOfOverComplex X hLFT).obj.left.toLocallyRingedSpace.ringSheaf) q) :=
  rfl

/-- Serre's GAGA-1 (Oka, `ComplexAnalytic.gaga₁`) for a coherent sheaf `F` on a projective scheme
over `ℂ`, as a linear equivalence for TauCeti's base-induced `ℂ`-action whose underlying function
is `ComplexAnalytic.gagaMapₗ`. -/
private theorem exists_gaga_base_linearEquiv (X : Over (Spec (CommRingCat.of ℂ)))
    (hLFT : LocallyOfFiniteType X.hom) (F : X.left.Modules) (q : ℕ)
    (hProj : ComplexAnalytic.IsProjectiveℂ (schemeLFTOfOverComplex X hLFT))
    [hCoh : SheafOfModules.IsCoherent (F : SheafOfModules.{0}
      (schemeLFTOfOverComplex X hLFT).obj.left.toLocallyRingedSpace.ringSheaf)] :
    letI : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
    letI := AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left F q
    ∃ e : Cohomology F q ≃ₗ[ℂ] LocallyRingedSpace.H
        ((ComplexAnalytic.analytificationModules (schemeLFTOfOverComplex X hLFT)).obj
          (F : SheafOfModules.{0}
            (schemeLFTOfOverComplex X hLFT).obj.left.toLocallyRingedSpace.ringSheaf)) q,
      ⇑e = ⇑(ComplexAnalytic.gagaMapₗ (X := schemeLFTOfOverComplex X hLFT)
        (F : SheafOfModules.{0}
          (schemeLFTOfOverComplex X hLFT).obj.left.toLocallyRingedSpace.ringSheaf) q) := by
  letI : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
  letI := AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left F q
  have hb : Function.Bijective ⇑(gagaBaseLinearMap X hLFT F q) := by
    rw [gagaBaseLinearMap_coe]
    exact @ComplexAnalytic.gaga₁ _ hProj _ hCoh q
  exact ⟨LinearEquiv.ofBijective _ hb, by
    funext x
    rw [LinearEquiv.ofBijective_apply]
    exact congrFun (gagaBaseLinearMap_coe X hLFT F q) x⟩

/-- For a smooth projective integral scheme `X` over `ℂ`, the canonical GAGA comparison maps
`H^q(X, O_X) → H^q(X^an, O_X^an)` and `H^q(X, Ω¹_X) → H^q(X^an, (Ω¹_X)^an)`
(with the algebraic domain read as TauCeti cohomology with the base-induced `ℂ`-action)
are `ℂ`-linear isomorphisms: the asserted linear equivalence has forward map
`ComplexAnalytic.gagaMapₗ` for each sheaf. -/
@[blueprint "coherent_gaga_equiv"]
theorem coherent_gaga_equiv
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (hLFT : LocallyOfFiniteType X.hom) (q : ℕ) :
    letI : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
    let Y := schemeLFTOfOverComplex X hLFT
    let O : SheafOfModules.{0} Y.obj.left.toLocallyRingedSpace.ringSheaf :=
      SheafOfModules.unit X.left.ringCatSheaf
    let Ω : SheafOfModules.{0} Y.obj.left.toLocallyRingedSpace.ringSheaf :=
      X.left.relativeDifferentials ℂ
    letI : Module ℂ (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) q) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
        (SheafOfModules.unit X.left.ringCatSheaf) q
    letI : Module ℂ (Cohomology (X.left.relativeDifferentials ℂ) q) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
        (X.left.relativeDifferentials ℂ) q
    (∃ e : Cohomology (SheafOfModules.unit X.left.ringCatSheaf) q ≃ₗ[ℂ]
        LocallyRingedSpace.H ((ComplexAnalytic.analytificationModules Y).obj O) q,
      ⇑e = ⇑(ComplexAnalytic.gagaMapₗ (X := Y) O q)) ∧
      (∃ e : Cohomology (X.left.relativeDifferentials ℂ) q ≃ₗ[ℂ]
        LocallyRingedSpace.H ((ComplexAnalytic.analytificationModules Y).obj Ω) q,
      ⇑e = ⇑(ComplexAnalytic.gagaMapₗ (X := Y) Ω q)) := by
  letI : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
  haveI := hLFT
  haveI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  haveI : Smooth (X.left ↘ Spec (.of ℂ)) := ‹Smooth X.hom›
  have hProj := scheme_lft_projective X hLFT
  haveI hO : SheafOfModules.IsCoherent (SheafOfModules.unit X.left.ringCatSheaf :
      SheafOfModules.{0}
        (schemeLFTOfOverComplex X hLFT).obj.left.toLocallyRingedSpace.ringSheaf) :=
    Scheme.isCoherent_unit X.left
  haveI hΩ : SheafOfModules.IsCoherent (X.left.relativeDifferentials ℂ :
      SheafOfModules.{0}
        (schemeLFTOfOverComplex X hLFT).obj.left.toLocallyRingedSpace.ringSheaf) := by
    have hfl := TauCeti.AlgebraicGeometry.isFiniteLocallyFree_relativeDifferentials ℂ X.left
    have : (X.left.relativeDifferentials ℂ).IsFinitePresentation := hfl.2
    exact qc_finite_type_is_coherent_module (X := X.left) (X.left.relativeDifferentials ℂ)
  exact ⟨exists_gaga_base_linearEquiv X hLFT _ q hProj,
    exists_gaga_base_linearEquiv X hLFT _ q hProj⟩

end HodgeAtoms
