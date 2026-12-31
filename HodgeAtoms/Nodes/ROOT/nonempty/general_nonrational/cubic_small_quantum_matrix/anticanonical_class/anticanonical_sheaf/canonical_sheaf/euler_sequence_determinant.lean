module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.canonical_sheaf.cubic_ambient_cotangent_fixed_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.canonical_sheaf.cubic_euler_middle_and_unit_fixed_ranks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_determinant_iso.fixed_rank_determinant_short_exact_iso
import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.relative_proj.old_form
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- The restricted Euler sequence identifies the determinant of the ambient cotangent pullback
with the top exterior power of its six-summand middle term. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.canonical_sheaf.euler_determinant.euler_sequence_determinant"]
theorem cubicAmbientCotangentEulerDeterminant
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ A 3)
    (hX : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let H_F := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let X : Scheme := H_F.left
    let P : Scheme := Proj A
    let i : X ⟶ P := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
    let pP : P ⟶ Spec (CommRingCat.of ℂ) :=
      (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) A).hom
    let Ω_P : P.Modules :=
      (letI : P.Over (Spec (CommRingCat.of ℂ)) := ⟨pP⟩; P.relativeDifferentials ℂ)
    let B : X.Modules := (Scheme.Modules.pullback i).obj Ω_P
    let O_X : ℤ → X.Modules := fun k =>
      (Scheme.Modules.pullback i).obj (Proj.twistingSheaf A k)
    let S_X : X.Modules := ∐ fun (_ : Fin 6) => O_X (-1 : ℤ)
    Nonempty ((SheafOfModules.exteriorPower X.sheaf 5).obj B ≅
      (SheafOfModules.exteriorPower X.sheaf 6).obj S_X) := by
  dsimp only
  -- The theorem's structure map is the degree-zero map used by the Euler sequence.
  have hring :
      (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom =
        algebraMap ℂ (A 0) :=
    RingHom.ext fun _ => Subtype.ext rfl
  let pEul : (Proj A) ⟶ Spec (CommRingCat.of ℂ) :=
    Proj.toSpecZero A ≫
      Spec.map (CommRingCat.ofHom
        ((ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom))
  have hcoeff : Proj.toSpecCoeff A = pEul := by
    rw [Proj.toSpecCoeff_def, ← hring]
  have hstruct :
      (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) A).hom = pEul := by
    -- The source of the structure map depends on the object of the slice.
    have homEq {Y Z : Over (Spec (CommRingCat.of ℂ))} (h : Y = Z) : HEq Y.hom Z.hom := by
      cases h
      exact HEq.rfl
    rw [← hcoeff, Proj.toSpecCoeff_def]
    exact eq_of_heq (homEq (relativeProjOverComplex_eq_toSpecZero (MvPolynomial (Fin 6) ℂ) A))
  let Ωthm : (Proj A).Modules :=
    letI : (Proj A).Over (Spec (CommRingCat.of ℂ)) :=
      ⟨(relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) A).hom⟩
    (Proj A).relativeDifferentials ℂ
  let Ωeul : (Proj A).Modules :=
    letI : (Proj A).Over (Spec (CommRingCat.of ℂ)) := ⟨pEul⟩
    (Proj A).relativeDifferentials ℂ
  have hΩ : Ωthm = Ωeul := by
    unfold Ωthm Ωeul
    rw [hstruct]
  let iX : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left ⟶ Proj A :=
    HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
  have hB :
      (Scheme.Modules.pullback iX).obj Ωthm = (Scheme.Modules.pullback iX).obj Ωeul :=
    congrArg (Scheme.Modules.pullback iX).obj hΩ
  -- The two cotangent pullbacks agree, so the Euler-side determinant gives the claim.
  rw [hB]
  -- 0 → B → S_X → O_X → 0 from the restricted Euler sequence.
  have hEul := restricted_euler_sequence F hF hhom hX
  dsimp only at hEul
  -- Sheaf determinant of a short exact sequence of ranks 5, 6, 1 with quotient O_X.
  -- TauCeti.exteriorPower.shortExactEquivOfBasis gives the free-module case only.
  rcases hEul with ⟨ε, ρ, hcomp, _, _, _, iPull, _, hcompX, hshortX⟩
  let X : Scheme := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left
  let B' : X.Modules := (Scheme.Modules.pullback iX).obj Ωeul
  let S' : X.Modules := ∐ fun (_ : Fin 6) =>
    (Scheme.Modules.pullback iX).obj (Proj.twistingSheaf A (-1 : ℤ))
  let O' : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have hRank := cubicAmbientCotangentFixedRank _ iX
  dsimp only at hRank
  rw [hcoeff] at hRank
  rcases hRank with ⟨hBfinite, hBrank⟩
  rcases cubicEulerMiddleAndUnitFixedRanks _ iX with
    ⟨hSfinite, hSrank, hOfinite, hOrank⟩
  let EB : FiniteLocallyFreeSheaf.FixedRank X 5 :=
    ⟨⟨B', hBfinite⟩, hBrank⟩
  let ES : FiniteLocallyFreeSheaf.FixedRank X 6 :=
    ⟨⟨S', hSfinite⟩, hSrank⟩
  let EO : FiniteLocallyFreeSheaf.FixedRank X 1 :=
    ⟨⟨O', hOfinite⟩, hOrank⟩
  let f : EB.obj.obj ⟶ ES.obj.obj := (Scheme.Modules.pullback iX).map ρ ≫ iPull.inv
  let g : ES.obj.obj ⟶ EO.obj.obj :=
    iPull.hom ≫ (Scheme.Modules.pullback iX).map ε ≫
      (Scheme.Modules.pullbackObjUnitIso iX).hom
  have hseq : (ShortComplex.mk f g hcompX).ShortExact := hshortX
  have hdet := fixedRankDeterminantShortExactIso (by norm_num : 6 = 5 + 1)
    EB ES EO f g hcompX hseq
  let detB := (FiniteLocallyFreeSheaf.determinant X 5).obj EB
  let detS := (FiniteLocallyFreeSheaf.determinant X 6).obj ES
  let detO := (FiniteLocallyFreeSheaf.determinant X 1).obj EO
  have hOobj : detO.obj ≅ O' := by
    simpa [detO, EO, O'] using
      (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
        ((FiniteLocallyFreeSheaf.determinantOneIso X).app EO)
  have hO : detO ≅ InvertibleSheaf.trivial X := by
    apply ObjectProperty.isoMk _
    simpa only [detO, EO, O'] using
      (hOobj ≪≫ (InvertibleSheaf.trivialObjIsoUnit X).symm)
  have hTensor : InvertibleSheaf.tensorProduct detB detO ≅ detB :=
    InvertibleSheaf.tensorProductCongrRight (L := detB) hO ≪≫
      InvertibleSheaf.tensorTrivialRightIso detB
  rcases hdet with ⟨eDet⟩
  let eLine : detB ≅ detS := hTensor.symm ≪≫ eDet.symm
  have eModules : @Iso (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) _
      detB.obj detS.obj := {
    hom := eLine.hom.hom
    inv := eLine.inv.hom
    hom_inv_id := by
      exact congrArg (fun f => f.hom) eLine.hom_inv_id
    inv_hom_id := by
      exact congrArg (fun f => f.hom) eLine.inv_hom_id }
  refine ⟨?_⟩
  simpa only [X, iX, B', S', detB, detS, EB, ES,
    FiniteLocallyFreeSheaf.determinant_obj_obj] using eModules

end HodgeAtoms
