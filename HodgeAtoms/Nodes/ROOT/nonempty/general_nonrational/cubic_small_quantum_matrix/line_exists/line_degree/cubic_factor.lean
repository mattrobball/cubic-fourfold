module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.line_degree.structure_map
public import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition.api
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "R6" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => homogeneousSubmodule (Fin 6) ℂ

namespace HodgeAtoms

/-- If a nonzero cubic form `F` lies in the homogeneous ideal `I`, the canonical map
`Proj(R/I) → Proj(R/(F))` composes with the inclusion of the cubic into `P^5` to the canonical
map `Proj(R/I) → P^5`, and all three maps lie over `Spec ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.line_degree.cubic_factor"]
theorem lineDegreeCubicFactor (I : Ideal R6) (hI : Ideal.IsHomogeneous 𝒜 I)
    (F : R6) (hF : F ≠ 0) (hhom : F ∈ 𝒜 3) (hcontain : F ∈ I) :
    let B := TauCeti.GradedAlgebra.quotientPiece 𝒜 I
    letI : GradedRing B := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
    let L := relativeProjOverComplex (R6 ⧸ I) B
    let Xover := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let incX := cubicHypersurfaceInclusion F hF hhom
    let q : 𝒜 →+*ᵍ B :=
      { toRingHom := Ideal.Quotient.mk I
        map_mem := fun {_ _} hx => TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I hx }
    let j : L.left ⟶ Proj 𝒜 := Proj.map q (by
      show (HomogeneousIdeal.irrelevant B).toIdeal ≤
        ((HomogeneousIdeal.irrelevant 𝒜).map q).toIdeal
      rw [HomogeneousIdeal.toIdeal_irrelevant_le]
      intro i hi y hy
      obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).1 hy
      exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi hx))
    let IF : Ideal R6 := Ideal.span {F}
    let BF := TauCeti.GradedAlgebra.quotientPiece 𝒜 IF
    letI : GradedRing BF := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 IF
      (Ideal.homogeneous_span 𝒜 {F} (by
        intro x hx
        rcases hx with rfl
        exact ⟨3, hhom⟩))
    let qX : BF →+*ᵍ B :=
      { toRingHom := Ideal.Quotient.factor ((Ideal.span_singleton_le_iff_mem _).2 hcontain)
        map_mem := fun {_ x} hx => by
          obtain ⟨y, hy, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 IF).1 hx
          rw [Ideal.Quotient.factor_mk]
          exact TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I hy }
    let jX : L.left ⟶ Xover.left := Proj.map qX (by
      show (HomogeneousIdeal.irrelevant B).toIdeal ≤
        ((HomogeneousIdeal.irrelevant BF).map qX).toIdeal
      rw [HomogeneousIdeal.toIdeal_irrelevant_le]
      intro i hi y hy
      obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).1 hy
      have hmem : Ideal.Quotient.mk IF x ∈ HomogeneousIdeal.irrelevant BF :=
        HomogeneousIdeal.mem_irrelevant_of_mem BF hi
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 IF hx)
      have himg := Ideal.mem_map_of_mem qX hmem
      rwa [show qX (Ideal.Quotient.mk IF x) = Ideal.Quotient.mk I x from
        Ideal.Quotient.factor_mk ((Ideal.span_singleton_le_iff_mem _).2 hcontain) x] at himg)
    jX ≫ incX = j ∧ jX ≫ Xover.hom = L.hom ∧ incX ≫ (Proj.toSpecZero 𝒜 ≫
        (Scheme.Spec.mapIso (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).toCommRingCatIso.op).symm.hom) = Xover.hom := by
  intro B L Xover incX q j IF BF qX jX
  letI : GradedRing B := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
  have hIF : Ideal.IsHomogeneous 𝒜 IF := Ideal.homogeneous_span 𝒜 {F} (by
    intro x hx
    rcases hx with rfl
    exact ⟨3, hhom⟩)
  letI : GradedRing BF := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 IF hIF
  let f0 : 𝒜 →+*ᵍ BF :=
    { toRingHom := (Ideal.Quotient.mkₐ ℂ IF).toRingHom
      map_mem := fun {_ _} hx => TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 IF hx }
  have hf0 : HomogeneousIdeal.irrelevant BF ≤ (HomogeneousIdeal.irrelevant 𝒜).map f0 := by
    show (HomogeneousIdeal.irrelevant BF).toIdeal ≤
      ((HomogeneousIdeal.irrelevant 𝒜).map f0).toIdeal
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro i hi y hy
    obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 IF).1 hy
    exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi hx)
  have hinc : incX = Proj.map f0 hf0 := rfl
  have hXhom : Xover.hom = incX ≫ Proj.toSpecCoeff 𝒜 := by
    change («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom = _
    rw [cubicHypersurface_structureMap_eq, scheme_hypersurface_subscheme_ι_eq_proj_map, hinc]
    rfl
  have h1 : jX ≫ incX = j := by
    rw [hinc]
    refine (Proj.map_comp f0 qX hf0 _).symm.trans (AlgebraicGeometry.Proj.map_congr ?_ _ _)
    exact DFunLike.ext _ _ fun x =>
      Ideal.Quotient.factor_mk ((Ideal.span_singleton_le_iff_mem I).2 hcontain) x
  refine ⟨h1, ?_, ?_⟩
  · rw [hXhom, ← Category.assoc, h1]
    exact Proj.map_toSpecCoeff 𝒜 q _ (fun r => rfl)
  · rw [lineDegreeStructureMap (Fin 6) ℂ]
    exact hXhom.symm

end HodgeAtoms
