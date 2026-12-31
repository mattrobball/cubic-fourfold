module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.canonical_projective_basechange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.polynomial_coefficients_proj_comparison
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The standard-coordinate isomorphism over `T` between projective space and the
projective bundle of the dual of the finite free sheaf, obtained by base change from
the standard dual basis over the spectrum of the integers. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.canonical_comparison"]
def canonicalProjectiveSpaceBundleComparison (ι : Type u) [Finite ι] (T : Scheme.{u}) :
    let D := (FiniteLocallyFreeSheaf.toQuasicoherent T).obj
      (FiniteLocallyFreeSheaf.free T ι).dual
    Over.mk (ProjectiveSpace.toBase ι T) ≅
      Over.mk (@Scheme.Modules.projectiveBundleπ T D.obj D.property) := by
  intro D
  let R := ULift.{u} ℤ
  let Z : Scheme.{u} := Spec (CommRingCat.of R)
  let τ : T ⟶ Z := specULiftZIsTerminal.from T
  let Dℤ := (FiniteLocallyFreeSheaf.toQuasicoherent Z).obj
    (FiniteLocallyFreeSheaf.free Z ι).dual
  let F : Z.Modules := Dℤ.obj
  let G : T.Modules := D.obj
  letI : F.IsQuasicoherent := Dℤ.property
  letI : G.IsQuasicoherent := D.property
  let dZ := TauCeti.SheafOfModules.dualFreeIso (R := Z.sheaf) ι
  let dT := TauCeti.SheafOfModules.dualFreeIso (R := T.sheaf) ι
  let φ : G ≅ (Scheme.Modules.pullback τ).obj F :=
    dT ≪≫ (SheafOfModules.pullbackObjFreeIso τ.toRingCatSheafHom ι).symm ≪≫
      (Scheme.Modules.pullback τ).mapIso dZ.symm
  -- The chart condition selects the base-change isomorphism induced by φ.
  let data := existsUnique_projectiveBundleBaseChange_chartCanonical τ F G φ
  let e := Classical.choose (Classical.choose_spec data)
  have he : e.hom ≫ pullback.snd F.projectiveBundleπ τ = G.projectiveBundleπ :=
    (Classical.choose_spec (Classical.choose_spec data)).1.1
  -- Transport the standard free basis to the dual over Spec ℤ.
  letI := Fintype.ofFinite ι
  let evZ := (SheafOfModules.evaluation Z.ringCatSheaf (op (⊤ : Z.Opens))).mapIso dZ.symm
  let free : Z.Modules := SheafOfModules.free (R := Z.ringCatSheaf) ι
  let freeBasis : Module.Basis ι Γ(Z, ⊤) Γ(free, ⊤) :=
    TauCeti.SheafOfModules.freeBasis (R := Z.sheaf) ι (op ⊤)
  let dualSections : Γ(free, ⊤) ≃ₗ[Γ(Z, ⊤)] Γ(F, ⊤) :=
    evZ.toLinearEquiv
  let b := freeBasis.map dualSections
  let gamma : Γ(Z, ⊤) ≃+* R := (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv
  let seed : Proj (MvPolynomial.homogeneousSubmodule ι R) ≅ F.projectiveBundle :=
    (polynomialCoefficientsProjComparison R Γ(Z, ⊤) ι gamma.symm).symm ≪≫
      affineBundleBasisComparison Z F ι b
  -- Replace Spec ℤ and its projective bundle by the cospan defining ProjectiveSpace.
  let zIso : Z ≅ ⊤_ Scheme.{u} := specULiftZIsTerminal.uniqueUpToIso terminalIsTerminal
  have h : IsPullback G.projectiveBundleπ
      (e.hom ≫ pullback.fst F.projectiveBundleπ τ ≫ seed.inv)
      (terminal.from T)
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule ι R))) :=
    (IsPullback.of_hasPullback F.projectiveBundleπ τ).flip.of_iso
      e.symm (Iso.refl T) seed.symm zIso
      (by simpa using (Iso.eq_inv_comp e).2 he)
      (by simp)
      (by apply terminal.hom_ext)
      (by apply terminal.hom_ext)
  let comp : G.projectiveBundle ≅ ProjectiveSpace ι T := h.isoPullback
  exact (Over.isoMk comp h.isoPullback_hom_fst).symm

end HodgeAtoms
