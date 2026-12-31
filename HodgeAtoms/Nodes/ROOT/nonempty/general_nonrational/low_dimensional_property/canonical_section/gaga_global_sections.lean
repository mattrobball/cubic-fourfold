module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.closed_subscheme_analytification.child3
public import HodgeAtoms.Nodes.def.projective_variety
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Hironaka.AnalyticSpace.ClosedSubspace
public import Oka.Analytification.GAGA.CohomologyComparisonLinear
import Oka.Analytification.GAGA.ProjectiveGAGA
import Hironaka.Algebra.Proj.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Basic
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open scoped Manifold ContDiff ChangeOfRings

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Let `X` be a projective variety over `ℂ` (integral and `IsProjective`) and `F` a coherent
algebraic sheaf on `X`. The natural analytification map
`H^0(X, F) → H^0(Xᵃⁿ, Fᵃⁿ)`, where `Xᵃⁿ` is the projective analytification of `X` from the
presentation `P` and the map is the comparison morphism `Xᵃⁿ → X`'s `cohomologyMap` in degree `0`,
is an isomorphism of complex vector spaces: it is bijective, `ℂ`-linear, and given by a
`ℂ`-linear equivalence in degree `0`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections"]
theorem «ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections»
    {Y : Over (Spec (CommRingCat.of ℂ))}
    (hX : «def.projective_variety» Y.left Y.hom)
    (P : ProjectiveSpace.Presentation Y.hom)
    (F : SheafOfModules Y.left.toLocallyRingedSpace.ringSheaf) :
    letI : IsProjective Y.hom := hX.2
    let hP : SheafOfModules.IsCoherent P.immersion.ker.toModules :=
      @HodgeAtoms.closed_immersion_kernel_ideal_coherent P.ambientDimension Y.left P.immersion P.isClosedImmersion
    have hlft : LocallyOfFiniteType (Over.mk Y.hom).hom := by
      have := P.isClosedImmersion
      change LocallyOfFiniteType Y.hom
      rw [← P.immersion_toBase]
      infer_instance
    let QP : ComplexAnalytic.AnalyticSpace :=
      ComplexAnalytic.analytification.obj (schemeLFTOfOverComplex (Over.mk Y.hom) hlft)
    let h_mor : QP.toLocallyRingedSpace ⟶ Y.left.toLocallyRingedSpace :=
      (ComplexAnalytic.analytificationπ (schemeLFTOfOverComplex (Over.mk Y.hom) hlft)).left
    let α : ℂ →+* Y.left.toLocallyRingedSpace.presheaf.obj (op ⊤) :=
      AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections ℂ Y.left
    let β : ℂ →+* QP.toLocallyRingedSpace.presheaf.obj (op ⊤) :=
      h_mor.globalSectionsRingHom.comp α
    letI : Module ℂ (AlgebraicGeometry.LocallyRingedSpace.H F 0) :=
      Module.compHom _ α
    letI : Module ℂ (AlgebraicGeometry.LocallyRingedSpace.H (h_mor.pullbackModules.obj F) 0) :=
      Module.compHom _ β
    (SheafOfModules.IsCoherent F → Function.Bijective (h_mor.cohomologyMap F 0)) ∧
    (SheafOfModules.IsCoherent F → ∀ (z : ℂ)
      (x : AlgebraicGeometry.LocallyRingedSpace.H F 0),
      h_mor.cohomologyMap F 0 (z • x) = z • h_mor.cohomologyMap F 0 x) ∧
    (SheafOfModules.IsCoherent F →
      (∃ e : AlgebraicGeometry.LocallyRingedSpace.H F 0 ≃ₗ[ℂ]
        AlgebraicGeometry.LocallyRingedSpace.H (h_mor.pullbackModules.obj F) 0,
        ∀ x : AlgebraicGeometry.LocallyRingedSpace.H F 0, e x = h_mor.cohomologyMap F 0 x)) := by
  intro _ hlft QP h_mor α β
  let _ : Module ℂ (AlgebraicGeometry.LocallyRingedSpace.H F 0) := Module.compHom _ α
  let _ : Module ℂ (AlgebraicGeometry.LocallyRingedSpace.H (h_mor.pullbackModules.obj F) 0) :=
    Module.compHom _ β
  let X := schemeLFTOfOverComplex (Over.mk Y.hom) hlft
  have hProj : ComplexAnalytic.IsProjectiveℂ X := by
    -- Identify Oka's polynomial Proj with the relative projective space in P.
    let n := P.ambientDimension
    let ι := Fin (n + 1)
    let R := ULift.{0} ℤ
    let K := ULift.{0} ℂ
    let c : R →+* K := (Int.castRingHom K).comp ULift.ringEquiv.toRingHom
    let hR : IsTerminal (Spec (CommRingCat.of R)) := specULiftZIsTerminal
    let t : Spec (CommRingCat.of R) ≅ ⊤_ Scheme := hR.uniqueUpToIso terminalIsTerminal
    let e : Spec (CommRingCat.of ℂ) ≅ Spec (CommRingCat.of K) :=
      Scheme.Spec.mapIso (ULift.ringEquiv : K ≃+* ℂ).toCommRingCatIso.op
    let T := (ComplexAnalytic.projectiveSpace.{0} n).obj.hom
    let h := @Proj.isPullback_projMap ι R _ K _ c.toAlgebra
    let pb := h.of_iso'
      (P' := (ComplexAnalytic.projectiveSpace.{0} n).obj.left)
      (fst' := T ≫ e.inv)
      (snd' := @Proj.projMap ι R _ K _ c.toAlgebra)
      (f' := terminal.from (Spec (CommRingCat.of ℂ)))
      (g' := terminal.from (Proj (MvPolynomial.homogeneousSubmodule ι R)))
      (Iso.refl _) e (Iso.refl _) t.symm
      (by
        simp only [Iso.refl_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rfl)
      (by simp) (hR.hom_ext _ _) (hR.hom_ext _ _)
    let j : (ComplexAnalytic.projectiveSpace.{0} n).obj.left ≅
        _root_.ProjectiveSpace ι (Spec (CommRingCat.of ℂ)) := pb.isoPullback
    let i : Y.left ⟶ (ComplexAnalytic.projectiveSpace.{0} n).obj.left :=
      P.immersion ≫ j.inv
    have hi : IsClosedImmersion i :=
      @IsClosedImmersion.comp _ _ _ P.immersion j.inv P.isClosedImmersion inferInstance
    refine ⟨n, ObjectProperty.homMk (Over.homMk i ?_), hi⟩
    have hProjection : j.inv ≫ T ≫ e.inv = _root_.ProjectiveSpace.toBase ι
        (Spec (CommRingCat.of ℂ)) := pb.isoPullback_inv_fst
    change i ≫ T = Y.hom ≫ e.hom
    apply (cancel_mono e.inv).mp
    calc
      (i ≫ T) ≫ e.inv = i ≫ (T ≫ e.inv) := Category.assoc _ _ _
      _ = P.immersion ≫ (j.inv ≫ T ≫ e.inv) := Category.assoc _ _ _
      _ = Y.hom := (congrArg (P.immersion ≫ ·) hProjection).trans P.immersion_toBase
      _ = (Y.hom ≫ e.hom) ≫ e.inv := by simp
  have hBij (hF : SheafOfModules.IsCoherent F) : Function.Bijective (h_mor.cohomologyMap F 0) :=
    @ComplexAnalytic.gaga₁ X hProj F hF 0
  have hSmul (z : ℂ) (x : AlgebraicGeometry.LocallyRingedSpace.H F 0) :
      h_mor.cohomologyMap F 0 (z • x) = z • h_mor.cohomologyMap F 0 x :=
    h_mor.cohomologyMap_smul F (α z) x
  refine ⟨hBij, fun _ => hSmul, ?_⟩
  intro hF
  let f : AlgebraicGeometry.LocallyRingedSpace.H F 0 →ₗ[ℂ]
      AlgebraicGeometry.LocallyRingedSpace.H (h_mor.pullbackModules.obj F) 0 :=
    { toFun := h_mor.cohomologyMap F 0
      map_add' := map_add _
      map_smul' := hSmul }
  exact ⟨LinearEquiv.ofBijective f (hBij hF), fun _ => rfl⟩

end HodgeAtoms

end
