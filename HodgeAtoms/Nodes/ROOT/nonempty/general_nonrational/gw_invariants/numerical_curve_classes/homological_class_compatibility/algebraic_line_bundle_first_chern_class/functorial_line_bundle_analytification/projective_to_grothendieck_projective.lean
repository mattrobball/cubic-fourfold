module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.canonical_comparison
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A morphism admitting a closed immersion into finite projective space over its base is Grothendieck-projective. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective"]
theorem projectiveToGrothendieckProjective {X Y : Scheme} (f : X ⟶ Y)
    [IsProjective f] : IsGrothendieckProjective f := by
  obtain ⟨P⟩ := (inferInstance : IsProjective f).nonempty_presentation
  let := P.isClosedImmersion
  let ι := ULift (Fin (P.ambientDimension + 1))
  let c := HodgeAtoms.canonicalProjectiveSpaceBundleComparison ι Y
  let R := ULift ℤ
  have _ : (if true then ι else R) = ι := rfl
  let D := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent Y).obj
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free Y ι).dual
  let E := (MvPolynomial.renameEquiv R
    (Equiv.ulift (α := Fin (P.ambientDimension + 1)))).toRingEquiv
  let φ : MvPolynomial.homogeneousSubmodule ι R →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) R :=
    ⟨E.toRingHom, fun h => h.rename_isHomogeneous⟩
  let ψ : MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) R →+*ᵍ
      MvPolynomial.homogeneousSubmodule ι R :=
    ⟨E.symm.toRingHom, fun h => h.rename_isHomogeneous⟩
  let projIso : Proj (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) R) ≅
      Proj (MvPolynomial.homogeneousSubmodule ι R) :=
    Proj.mapIso φ ψ E.apply_symm_apply E.symm_apply_apply
  let pIso : pullback (terminal.from Y)
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) R))) ≅
      pullback (terminal.from Y)
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule ι R))) :=
    { hom := pullback.map _ _ _ _ (𝟙 Y) projIso.hom (𝟙 _)
        (by apply terminal.hom_ext) (by apply terminal.hom_ext)
      inv := pullback.map _ _ _ _ (𝟙 Y) projIso.inv (𝟙 _)
        (by apply terminal.hom_ext) (by apply terminal.hom_ext)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp [pullback.map]
        · simp [pullback.map]
      inv_hom_id := by
        apply pullback.hom_ext
        · simp [pullback.map]
        · simp [pullback.map] }
  let totalIso : ProjectiveSpace (Fin (P.ambientDimension + 1)) Y ≅
      @Scheme.Modules.projectiveBundle _ D.obj D.property :=
    pIso ≪≫ (Over.forget Y).mapIso c
  have : IsIso totalIso.hom := ⟨totalIso.inv, totalIso.hom_inv_id, totalIso.inv_hom_id⟩
  have hw : c.hom.left ≫ (@Scheme.Modules.projectiveBundleπ _ D.obj D.property) =
      pullback.fst (terminal.from Y)
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule ι R))) :=
    Over.w c.hom
  have hpIso : pIso.hom ≫ pullback.fst (terminal.from Y)
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule ι R))) =
      pullback.fst (terminal.from Y)
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) R))) := by
    simp [pIso, pullback.map]
  refine ⟨⟨D.obj, D.property, ?_, P.immersion ≫ totalIso.hom, inferInstance, ?_⟩⟩
  · exact TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.instIsFiniteTypeOpensCarrierCarrierCommRingCatObjModulesIsFiniteLocallyFree
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free Y ι).dual
  · calc
      (P.immersion ≫ totalIso.hom) ≫ (@Scheme.Modules.projectiveBundleπ _ D.obj D.property)
        = P.immersion ≫ (totalIso.hom ≫ (@Scheme.Modules.projectiveBundleπ _ D.obj D.property)) :=
          Category.assoc _ _ _
      _ = P.immersion ≫ pIso.hom ≫ (c.hom.left ≫ (@Scheme.Modules.projectiveBundleπ _ D.obj D.property)) :=
          congrArg (P.immersion ≫ ·) (Category.assoc _ _ _)
      _ = P.immersion ≫ pIso.hom ≫ pullback.fst (terminal.from Y)
            (terminal.from (Proj (MvPolynomial.homogeneousSubmodule ι R))) := by
          exact congrArg (fun g => P.immersion ≫ pIso.hom ≫ g) hw
      _ = P.immersion ≫ (pIso.hom ≫ pullback.fst (terminal.from Y)
            (terminal.from (Proj (MvPolynomial.homogeneousSubmodule ι R)))) := by
          exact (Category.assoc _ _ _).symm
      _ = P.immersion ≫ ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) Y := by
          exact congrArg (P.immersion ≫ ·) hpIso
      _ = f := P.immersion_toBase

end HodgeAtoms
