module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.exponential_zero_form_sheaf_iso
import Mathlib.CategoryTheory.Sites.Sheafification

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The degree-zero holomorphic de Rham sheaf identifies the exponential inclusion
with the rational coefficient inclusion followed by the map to zero-forms. -/
@[blueprint "exponential_inclusion_zero_forms"]
theorem exponentialInclusion_zeroForms
    (Y : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] [T2Space (ComplexPoint Y)]
    [SecondCountableTopology (ComplexPoint Y)] :
    let T := TopCat.of (ComplexPoint Y)
    let c := TopCat.Sheaf.constantFunctor T
    ∃ e : (exponentialSequence d (ComplexPoint Y)).X₂ ≅ holomorphicDeRhamSheaf Y d 0,
      (exponentialSequence d (ComplexPoint Y)).f ≫ e.hom =
        (c.map (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom ≫
          c.map (AddCommGrpCat.ofHom (Int.castRingHom ℚ).toAddMonoidHom)) ≫
        (fieldToComplexConstantSheaf ℚ Y ≫ constantsToHolomorphicDeRhamZeroSheaf Y d) := by
  let T := TopCat.of (ComplexPoint Y)
  let S := exponentialSequence d (ComplexPoint Y)
  let J := Opens.grothendieckTopology T
  let A := AddCommGrpCat.of (ULift.{0} ℤ)
  let Zpre := (Functor.const (Opens T)ᵒᵖ).obj A
  obtain ⟨e, hcanonical⟩ := exponentialZeroFormSheafIso Y d
  refine ⟨e, ?_⟩
  let c := TopCat.Sheaf.constantFunctor T
  let P := presheafToSheaf J AddCommGrpCat
  let coeff : A ⟶ AddCommGrpCat.of ℂ :=
    (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom ≫
      AddCommGrpCat.ofHom (Int.castRingHom ℂ).toAddMonoidHom
  let ψ : Zpre ⟶ holomorphicDeRhamPresheaf Y d 0 :=
    (Functor.const (Opens T)ᵒᵖ).map coeff ≫
      constantsToHolomorphicDeRhamZero Y d
  let targetMap : c.obj A ⟶ holomorphicDeRhamSheaf Y d 0 :=
    ((c.map (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom ≫
      c.map (AddCommGrpCat.ofHom (Int.castRingHom ℚ).toAddMonoidHom)) ≫
      (fieldToComplexConstantSheaf ℚ Y ≫
        constantsToHolomorphicDeRhamZeroSheaf Y d))
  have hconst :
      ((Functor.const (Opens T)ᵒᵖ).map (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom ≫
        (Functor.const (Opens T)ᵒᵖ).map
          (AddCommGrpCat.ofHom (Int.castRingHom ℚ).toAddMonoidHom)) ≫
        (Functor.const (Opens T)ᵒᵖ).map
          (AddCommGrpCat.ofHom (algebraMap ℚ ℂ).toAddMonoidHom) =
      (Functor.const (Opens T)ᵒᵖ).map coeff := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
  have hconstSheaf :
      (c.map (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom ≫
        c.map (AddCommGrpCat.ofHom (Int.castRingHom ℚ).toAddMonoidHom)) ≫
        c.map (AddCommGrpCat.ofHom (algebraMap ℚ ℂ).toAddMonoidHom) =
      P.map ((Functor.const (Opens T)ᵒᵖ).map coeff) := by
    change
      (P.map ((Functor.const (Opens T)ᵒᵖ).map
        (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom) ≫
        P.map ((Functor.const (Opens T)ᵒᵖ).map
          (AddCommGrpCat.ofHom (Int.castRingHom ℚ).toAddMonoidHom))) ≫
        P.map ((Functor.const (Opens T)ᵒᵖ).map
          (AddCommGrpCat.ofHom (algebraMap ℚ ℂ).toAddMonoidHom)) =
        P.map ((Functor.const (Opens T)ᵒᵖ).map coeff)
    rw [← Functor.map_comp, ← Functor.map_comp, hconst]
  have htarget : targetMap = P.map ψ := by
    dsimp [targetMap, ψ, P, c, fieldToComplexConstantSheaf,
      constantsToHolomorphicDeRhamZeroSheaf]
    change
      ((c.map (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom ≫
          c.map (AddCommGrpCat.ofHom (Int.castRingHom ℚ).toAddMonoidHom)) ≫
        (c.map (AddCommGrpCat.ofHom (algebraMap ℚ ℂ).toAddMonoidHom) ≫
          P.map (constantsToHolomorphicDeRhamZero Y d))) =
        P.map ((Functor.const (Opens T)ᵒᵖ).map coeff ≫
          constantsToHolomorphicDeRhamZero Y d)
    calc
      _ = ((c.map (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom ≫
          c.map (AddCommGrpCat.ofHom (Int.castRingHom ℚ).toAddMonoidHom) ≫
          c.map (AddCommGrpCat.ofHom (algebraMap ℚ ℂ).toAddMonoidHom)) ≫
          P.map (constantsToHolomorphicDeRhamZero Y d)) := by
            simp only [Category.assoc]
      _ = _ := by
        simpa only [Category.assoc] using
          congrArg (fun g => g ≫ P.map (constantsToHolomorphicDeRhamZero Y d)) hconstSheaf
      _ = _ := by rw [← Functor.map_comp]
  have hmaps : S.f ≫ e.hom = P.map ψ := by
    change (S.f ≫ e.hom : P.obj Zpre ⟶ holomorphicDeRhamSheaf Y d 0) = P.map ψ
    apply Sheaf.hom_ext_iff.mpr
    apply sheafify_hom_ext J _ _ (holomorphicDeRhamSheaf Y d 0).property
    change toSheafify J Zpre ≫ (S.f ≫ e.hom).hom =
      toSheafify J Zpre ≫ (P.map ψ).hom
    ext U n
    change e.hom.hom.app U
        (S.f.hom.app U ((toSheafify J Zpre).app U n)) =
      (P.map ψ).hom.app U ((toSheafify J Zpre).app U n)
    rw [exponentialSequence_f_on_constant d (ComplexPoint Y) U.unop n]
    change (ConcreteCategory.hom (e.hom.hom.app U))
        (Additive.ofMul (algebraMap ℂ
          ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)).obj.obj U)
          (n.down : ℂ))) = _
    rw [hcanonical U.unop (algebraMap ℂ
      ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)).obj.obj
        U) (n.down : ℂ))]
    have hnat := congrArg (fun α => (α.app U) n) (toSheafify_naturality J ψ)
    change _ = ((toSheafify J Zpre ≫ sheafifyMap J ψ).app U) n
    rw [← hnat]
    change (toSheafify J (holomorphicDeRhamPresheaf Y d 0)).app U
        ((chartEvaluationKernel Y d U 0).mkQ
          (Algebra.DeRham.ofFunction ℂ (OpenHolomorphicFunctions Y d U)
            ((ConcreteCategory.hom
              ((holomorphicStructureSheafHironakaIso (ComplexPoint Y)).hom.hom.app U))
                (algebraMap ℂ
                  ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ)
                    (ComplexPoint Y)).obj.obj U) (n.down : ℂ))))) =
      (toSheafify J (holomorphicDeRhamPresheaf Y d 0)).app U ((ψ.app U) n)
    have hH :
        (ConcreteCategory.hom
          ((holomorphicStructureSheafHironakaIso (ComplexPoint Y)).hom.hom.app U))
          (algebraMap ℂ
            ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ)
              (ComplexPoint Y)).obj.obj U) (n.down : ℂ)) =
        algebraMap ℂ (OpenHolomorphicFunctions Y d U) (n.down : ℂ) := by
      apply ContMDiffMap.ext
      intro x
      simp [holomorphicStructureSheafHironakaIso]
      rfl
    apply congrArg ((toSheafify J (holomorphicDeRhamPresheaf Y d 0)).app U)
    rw [hH]
    simp [ψ, coeff, constantsToHolomorphicDeRhamZero,
      holomorphicFormOfConstant]
    have hcast : (n.down : OpenHolomorphicFunctions Y d U) =
        algebraMap ℂ (OpenHolomorphicFunctions Y d U) (n.down : ℂ) := by
      apply ContMDiffMap.ext
      intro x
      simp
    rw [hcast]
    rw [← Algebra.DeRham.ofConstant_apply]
    rfl
  exact hmaps.trans htarget.symm

end HodgeAtoms
