module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local irreducible] Sheaf.moduleDirectImage inducedEtaleRingedToposMorphism

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- Unfolding equation for `groupAlgebraCoordProj`. -/
theorem groupAlgebraCoordProj_def (Y : StackInGroupoids.{u}) (r : ℕ)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r))
    [DecidableEq (ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)))] :
    groupAlgebraCoordProj Y r χ =
      Limits.Sigma.π
        (fun _ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
          SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
        ⟨χ⟩ := by
  unfold groupAlgebraCoordProj
  apply Limits.Sigma.hom_ext
  intro i
  simp only [Limits.Sigma.ι_π]
  by_cases h : i = ⟨χ⟩ <;> simp [h]

/-- Unfolding equation for `groupAlgebraCoordIncl`. -/
theorem groupAlgebraCoordIncl_def (Y : StackInGroupoids.{u}) (r : ℕ)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    groupAlgebraCoordIncl Y r χ =
      Limits.Sigma.ι
        (fun _ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
          SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
        ⟨χ⟩ := by
  rfl

/-- Unfolding characterization of `SplitTorusProjectionFormulaData.ModuleFormulaMatchesMonomials`. -/
theorem moduleFormulaMatchesMonomials_iff {S : Scheme.{u}} {r : ℕ}
    {Y : StackOver S} {hY : IsDeligneMumford Y.X}
    (pf : SplitTorusProjectionFormulaData r Y hY) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let P := (groupSchemeActionProduct T.X Y).X
    let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
    let p : StackInGroupoids.Hom P Y.X := groupSchemeActionProjectionPseudofunctor T.X Y
    let RX := structureSheafCommRing Y.X.toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism p hY hP
    let L := dmModulePullback p hY hP
    let R := Sheaf.moduleDirectImage φ
    let a : L ⊣ R := dmModulePullbackAdj p hY hP
    SplitTorusProjectionFormulaData.ModuleFormulaMatchesMonomials pf ↔
      ∀ (H : DifferentialStackModules Y.X)
          (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf RX)) H)
          (χ : TauCeti.SplitTorus.characterGroup (Fin r)),
        let LH := L.obj H
        let e : R.obj LH ≅ groupAlgebraSheaf Y.X r ⊗ H :=
          @StackProjectionFormulaData.moduleProjectionIso P Y.X p hY hP (groupAlgebraSheaf Y.X r)
            pf H hH
        let t : LH ⟶ LH :=
          (λ_ LH).inv ≫ (splitTorusMonomialMultiplication Y χ ▷ LH) ≫ (λ_ LH).hom
        let inclusion : H ⟶ R.obj LH :=
          (λ_ H).inv ≫ (groupAlgebraCoordIncl Y.X r χ ▷ H) ≫ e.inv
        inclusion = a.homEquiv H LH t := by
  intro T P hP p RX φ L R a
  exact Iff.rfl

/-- Unfolding characterization of `SplitTorusProjectionFormulaData.DerivedUnitMatchesMonomials`. -/
theorem derivedUnitMatchesMonomials_iff {S : Scheme.{u}} {r : ℕ}
    {Y : StackOver S} {hY : IsDeligneMumford Y.X}
    (pf : SplitTorusProjectionFormulaData r Y hY) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let P := (groupSchemeActionProduct T.X Y).X
    let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
    let p : StackInGroupoids.Hom P Y.X := groupSchemeActionProjectionPseudofunctor T.X Y
    let RX := structureSheafCommRing Y.X.toSchPseudofunctor
    let RP := structureSheafCommRing P.toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism p hY hP
    let Ld := Sheaf.ringedToposTotalLeftPullback RX RP φ
    letI : Ld.Braided := Sheaf.pullback_symmetric_monoidal RX RP φ
    let da := (Sheaf.derivedPullbackDirectImageAdjunction RX RP φ).derivedAdj
    SplitTorusProjectionFormulaData.DerivedUnitMatchesMonomials pf ↔
      ∀ χ : TauCeti.SplitTorus.characterGroup (Fin r),
        let uP := HodgeAtoms.Stack.etaleDerivedTensorUnitIso P
        let uX := HodgeAtoms.Stack.etaleDerivedTensorUnitIso Y.X
        let t := (DerivedCategory.singleFunctor (DifferentialStackModules P) 0).map
          (splitTorusMonomialMultiplication Y χ)
        let d := (Functor.Monoidal.εIso Ld).inv ≫ uP.hom ≫ t ≫ uP.inv
        (DerivedCategory.singleFunctor (DifferentialStackModules Y.X) 0).map
              (groupAlgebraCoordIncl Y.X r χ) ≫ pf.derivedDirectImageUnitIso.inv =
          uX.inv ≫ da.homEquiv _ _ d := by
  exact Iff.rfl

end HodgeAtoms
