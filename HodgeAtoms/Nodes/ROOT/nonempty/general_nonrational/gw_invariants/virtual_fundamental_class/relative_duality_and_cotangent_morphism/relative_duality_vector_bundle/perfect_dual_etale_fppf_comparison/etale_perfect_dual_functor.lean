module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_dual_tensor

public noncomputable section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

open CategoryTheory Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The derived internal-Hom dual restricted to the full subcategory of
étale-locally perfect objects of the quasi-coherent derived category. -/
@[blueprint "etale_perfect_dual_functor"]
def etalePerfectDual (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X) :
    (etaleLocallyPerfect X.toSchPseudofunctor).FullSubcategoryᵒᵖ ⥤
      (etaleLocallyPerfect X.toSchPseudofunctor).FullSubcategory := by
  let Q := qcDerivedSubcategory X.toSchPseudofunctor
  let P := etaleLocallyPerfect X.toSchPseudofunctor
  let R := structureSheafCommRing X.toSchPseudofunctor
  let A := SheafOfModules.{u + 1} (ringCatSheaf R)
  letI := derivedSheafLocallySmall (ringCatSheaf R)
  letI : HasDerivedCategory.{u + 1} A :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A))
  letI := derived_monoidal_structure R
  letI := derivedSheafMonoidalClosedData R
  let e := etaleDerivedModuleEquivalence X hX
  let H := (P.ι ⋙ Q.ι ⋙ e.functor).op ⋙ (CategoryTheory.MonoidalClosed.internalHom.flip).obj (𝟙_ _) ⋙ e.inverse
  let hP (p : P.FullSubcategoryᵒᵖ) :=
    (etalePerfectDualTensor X hX p.unop.obj p.unop.property).2
  let Hqc := Q.lift H (fun p => (hP p).choose)
  exact P.lift Hqc (fun p => (hP p).choose_spec)

end HodgeAtoms.Stack
