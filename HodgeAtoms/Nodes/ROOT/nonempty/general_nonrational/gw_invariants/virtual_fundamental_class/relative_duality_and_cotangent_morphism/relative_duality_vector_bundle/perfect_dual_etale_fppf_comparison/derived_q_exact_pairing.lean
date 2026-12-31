module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms

universe u w

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})
  [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]

/-- The exact pairing in the derived category induced by an exact pairing of K-flat cochain
complexes with flat terms: the image of the pairing under the localization functor on flat-term
K-flat complexes, with its localization monoidal structure. -/
@[no_expose, instance_reducible]
def derivedQExactPairing
    (X Y : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    (hXk : CochainComplex.IsKFlat X) (hXf : ∀ n, Flat R (X.X n))
    (hYk : CochainComplex.IsKFlat Y) (hYf : ∀ n, Flat R (Y.X n))
    (p : ExactPairing X Y) :
    letI := derived_monoidal_structure R
    ExactPairing (DerivedCategory.Q.obj X) (DerivedCategory.Q.obj Y) := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
  letI : MonoidalCategory (CochainComplex A ℤ) := (SchemeFlatCochain.sourceData R).monoidal
  let S := (SchemeFlatCochain.sourceData R).flatKFlat
  letI : S.IsMonoidal := flat_kflat_monoidal_closure R
  let F : S.FullSubcategory ⥤ DerivedCategory A := S.ι ⋙ DerivedCategory.Q
  letI : F.Monoidal := SchemeFlatCochain.quotientMonoidal.{u, w} R
  let Xc : S.FullSubcategory := ⟨X, hXk, hXf⟩
  let Yc : S.FullSubcategory := ⟨Y, hYk, hYf⟩
  letI : ExactPairing Xc Yc := {
    coevaluation' := S.homMk p.coevaluation'
    evaluation' := S.homMk p.evaluation'
    coevaluation_evaluation' := by
      apply ObjectProperty.hom_ext
      exact p.coevaluation_evaluation'
    evaluation_coevaluation' := by
      apply ObjectProperty.hom_ext
      exact p.evaluation_coevaluation'
  }
  exact F.mapExactPairing Xc Yc

/-- The unit comparison of the localization functor on flat-term K-flat complexes is the
canonical identification of the derived tensor unit with the image of the cochain tensor unit. -/
private theorem quotientMonoidal_η :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
    letI : MonoidalCategory (CochainComplex A ℤ) := (SchemeFlatCochain.sourceData R).monoidal
    let S := (SchemeFlatCochain.sourceData R).flatKFlat
    letI : S.IsMonoidal := flat_kflat_monoidal_closure R
    let F : S.FullSubcategory ⥤ DerivedCategory A := S.ι ⋙ DerivedCategory.Q
    letI : F.Monoidal := SchemeFlatCochain.quotientMonoidal.{u, w} R
    let unitIso : 𝟙_ (DerivedCategory A) ≅
        DerivedCategory.Q.obj (HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)) :=
      (DerivedCategory.quotientCompQhIso A).app
        (HomologicalComplex.tensorUnit A (ComplexShape.up ℤ))
    Functor.OplaxMonoidal.η F = unitIso.inv := by
  intro A S F unitIso
  exact Category.comp_id _

/-- The evaluation of the derived pairing: the localization tensor isomorphism, then the image
of the cochain evaluation, then the canonical identification of the tensor units. -/
theorem derivedQExactPairing_evaluation
    (X Y : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    (hXk : CochainComplex.IsKFlat X) (hXf : ∀ n, Flat R (X.X n))
    (hYk : CochainComplex.IsKFlat Y) (hYf : ∀ n, Flat R (Y.X n))
    (p : ExactPairing X Y) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
    letI := derived_monoidal_structure R
    let ev : HomologicalComplex.tensorObj Y X ⟶
        HomologicalComplex.tensorUnit A (ComplexShape.up ℤ) := p.evaluation'
    let unitIso : 𝟙_ (DerivedCategory A) ≅
        DerivedCategory.Q.obj (HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)) :=
      (DerivedCategory.quotientCompQhIso A).app
        (HomologicalComplex.tensorUnit A (ComplexShape.up ℤ))
    (derivedQExactPairing R X Y hXk hXf hYk hYf p).evaluation' =
      (ringedSiteDerivedFlatTensorIso R Y X ⟨hYk, hYf⟩ ⟨hXk, hXf⟩).hom ≫
        DerivedCategory.Q.map ev ≫ unitIso.inv := by
  intro A ev unitIso
  letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
  have hμ := ringedSiteDerivedFlatTensorIso_hom R Y X ⟨hYk, hYf⟩ ⟨hXk, hXf⟩
  have hη := quotientMonoidal_η R
  refine Eq.trans ?_
    (congrArg₂ (fun a b => a ≫ DerivedCategory.Q.map ev ≫ b) hμ hη.symm).symm
  letI : MonoidalCategory (CochainComplex A ℤ) := (SchemeFlatCochain.sourceData R).monoidal
  let S := (SchemeFlatCochain.sourceData R).flatKFlat
  letI : S.IsMonoidal := flat_kflat_monoidal_closure R
  let F : S.FullSubcategory ⥤ DerivedCategory A := S.ι ⋙ DerivedCategory.Q
  letI : F.Monoidal := SchemeFlatCochain.quotientMonoidal.{u, w} R
  let Xc : S.FullSubcategory := ⟨X, hXk, hXf⟩
  let Yc : S.FullSubcategory := ⟨Y, hYk, hYf⟩
  letI : ExactPairing Xc Yc := {
    coevaluation' := S.homMk p.coevaluation'
    evaluation' := S.homMk p.evaluation'
    coevaluation_evaluation' := by
      apply ObjectProperty.hom_ext
      exact p.coevaluation_evaluation'
    evaluation_coevaluation' := by
      apply ObjectProperty.hom_ext
      exact p.evaluation_coevaluation'
  }
  exact Functor.mapExactPairing_evaluation (F := F) Xc Yc

/-- An exact pairing of K-flat cochain complexes with flat terms, for the native total tensor,
maps to an exact pairing in the derived category with the derived tensor product. -/
@[blueprint "derived_q_exact_pairing"]
theorem derivedQ_exactPairing
    (X Y : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    (hXk : CochainComplex.IsKFlat X) (hXf : ∀ n, Flat R (X.X n))
    (hYk : CochainComplex.IsKFlat Y) (hYf : ∀ n, Flat R (Y.X n))
    (p : ExactPairing X Y) :
    letI := derived_monoidal_structure R
    Nonempty (ExactPairing (DerivedCategory.Q.obj X) (DerivedCategory.Q.obj Y)) :=
  ⟨derivedQExactPairing R X Y hXk hXf hYk hYf p⟩

end HodgeAtoms
