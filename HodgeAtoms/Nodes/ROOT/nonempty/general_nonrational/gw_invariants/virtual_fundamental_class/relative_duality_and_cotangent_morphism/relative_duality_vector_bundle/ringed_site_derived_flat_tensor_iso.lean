module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal

public noncomputable section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

set_option synthInstance.maxSize 512 in
/-- The tensorator of `DerivedCategory.Q` on flat-term K-flat cochain complexes over a ringed site. -/
def ringedSiteDerivedFlatTensorIso.{u, w} {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (K M : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
    letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
    (hK : K.IsKFlat ∧ ∀ i, _root_.Flat R (K.X i)) →
    (hM : M.IsKFlat ∧ ∀ i, _root_.Flat R (M.X i)) →
    (DerivedCategory.Q.obj K ⊗ DerivedCategory.Q.obj M ≅
      DerivedCategory.Q.obj (HomologicalComplex.tensorObj K M)) := by
  intro A hK hM
  letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
  letI : MonoidalCategory (CochainComplex A ℤ) := (SchemeFlatCochain.sourceData R).monoidal
  let S := (SchemeFlatCochain.sourceData R).flatKFlat
  letI : S.IsMonoidal := flat_kflat_monoidal_closure R
  let Q : S.FullSubcategory ⥤ DerivedCategory A := S.ι ⋙ DerivedCategory.Q
  letI : Q.Monoidal := SchemeFlatCochain.quotientMonoidal.{u, w} R
  exact Functor.Monoidal.μIso Q ⟨K, hK⟩ ⟨M, hM⟩

end HodgeAtoms
