module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.total_tensor_symmetry_axioms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.flat_cochain_localization
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

universe u w

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

/-- The canonical symmetry on the existing localized monoidal structure: totalize the
sheaf symmetry with the Koszul sign, restrict to flat-term K-flat complexes, then localize.
The monoidal structure, unit, associator, and unitors are `derived_monoidal_structure`;
Mathlib's monoidal localization supplies the functorial tensor comparison maps. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor", instance_reducible]
def derived_symmetric_monoidal_tensor
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))] :
    letI := derived_monoidal_structure R
    SymmetricCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let K := HomotopyCategory A (ComplexShape.up ℤ)
  let P : ObjectProperty K := fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n)
  let q : CochainComplex A ℤ ⥤ K := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let Pc := P.inverseImage q
  let qp : Pc.FullSubcategory ⥤ P.FullSubcategory :=
    P.lift (Pc.ι ⋙ q) (fun X => X.property)
  let W := (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).inverseImage Pc.ι
  let Lh := P.ι ⋙ DerivedCategory.Qh
  letI : SymmetricCategory (CochainComplex A ℤ) :=
    { braiding := fun X Y => β_ X Y
      braiding_naturality_right := (sheafTotalTensorSymmetry_axioms R).1
      braiding_naturality_left := (sheafTotalTensorSymmetry_axioms R).2.1
      hexagon_forward := (sheafTotalTensorSymmetry_axioms R).2.2.1
      hexagon_reverse := (sheafTotalTensorSymmetry_axioms R).2.2.2.1
      symmetry := (sheafTotalTensorSymmetry_axioms R).2.2.2.2 }
  haveI : Pc.IsMonoidal := private_decl% (flat_kflat_monoidal_closure R)
  haveI : W.IsMonoidal := private_decl% (flat_kflat_quasi_isomorphisms_monoidal R)
  haveI : (qp ⋙ Lh).IsLocalization W := private_decl% (flatCochainLocalization R)
  change SymmetricCategory (LocalizedMonoidal (qp ⋙ Lh) W
    (Iso.refl ((qp ⋙ Lh).obj (𝟙_ Pc.FullSubcategory))))
  infer_instance
