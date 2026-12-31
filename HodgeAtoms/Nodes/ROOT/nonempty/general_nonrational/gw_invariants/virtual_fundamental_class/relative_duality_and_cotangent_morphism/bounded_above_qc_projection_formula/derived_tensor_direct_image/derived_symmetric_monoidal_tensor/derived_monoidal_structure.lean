module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure.flat_kflat_quasi_isomorphisms_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.restricted_quotient_localization
public import Mathlib.CategoryTheory.Localization.Composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.subcategory_localization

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
  [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]

/-- The monoidal structure obtained by localizing the native tensor on flat-term
K-flat cochain complexes directly into the existing derived category.
The `HasTensor` synthesis behind the native tensor goes through Mathlib's
`HomologicalComplex.instHasTensorOfHasTensorX` (via `GradedObject.HasTensor`
from the coproducts of sheaves of modules); this file does not depend on the
retired local `sheafOfModules_hasTensor` instance (verified by compiling with
that instance removed). -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure", instance_reducible]
def derived_monoidal_structure :
    MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let K := HomotopyCategory A (ComplexShape.up ℤ)
  let P : ObjectProperty K := fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n)
  let q : CochainComplex A ℤ ⥤ K := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let Pc := P.inverseImage q
  let qp : Pc.FullSubcategory ⥤ P.FullSubcategory :=
    P.lift (Pc.ι ⋙ q) (fun X => X.property)
  let Wh := (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ)).inverseImage Pc.ι
  let W := (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).inverseImage Pc.ι
  let Wk := (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).inverseImage P.ι
  let Lh := P.ι ⋙ DerivedCategory.Qh
  haveI : Pc.IsMonoidal := private_decl% (flat_kflat_monoidal_closure R)
  haveI : W.IsMonoidal := private_decl% (flat_kflat_quasi_isomorphisms_monoidal R)
  haveI : qp.IsLocalization Wh := restricted_quotient_localization R
  haveI : Lh.IsLocalization Wk := (FlatKResolution.subcategory_localization R).2.2
  have hinverts : W.IsInvertedBy (qp ⋙ Lh) := by
    intro X Y f hf
    change IsIso (DerivedCategory.Qh.map (q.map f.hom))
    exact Localization.inverts DerivedCategory.Qh
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) _
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff f.hom).2 hf)
  have hle : Wh ≤ W := by
    intro X Y f hf
    exact homotopyEquivalences_le_quasiIso A (ComplexShape.up ℤ) f.hom hf
  have hmap : Wk ≤ W.map qp := by
    intro X Y f hf
    let Xc : Pc.FullSubcategory := ⟨X.obj.as, X.property⟩
    let Yc : Pc.FullSubcategory := ⟨Y.obj.as, Y.property⟩
    obtain ⟨g, hg⟩ := q.map_surjective f.hom
    let gc : Xc ⟶ Yc := Pc.homMk g
    have hgc : qp.map gc = f := by
      ext
      exact hg
    have hWgc : W gc := by
      apply (HomotopyCategory.quotient_map_mem_quasiIso_iff g).1
      change HomotopyCategory.quasiIso A (ComplexShape.up ℤ) f.hom at hf
      change HomotopyCategory.quasiIso A (ComplexShape.up ℤ) (q.map g)
      rw [hg]
      exact hf
    rw [← hgc]
    exact W.map_mem_map qp gc hWgc
  haveI : (qp ⋙ Lh).IsLocalization W :=
    Functor.IsLocalization.comp qp Lh Wh Wk W hinverts hle hmap
  exact inferInstanceAs
    (MonoidalCategory (LocalizedMonoidal (qp ⋙ Lh) W
      (Iso.refl ((qp ⋙ Lh).obj (𝟙_ Pc.FullSubcategory)))))
