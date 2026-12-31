module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.restricted_quotient_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.subcategory_localization

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u w

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

/-- The composite from flat-term K-flat cochain complexes through the flat K-flat homotopy subcategory into the existing derived category is a localization at quasi-isomorphisms. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.flat_cochain_localization"]
theorem flatCochainLocalization
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))] :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let K := HomotopyCategory A (ComplexShape.up ℤ)
    let P : ObjectProperty K := fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n)
    let q : CochainComplex A ℤ ⥤ K := HomotopyCategory.quotient A (ComplexShape.up ℤ)
    let Pc := P.inverseImage q
    let qp : Pc.FullSubcategory ⥤ P.FullSubcategory :=
      P.lift (Pc.ι ⋙ q) (fun X => X.property)
    let W := (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).inverseImage Pc.ι
    (qp ⋙ (P.ι ⋙ DerivedCategory.Qh)).IsLocalization W := by
  intro A K P q Pc qp W
  let Wh := (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ)).inverseImage Pc.ι
  let Wk := (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).inverseImage P.ι
  let Lh := P.ι ⋙ DerivedCategory.Qh
  have : qp.IsLocalization Wh := restricted_quotient_localization R
  have : Lh.IsLocalization Wk := (FlatKResolution.subcategory_localization R).2.2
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
  exact Functor.IsLocalization.comp qp Lh Wh Wk W hinverts hle hmap
