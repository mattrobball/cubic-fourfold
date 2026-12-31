module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child6_braided

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [local instance]
  derived_monoidal_structure
  derived_symmetric_monoidal_tensor
  flatCochainLocalization
  flatKFlatCochainPullbackMonoidal
  totalLeftPullbackFlatKFlatLifting

/-- For every morphism of small ringed topoi φ:(Sh(D,K),S)→(Sh(C,J),R) with ordinary module pullback from ringed_topos_module_pullback and total left derived pullback Lφ* from ringed_topos_total_left_pullback, construct on that very functor Lφ*:D(Mod(R))→D(Mod(S)) its strong symmetric monoidal structure for the derived tensors of derived_symmetric_monoidal_tensor. The unit and tensor comparison isomorphisms are induced by the ordinary pullback unit and tensor maps on flat-term K-flat resolutions; their coherence axioms and compatibility with symmetry are proved by localization. This construction does not assume a monoidal structure on Lφ* or any projection formula. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal", instance_reducible]
noncomputable def pullback_symmetric_monoidal
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    (ringedToposTotalLeftPullback R S φ).Braided :=
  let AR := SheafOfModules.{w} (ringCatSheaf R)
  let AS := SheafOfModules.{w} (ringCatSheaf S)
  let PR : ObjectProperty (HomotopyCategory AR (ComplexShape.up ℤ)) :=
    fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n)
  let qR : CochainComplex AR ℤ ⥤ HomotopyCategory AR (ComplexShape.up ℤ) :=
    HomotopyCategory.quotient AR (ComplexShape.up ℤ)
  let PcR := PR.inverseImage qR
  let qpR : PcR.FullSubcategory ⥤ PR.FullSubcategory :=
    PR.lift (PcR.ι ⋙ qR) (fun X => X.property)
  let LhR := PR.ι ⋙ DerivedCategory.Qh
  let LR := qpR ⋙ LhR
  let WR := (HomologicalComplex.quasiIso AR (ComplexShape.up ℤ)).inverseImage PcR.ι
  let PS : ObjectProperty (HomotopyCategory AS (ComplexShape.up ℤ)) :=
    fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n)
  let qS : CochainComplex AS ℤ ⥤ HomotopyCategory AS (ComplexShape.up ℤ) :=
    HomotopyCategory.quotient AS (ComplexShape.up ℤ)
  let PcS := PS.inverseImage qS
  let qpS : PcS.FullSubcategory ⥤ PS.FullSubcategory :=
    PS.lift (PcS.ι ⋙ qS) (fun X => X.property)
  let LhS := PS.ι ⋙ DerivedCategory.Qh
  let LS := qpS ⋙ LhS
  let WS := (HomologicalComplex.quasiIso AS (ComplexShape.up ℤ)).inverseImage PcS.ι
  let _ : PcR.IsMonoidal := private_decl% (flat_kflat_monoidal_closure R)
  let _ : WR.IsMonoidal := private_decl% (flat_kflat_quasi_isomorphisms_monoidal R)
  let _ : LR.Monoidal :=
    inferInstanceAs (Localization.Monoidal.toMonoidalCategory LR WR (Iso.refl _)).Monoidal
  let _ : PcS.IsMonoidal := private_decl% (flat_kflat_monoidal_closure S)
  let _ : WS.IsMonoidal := private_decl% (flat_kflat_quasi_isomorphisms_monoidal S)
  let _ : LS.Monoidal :=
    inferInstanceAs (Localization.Monoidal.toMonoidalCategory LS WS (Iso.refl _)).Monoidal
  let _ : (ringedToposTotalLeftPullback R S φ).Monoidal :=
    Localization.Monoidal.functorMonoidalOfComp LR WR
      (ringedToposTotalLeftPullback R S φ)
      (flatKFlatCochainPullback R S φ ⋙ LS)
  { toMonoidal := inferInstance
    braided := private ringedToposTotalLeftPullback_braided R S φ }

end CategoryTheory.Sheaf
