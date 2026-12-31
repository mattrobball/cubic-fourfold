module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_lax_laws

@[expose] public section

open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- For every morphism of small ringed topoi φ : (Sh(D,K),S) → (Sh(C,J),R) with small sites (C,J) and (D,K) satisfying [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})], [HasWeakSheafify J AddCommGrpCat.{w}], [J.WEqualsLocallyBijective AddCommGrpCat.{w}] and the same three for K, and assuming that the two categories of sheaves of modules SheafOfModules(ringCatSheaf R) and SheafOfModules(ringCatSheaf S) both carry derived-category localizations in the universe w of the sites (the [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))] and [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] instances), construct the strong monoidal functor structure (flatKFlatCochainPullback R S φ).Monoidal on the flat-term K-flat cochain pullback functor. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4", instance_reducible]
noncomputable def flatKFlatCochainPullbackMonoidal
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    let PcR := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
    let PcS := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    (flatKFlatCochainPullback R S φ).Monoidal := by
  let PcR := ObjectProperty.inverseImage
    (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
      CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
    (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
  let PcS := ObjectProperty.inverseImage
    (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) =>
      CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n))
    (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
  letI : PcR.IsMonoidal := private_decl% (flat_kflat_monoidal_closure R)
  letI : PcS.IsMonoidal := private_decl% (flat_kflat_monoidal_closure S)
  let laws := private_decl% (flatKFlatCochainPullbackLaxLaws R S φ)
  letI : (flatKFlatCochainPullback R S φ).LaxMonoidal :=
    { ε := flatKFlatCochainPullbackEpsilon R S φ
      μ := flatKFlatCochainPullbackMu R S φ
      μ_natural_left := laws.1
      μ_natural_right := laws.2.1
      associativity := laws.2.2.1
      left_unitality := laws.2.2.2.1
      right_unitality := laws.2.2.2.2.1 }
  haveI : IsIso (Functor.LaxMonoidal.ε (flatKFlatCochainPullback R S φ)) :=
    laws.2.2.2.2.2.1
  haveI : ∀ X Y, IsIso (Functor.LaxMonoidal.μ (flatKFlatCochainPullback R S φ) X Y) :=
    laws.2.2.2.2.2.2
  exact Functor.Monoidal.ofLaxMonoidal (flatKFlatCochainPullback R S φ)

end CategoryTheory.Sheaf
