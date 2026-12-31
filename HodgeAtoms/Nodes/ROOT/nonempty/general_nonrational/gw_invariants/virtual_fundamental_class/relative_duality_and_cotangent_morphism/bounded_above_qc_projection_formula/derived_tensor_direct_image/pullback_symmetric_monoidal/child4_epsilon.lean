module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_epsilon_comm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure.flat_kflat_monoidal_closure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_functor

@[expose] public section

open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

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

/-- Fix a universe w, and let C and D be small categories in Type w, with Grothendieck topologies J on C and K on D. Assume [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})], [HasWeakSheafify J AddCommGrpCat.{w}] and [J.WEqualsLocallyBijective AddCommGrpCat.{w}], and the same three hypotheses for K: [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})], [HasWeakSheafify K AddCommGrpCat.{w}] and [K.WEqualsLocallyBijective AddCommGrpCat.{w}]. Let R be a sheaf of commutative rings on (C, J), S a sheaf of commutative rings on (D, K), and φ a morphism of ringed topoi RingedToposMorphism R S, that is, a morphism from (Sh(D,K), S) to (Sh(C,J), R). Assume that SheafOfModules(ringCatSheaf R) and SheafOfModules(ringCatSheaf S) both carry derived-category localizations in the universe w, as witnessed by HasDerivedCategory.{w} instances for these two module categories.

Then the unit comparison morphism 𝟙_ _ ⟶ (flatKFlatCochainPullback R S φ).obj (𝟙_ _) on flat-term K-flat cochain complexes is induced in degree zero by the ordinary pullback unit map. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_epsilon"]
noncomputable def flatKFlatCochainPullbackEpsilon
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
    𝟙_ PcS.FullSubcategory ⟶
      (flatKFlatCochainPullback R S φ).obj (𝟙_ PcR.FullSubcategory) :=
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
  letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
  ObjectProperty.homMk
    (HomologicalComplex.mkHomFromSingle
      (Functor.LaxMonoidal.ε (modulePullback R S φ) ≫
        (modulePullback R S φ).map
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
            (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).inv)
      (private_decl% (flatKFlatCochainPullbackEpsilonComm R S φ)))

end CategoryTheory.Sheaf
