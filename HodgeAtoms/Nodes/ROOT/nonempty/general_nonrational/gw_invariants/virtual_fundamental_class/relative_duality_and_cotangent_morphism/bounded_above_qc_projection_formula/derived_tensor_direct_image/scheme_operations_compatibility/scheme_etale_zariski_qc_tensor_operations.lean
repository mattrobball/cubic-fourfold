module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_qc_change_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_qc_tensor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.tensor_preserves_qcoh_slice_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentFinitePresentation
import StacksFrontier.AlgebraicGeometry.Stacks.Sheaves.RepresentableQC.ChartCovers
import StacksFrontier.AlgebraicGeometry.Spaces.ChartPseudoCoherentTransport
import StacksFrontier.AlgebraicGeometry.DerivedQCoh.AffineOpensSite
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.derived_change_of_topology_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.SingleHomology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u v w

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation:max "L(" m ")" => ringedToposTotalLeftPullback _ _ m

/-- Over any commutative ring sheaf on a small site, every homology sheaf of the derived
tensor unit (for `derived_monoidal_structure`) is quasi-coherent. -/
private theorem qcHomologyTensorUnit {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{v})]
    [HasWeakSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    [HasSheafify J AddCommGrpCat.{v}]
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{v}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{v}]
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{v}]
    [Limits.HasBinaryProducts C]
    (R : Sheaf J CommRingCat.{v})
    [HasDerivedCategory.{w} (SheafOfModules.{v} (ringCatSheaf R))] :
    ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf R)
      ((DerivedCategory.homologyFunctor _ i).obj (𝟙_ _)) := by
  intro i
  have hfree : ∀ I : Type v, SheafOfModules.isQuasicoherent (ringCatSheaf R)
      (SheafOfModules.free (R := ringCatSheaf R) I) := fun I =>
    (SheafOfModules.presentationOfIsCokernelFree (ι := PEmpty.{v + 1}) (σ := I)
      0 (𝟙 _) (by simp) (Limits.CokernelCofork.IsColimit.ofId _ rfl)).isQuasicoherent
  have hUnit : SheafOfModules.isQuasicoherent (ringCatSheaf R)
      (SheafOfModules.unit (ringCatSheaf R)) :=
    ObjectProperty.IsClosedUnderIsomorphisms.of_iso
      (TauCeti.SheafOfModules.freePUnitIsoUnit (ringCatSheaf R)) (hfree PUnit.{v + 1})
  have eUnit : (𝟙_ (DerivedCategory (SheafOfModules.{v} (ringCatSheaf R)))) ≅
      (DerivedCategory.singleFunctor _ 0).obj (SheafOfModules.unit (ringCatSheaf R)) :=
    (DerivedCategory.quotientCompQhIso _).app
      (HomologicalComplex.tensorUnit _ (ComplexShape.up ℤ))
  have eHom := (DerivedCategory.homologyFunctor _ i).mapIso eUnit
  by_cases hi : i = 0
  · subst hi
    have e0 := eHom ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _
    exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso e0.symm hUnit
  · have hzero1 : Limits.IsZero
        (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
          (SheafOfModules.unit (ringCatSheaf R))).homology i) :=
      HomologicalComplex.isZero_single_obj_homology _ _ _ _ hi
    have eF : ((DerivedCategory.homologyFunctor _ i).obj
          ((DerivedCategory.singleFunctor _ 0).obj
            (SheafOfModules.unit (ringCatSheaf R)))) ≅
        (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
          (SheafOfModules.unit (ringCatSheaf R))).homology i) :=
      (DerivedCategory.homologyFunctorFactors _ i).app _
    have hz : Limits.IsZero ((DerivedCategory.homologyFunctor _ i).obj (𝟙_ _)) :=
      (hzero1.of_iso eF).of_iso eHom
    exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
      (hz.isoZero ≪≫ (TauCeti.SheafOfModules.isZero_free PEmpty.{v + 1}).isoZero.symm).symm
      (hfree PEmpty.{v + 1})

/-- On each scheme, the tensor unit and the derived tensor product preserve quasi-coherent
cohomology on both the universe-lifted Zariski site and the small étale site. -/
@[blueprint "scheme_etale_zariski_qc_tensor_operations"]
theorem schemeEtaleZariskiQcTensorOperations :
    ∀ T : Scheme.{u},
      let Z := fun T : Scheme.{u} => (zariskiLiftedCommRingSheaf.{u,u + 1} T).1
      let E := fun T : Scheme.{u} => structureSheafCommRing (schemeStack T).toSchPseudofunctor
      let QZ := fun (T : Scheme.{u}) (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (Z T)))) =>
        ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (Z T))
          ((DerivedCategory.homologyFunctor _ i).obj K)
      let QE := fun (T : Scheme.{u}) (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (E T)))) =>
        ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (E T))
          ((DerivedCategory.homologyFunctor _ i).obj K)
      QZ T (𝟙_ _) ∧ QE T (𝟙_ _) ∧
        (∀ A B, QZ T A → QZ T B → QZ T (A ⊗ B)) ∧
        (∀ A B, QE T A → QE T B → QE T (A ⊗ B)) := by
  intro T
  constructor
  · exact qcHomologyTensorUnit ((zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
  constructor
  · letI : Limits.HasBinaryProducts
        (AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor) :=
      etaleSite_hasBinaryProducts (schemeStack T)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T))
    exact qcHomologyTensorUnit (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
  let R := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  have hZ : ∀ A B : DerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)),
      (∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf R) ((DerivedCategory.homologyFunctor _ i).obj A)) →
      (∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf R) ((DerivedCategory.homologyFunctor _ i).obj B)) →
      ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf R) ((DerivedCategory.homologyFunctor _ i).obj (A ⊗ B)) := by
    intro A B hA hB i
    let M := SheafOfModules.{u + 1} (ringCatSheaf R)
    letI : MonoidalPreadditive M := TauCeti.SheafOfModules.monoidalPreadditive R
    let KA : CochainComplex M ℤ := DerivedCategory.Q.objPreimage A
    let KB : CochainComplex M ℤ := DerivedCategory.Q.objPreimage B
    obtain ⟨PA⟩ := (FlatKResolution.exists R).1 KA
    obtain ⟨PB⟩ := (FlatKResolution.exists R).1 KB
    haveI : IsIso (DerivedCategory.Q.map PA.toK) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso M PA.toK).2 PA.quasi_iso
    haveI : IsIso (DerivedCategory.Q.map PB.toK) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso M PB.toK).2 PB.quasi_iso
    let eA : DerivedCategory.Q.obj PA.P ≅ A :=
      asIso (DerivedCategory.Q.map PA.toK) ≪≫ DerivedCategory.Q.objObjPreimageIso A
    let eB : DerivedCategory.Q.obj PB.P ≅ B :=
      asIso (DerivedCategory.Q.map PB.toK) ≪≫ DerivedCategory.Q.objObjPreimageIso B
    have hPA : ∀ j : ℤ, (SheafOfModules.isQuasicoherent (ringCatSheaf R)) (PA.P.homology j) := by
      intro j
      exact (SheafOfModules.isQuasicoherent (ringCatSheaf R)).prop_of_iso
        ((DerivedCategory.homologyFunctor M j).mapIso eA.symm ≪≫
          (DerivedCategory.homologyFunctorFactors M j).app PA.P) (hA j)
    have hPB : ∀ j : ℤ, (SheafOfModules.isQuasicoherent (ringCatSheaf R)) (PB.P.homology j) := by
      intro j
      exact (SheafOfModules.isQuasicoherent (ringCatSheaf R)).prop_of_iso
        ((DerivedCategory.homologyFunctor M j).mapIso eB.symm ≪≫
          (DerivedCategory.homologyFunctorFactors M j).app PB.P) (hB j)
    let eTensor : A ⊗ B ≅ DerivedCategory.Q.obj (HomologicalComplex.tensorObj PA.P PB.P) :=
      tensorIso eA.symm eB.symm ≪≫
        HodgeAtoms.ringedSiteDerivedFlatTensorIso R PA.P PB.P
          ⟨PA.kFlat, PA.flat_terms⟩ ⟨PB.kFlat, PB.flat_terms⟩
    haveI : ∀ K L : CochainComplex M ℤ, HomologicalComplex.HasTensor K L :=
      fun K L => inferInstance
    have hT : SheafOfModules.isQuasicoherent (ringCatSheaf R)
        ((HomologicalComplex.tensorObj PA.P PB.P).homology i) :=
      zariskiLiftedQcTensorHomology T PA.P PB.P
        ⟨PA.kFlat, PA.flat_terms⟩ ⟨PB.kFlat, PB.flat_terms⟩ hPA hPB i
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf R)).prop_of_iso
      (((DerivedCategory.homologyFunctor M i).mapIso eTensor ≪≫
        (DerivedCategory.homologyFunctorFactors M i).app
          (HomologicalComplex.tensorObj PA.P PB.P)).symm) hT
  constructor
  · exact hZ
  · intro A B hA hB
    obtain ⟨A', hA', ⟨eA⟩⟩ := exists_qcZariskiLift T A ((DerivedCategory.homologyIn_iff A).mpr hA)
    obtain ⟨B', hB', ⟨eB⟩⟩ := exists_qcZariskiLift T B ((DerivedCategory.homologyIn_iff B).mpr hB)
    let F := L(etaleZariskiRingedToposMorphism T)
    letI : F.Braided := pullback_symmetric_monoidal R
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (etaleZariskiRingedToposMorphism T)
    have hAB := schemeEtaleZariskiQcChangeTopology T (A' ⊗ B')
      (hZ A' B' ((DerivedCategory.homologyIn_iff A').mp hA')
        ((DerivedCategory.homologyIn_iff B').mp hB'))
    have e : F.obj (A' ⊗ B') ≅ A ⊗ B :=
      (Functor.Monoidal.μIso F A' B').symm ≪≫ tensorIso eA eB
    intro i
    exact (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))).prop_of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso e) (hAB i)

end HodgeAtoms.SchemeEtaleZariski
