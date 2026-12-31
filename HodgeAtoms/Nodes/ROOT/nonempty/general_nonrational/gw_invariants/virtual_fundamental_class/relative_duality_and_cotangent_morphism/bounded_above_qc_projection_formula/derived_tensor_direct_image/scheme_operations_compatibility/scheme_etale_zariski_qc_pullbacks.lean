module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_coefficient_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_unit_preserves_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_counit
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.zariski_lifted_qc_of_cartesian_affine_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.flat_k_resolution_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift_pullback
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

local notation:max "L(" m ")" => ringedToposTotalLeftPullback _ _ m

private theorem zariskiPullbackCochainRestrictionBaseChange_isIso
    {X S : Scheme.{u}} (f : X ⟶ S)
    [MonoidalPreadditive (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1))]
    (P : CochainComplex
      (SheafOfModules.{u + 1}
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) ℤ)
    (hK : P.IsKFlat)
    (hFlat : ∀ n, Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (P.X n))
    (hQC : ∀ j, SheafOfModules.isQuasicoherent
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1) (P.homology j))
    (V V' : X.Opens) (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (hle : V' ≤ V)
    (i : ℤ) :
    letI : (modulePullback
      (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Additive :=
        (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso
          (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).choose
    let P' := ((modulePullback
      (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P
    IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u + 1, u + 1, 0}
      (P'.homology i).val ((AsSmall.equiv.functor.map (homOfLE hle)).op)) := by
  intro P'
  haveI : ∀ (K L : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) ℤ),
      HomologicalComplex.HasTensor K L := fun K L => inferInstance
  exact zariskiLifted_isIso_restrictionBaseChange_of_isQuasicoherent (P'.homology i)
    (zariskiPullbackHomology_isQuasicoherent f P hK hFlat hQC i) V V' hV hV' hle

/-- For any morphism of schemes, derived pullback along either its universe-lifted Zariski
morphism or its induced étale morphism preserves quasi-coherent cohomology. -/
@[blueprint "scheme_etale_zariski_qc_pullbacks"]
theorem schemeEtaleZariskiQcPullbacks {X S : Scheme.{u}} (f : X ⟶ S) :
    let hX : IsDeligneMumford (schemeStack X) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS : IsDeligneMumford (schemeStack S) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let fZ := zariskiLiftedRingedToposMorphism.{u,u + 1} f
    let fE := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    let Z := fun T : Scheme.{u} => (zariskiLiftedCommRingSheaf.{u,u + 1} T).1
    let E := fun T : Scheme.{u} => structureSheafCommRing (schemeStack T).toSchPseudofunctor
    let QZ := fun (T : Scheme.{u}) (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (Z T)))) =>
      ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (Z T))
        ((DerivedCategory.homologyFunctor _ i).obj K)
    let QE := fun (T : Scheme.{u}) (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (E T)))) =>
      ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (E T))
        ((DerivedCategory.homologyFunctor _ i).obj K)
    (∀ K, QZ S K → QZ X (L(fZ).obj K)) ∧
      (∀ K, QE S K → QE X (L(fE).obj K)) := by
  intro hX hS fZ fE Z E QZ QE
  have changeTopologyQC (T : Scheme.{u}) :
      ∀ K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (Z T))),
        (∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (Z T))
          ((DerivedCategory.homologyFunctor _ i).obj K)) →
        ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (E T))
          ((DerivedCategory.homologyFunctor _ i).obj
            ((ringedToposTotalLeftPullback (Z T) (E T)
              (etaleZariskiRingedToposMorphism T)).obj K)) := by
    intro K hK
    let Y := (schemeStack T).toSchPseudofunctor
    let MZ := SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} T)
    let ME := SheafOfModules.{u + 1} (structureSheaf Y)
    let NZ := SheafOfModules.{u + 1} (ringCatSheaf (Z T))
    let NE := SheafOfModules.{u + 1} (ringCatSheaf (E T))
    letI : HasDerivedCategory MZ := HasDerivedCategory.standard MZ
    letI : HasDerivedCategory ME := HasDerivedCategory.standard ME
    letI : HasDerivedCategory.{u + 1} NZ := inferInstance
    letI : HasDerivedCategory.{u + 1} NE := inferInstance
    let A := etaleZariskiDerivedAdjunction T
    let P := ringedToposTotalLeftPullback (Z T) (E T)
      (etaleZariskiRingedToposMorphism T)
    obtain ⟨eZ, eE, _, _, hQZ, hQE, hComp⟩ :=
      schemeEtaleZariskiDerivedCoefficientTransport T
    obtain ⟨comparison⟩ := hComp
    let B := eZ.inverse.obj K
    have hE : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (Z T))
        ((DerivedCategory.homologyFunctor NZ i).obj (eZ.functor.obj B)) := by
      intro i
      have hIso : (DerivedCategory.homologyFunctor NZ i).obj (eZ.functor.obj B) ≅
          (DerivedCategory.homologyFunctor NZ i).obj K :=
        (DerivedCategory.homologyFunctor NZ i).mapIso (eZ.counitIso.app K)
      exact (SheafOfModules.isQuasicoherent (ringCatSheaf (Z T))).prop_of_iso
        hIso.symm (hK i)
    have hB : ∀ i : ℤ, SheafOfModules.isQuasicoherent
        (zariskiLiftedStructureSheaf.{u, u + 1} T)
        ((DerivedCategory.homologyFunctor MZ i).obj B) := (hQZ B).mpr hE
    have hUnit : HodgeAtoms.Stack.qcDerivedSubcategory Y (A.1.obj B) :=
      etaleZariskiDerivedUnitPreservesQC T B hB
    have hAfterUnit : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (E T))
        ((DerivedCategory.homologyFunctor NE i).obj (eE.functor.obj (A.1.obj B))) :=
      (hQE (A.1.obj B)).mp hUnit
    intro i
    have hAfterComparison : SheafOfModules.isQuasicoherent (ringCatSheaf (E T))
        ((DerivedCategory.homologyFunctor NE i).obj (P.obj (eZ.functor.obj B))) :=
      (SheafOfModules.isQuasicoherent (ringCatSheaf (E T))).prop_of_iso
        ((DerivedCategory.homologyFunctor NE i).mapIso (comparison.app B)) (hAfterUnit i)
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf (E T))).prop_of_iso
      ((DerivedCategory.homologyFunctor NE i).mapIso (P.mapIso (eZ.counitIso.app K)))
      hAfterComparison
  have hZ : ∀ K, QZ S K → QZ X (L(fZ).obj K) := by
    intro K hK
    let M := SheafOfModules.{u + 1} (ringCatSheaf (Z S))
    let N := SheafOfModules.{u + 1} (ringCatSheaf (Z X))
    letI : MonoidalPreadditive M := TauCeti.SheafOfModules.monoidalPreadditive (Z S)
    letI : HasDerivedCategory M := inferInstance
    letI : HasDerivedCategory N := inferInstance
    let K₀ : CochainComplex M ℤ := DerivedCategory.Q.objPreimage K
    obtain ⟨r⟩ := (FlatKResolution.exists.{u + 1} (Z S)).1 K₀
    let eK : DerivedCategory.Q.obj K₀ ≅ K := DerivedCategory.Q.objObjPreimageIso K
    have hK₀ : ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (Z S))
        (K₀.homology j) := by
      intro j
      have hQ : SheafOfModules.isQuasicoherent (ringCatSheaf (Z S))
          ((DerivedCategory.homologyFunctor M j).obj (DerivedCategory.Q.obj K₀)) :=
        (SheafOfModules.isQuasicoherent (ringCatSheaf (Z S))).prop_of_iso
          ((DerivedCategory.homologyFunctor M j).mapIso eK).symm (hK j)
      exact (SheafOfModules.isQuasicoherent (ringCatSheaf (Z S))).prop_of_iso
        ((DerivedCategory.homologyFunctorFactors M j).app K₀) hQ
    haveI : QuasiIso r.toK := r.quasi_iso
    have hRP : ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (Z S))
        (r.P.homology j) := by
      intro j
      let QC := SheafOfModules.isQuasicoherent (ringCatSheaf (Z S))
      let H := DerivedCategory.homologyFunctor M j
      have hKQ : QC (H.obj (DerivedCategory.Q.obj K₀)) :=
        QC.prop_of_iso ((DerivedCategory.homologyFunctorFactors M j).app K₀).symm (hK₀ j)
      have hRQ : QC (H.obj (DerivedCategory.Q.obj r.P)) :=
        QC.prop_of_iso
          (H.mapIso (asIso (DerivedCategory.Q.map r.toK))).symm hKQ
      exact QC.prop_of_iso ((DerivedCategory.homologyFunctorFactors M j).app r.P) hRQ
    obtain ⟨hAdd, hDerived, eCompare, _⟩ :=
      CategoryTheory.Sheaf.ringedToposTotalLeftPullback_flatKResolution_comparison
        (Z S) (Z X) fZ
    letI : (modulePullback (Z S) (Z X) fZ).Additive := hAdd
    let qS := HomotopyCategory.quotient M (ComplexShape.up ℤ)
    let QS := DerivedCategory.Qh (C := M)
    let WS := HomotopyCategory.quasiIso M (ComplexShape.up ℤ)
    let QS' := qS ⋙ QS
    let F := (@Functor.mapHomotopyCategory _ _ _ _ _ _ _
      (modulePullback (Z S) (Z X) fZ) hAdd (ComplexShape.up ℤ)) ⋙ DerivedCategory.Qh
    letI : Functor.HasLeftDerivedFunctor F WS := hDerived
    let LF := Functor.totalLeftDerived F QS WS
    let P' := ((modulePullback (Z S) (Z X) fZ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj r.P
    have ePull : (L(fZ).obj K) ≅ DerivedCategory.Q.obj P' := by
      exact (L(fZ)).mapIso eK.symm ≪≫
        (L(fZ)).mapIso ((DerivedCategory.quotientCompQhIso M).app K₀).symm ≪≫
        eCompare K₀ r ≪≫ (DerivedCategory.quotientCompQhIso N).app P'
    intro i
    let H := (DerivedCategory.homologyFunctor N i).obj ((L(fZ).obj K))
    apply zariskiLiftedQcOfCartesianAffineOpens X H
    intro V V' hV hV' hle
    have hRes := zariskiPullbackCochainRestrictionBaseChange_isIso
      f r.P r.kFlat r.flat_terms hRP V V' hV hV' hle i
    have hIso : H ≅ P'.homology i :=
      (DerivedCategory.homologyFunctor N i).mapIso ePull ≪≫
        (DerivedCategory.homologyFunctorFactors N i).app P'
    letI : IsIso (Stacks.PresheafOfModules.restrictionBaseChange
        (P'.homology i).val ((AsSmall.equiv.functor.map (homOfLE hle)).op)) := hRes
    exact Stacks.PresheafOfModules.isIso_restrictionBaseChange_of_iso
      (M := (P'.homology i).val) (N := H.val)
      ((SheafOfModules.forget (ringCatSheaf (Z X))).mapIso hIso.symm)
      ((AsSmall.equiv.functor.map (homOfLE hle)).op)
  refine ⟨hZ, ?_⟩
  intro K hK
  let Y := (schemeStack S).toSchPseudofunctor
  let MZ := SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} S)
  let ME := SheafOfModules.{u + 1} (structureSheaf Y)
  let NZ := SheafOfModules.{u + 1} (ringCatSheaf (Z S))
  let NE := SheafOfModules.{u + 1} (ringCatSheaf (E S))
  letI : HasDerivedCategory MZ := HasDerivedCategory.standard MZ
  letI : HasDerivedCategory ME := HasDerivedCategory.standard ME
  letI : HasDerivedCategory.{u + 1} NZ := inferInstance
  letI : HasDerivedCategory.{u + 1} NE := inferInstance
  let A := etaleZariskiDerivedAdjunction S
  let P_S := ringedToposTotalLeftPullback (Z S) (E S)
    (etaleZariskiRingedToposMorphism S)
  have hPresent : ∃ M : DerivedCategory NZ, QZ S M ∧ Nonempty (P_S.obj M ≅ K) := by
    obtain ⟨eZ, eE, _, _, hQZ, hQE, hComp⟩ :=
      schemeEtaleZariskiDerivedCoefficientTransport S
    obtain ⟨comparison⟩ := hComp
    let B := eE.inverse.obj K
    have hE : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (E S))
        ((DerivedCategory.homologyFunctor NE i).obj (eE.functor.obj B)) := by
      intro i
      have hIso : (DerivedCategory.homologyFunctor NE i).obj (eE.functor.obj B) ≅
          (DerivedCategory.homologyFunctor NE i).obj K :=
        (DerivedCategory.homologyFunctor NE i).mapIso (eE.counitIso.app K)
      exact (SheafOfModules.isQuasicoherent (ringCatSheaf (E S))).prop_of_iso
        hIso.symm (hK i)
    have hB : HodgeAtoms.Stack.qcDerivedSubcategory Y B := (hQE B).mpr hE
    obtain ⟨hRB, hCounit⟩ := etaleZariskiDerivedCounit S B hB
    let R := A.2.1.obj B
    let M := eZ.functor.obj R
    have hM : QZ S M := (hQZ R).mp hRB
    haveI : IsIso (A.2.2.counit.app B) := hCounit
    have hIso : P_S.obj M ≅ K :=
      (comparison.app R).symm ≪≫
        eE.functor.mapIso (asIso (A.2.2.counit.app B)) ≪≫
        eE.counitIso.app K
    exact ⟨M, hM, ⟨hIso⟩⟩
  obtain ⟨M, hM, ⟨e⟩⟩ := hPresent
  have hFZ : QZ X (L(fZ).obj M) := hZ M hM
  let P_X := ringedToposTotalLeftPullback (Z X) (E X)
    (etaleZariskiRingedToposMorphism X)
  have hAfterChange : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (E X))
      ((DerivedCategory.homologyFunctor _ i).obj (P_X.obj (L(fZ).obj M))) :=
    changeTopologyQC X (L(fZ).obj M) hFZ
  intro i
  have hIso : (P_X.obj (L(fZ).obj M)) ≅ (L(fE).obj K) :=
    (schemeEtaleZariskiDerivedPullbackComparison f).app M ≪≫ L(fE).mapIso e
  exact (SheafOfModules.isQuasicoherent (ringCatSheaf (E X))).prop_of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso hIso) (hAfterChange i)

end HodgeAtoms.SchemeEtaleZariski
