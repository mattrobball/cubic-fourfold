module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_direct_image_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_qc_operations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_coefficient_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_counit

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
attribute [local instance] _root_.Child1

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation:max "L(" m ")" => ringedToposTotalLeftPullback _ _ m

/-- The right mate of the lifted pullback isomorphism, read through the target
full-subcategory inclusion, is the corresponding component of the ambient right mate. -/
private theorem qcMate_restrictFullyFaithful_app
    {CZS CZX CES CEX : Type*} [Category CZS] [Category CZX] [Category CES] [Category CEX]
    {QZS : ObjectProperty CZS} {QZX : ObjectProperty CZX}
    {QES : ObjectProperty CES} {QEX : ObjectProperty CEX}
    {FZ : CZS ⥤ CZX} {RZ : CZX ⥤ CZS} {FE : CES ⥤ CEX} {RE : CEX ⥤ CES}
    {GS : CZS ⥤ CES} {GX : CZX ⥤ CEX}
    (adjZ : FZ ⊣ RZ) (adjE : FE ⊣ RE)
    (ambient : FZ ⋙ GX ≅ GS ⋙ FE)
    (hFZ : ∀ A : QZS.FullSubcategory, QZX (FZ.obj A.obj))
    (hRZ : ∀ A : QZX.FullSubcategory, QZS (RZ.obj A.obj))
    (hFE : ∀ A : QES.FullSubcategory, QEX (FE.obj A.obj))
    (hRE : ∀ A : QEX.FullSubcategory, QES (RE.obj A.obj))
    (hGS : ∀ A : QZS.FullSubcategory, QES (GS.obj A.obj))
    (hGX : ∀ A : QZX.FullSubcategory, QEX (GX.obj A.obj)) :
    let FZl := (QZX).lift ((QZS).ι ⋙ FZ) hFZ
    let RZl := (QZS).lift ((QZX).ι ⋙ RZ) hRZ
    let FEl := (QEX).lift ((QES).ι ⋙ FE) hFE
    let REl := (QES).lift ((QEX).ι ⋙ RE) hRE
    let GSl := (QES).lift ((QZS).ι ⋙ GS) hGS
    let GXl := (QEX).lift ((QZX).ι ⋙ GX) hGX
    let restrictedAdjZ : FZl ⊣ RZl :=
      adjZ.restrictFullyFaithful (QZS).fullyFaithfulι (QZX).fullyFaithfulι
        ((QZX).liftCompιIso _ hFZ).symm ((QZS).liftCompιIso _ hRZ).symm
    let restrictedAdjE : FEl ⊣ REl :=
      adjE.restrictFullyFaithful (QES).fullyFaithfulι (QEX).fullyFaithfulι
        ((QEX).liftCompιIso _ hFE).symm ((QES).liftCompιIso _ hRE).symm
    let θCanonical : FZl ⋙ GXl ≅ GSl ⋙ FEl :=
      NatIso.ofComponents
        (fun A => (QEX).isoMk (ambient.app A.obj))
        (fun k => by
          apply ObjectProperty.hom_ext
          exact ambient.hom.naturality k.hom)
    ∀ A : QZX.FullSubcategory,
      (QES).ι.map ((mateEquiv restrictedAdjZ restrictedAdjE θCanonical.inv).app A) =
        (mateEquiv adjZ adjE ambient.inv).app A.obj := by
  have hUnitE : ∀ X : QES.FullSubcategory,
      ((adjE.restrictFullyFaithful (QES).fullyFaithfulι (QEX).fullyFaithfulι
        ((QEX).liftCompιIso _ hFE).symm
        ((QES).liftCompιIso _ hRE).symm).unit.app X).hom = adjE.unit.app X.obj := by
    intro X
    have h := Adjunction.map_restrictFullyFaithful_unit_app (adj := adjE)
      (hiC := (QES).fullyFaithfulι) (hiD := (QEX).fullyFaithfulι)
      (comm1 := ((QEX).liftCompιIso _ hFE).symm)
      (comm2 := ((QES).liftCompιIso _ hRE).symm) X
    simpa [ObjectProperty.liftCompιIso] using h
  have hCounitZ : ∀ X : QZX.FullSubcategory,
      ((adjZ.restrictFullyFaithful (QZS).fullyFaithfulι (QZX).fullyFaithfulι
        ((QZX).liftCompιIso _ hFZ).symm
        ((QZS).liftCompιIso _ hRZ).symm).counit.app X).hom = adjZ.counit.app X.obj := by
    intro X
    have h := Adjunction.map_restrictFullyFaithful_counit_app (adj := adjZ)
      (hiC := (QZS).fullyFaithfulι) (hiD := (QZX).fullyFaithfulι)
      (comm1 := ((QZX).liftCompιIso _ hFZ).symm)
      (comm2 := ((QZS).liftCompιIso _ hRZ).symm) X
    simpa [ObjectProperty.liftCompιIso] using h
  simp [mateEquiv_apply, hUnitE, hCounitZ]

/-- Change of topology between the new Zariski and étale coefficient derived
categories restricts to an equivalence on quasi-coherent subcategories. -/
private theorem qcMate_changeTopology_isEquivalence (T : Scheme.{u}) :
    let Z := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
    let E := structureSheafCommRing (schemeStack T).toSchPseudofunctor
    let QZ : ObjectProperty (DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf Z))) :=
      fun K => ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf Z)
        ((DerivedCategory.homologyFunctor _ i).obj K)
    let QE : ObjectProperty (DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf E))) :=
      fun K => ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf E)
        ((DerivedCategory.homologyFunctor _ i).obj K)
    ∀ h : ∀ A, QZ A → QE ((L(etaleZariskiRingedToposMorphism T)).obj A),
      (QE.lift (QZ.ι ⋙ L(etaleZariskiRingedToposMorphism T))
        (fun A => h A.obj A.property)).IsEquivalence := by
  intro Z E QZ QE h
  let _ : HasDerivedCategory (SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} T)) :=
    HasDerivedCategory.standard _
  let _ : HasDerivedCategory (SheafOfModules.{u + 1}
      (structureSheaf (schemeStack T).toSchPseudofunctor)) :=
    HasDerivedCategory.standard _
  rcases schemeEtaleZariskiDerivedCoefficientTransport T with
    ⟨eZ, eE, _, _, hQZ, hQE, ⟨hComp⟩⟩
  let PZ : ObjectProperty (DerivedCategory (SheafOfModules.{u + 1}
      (zariskiLiftedStructureSheaf.{u, u + 1} T))) :=
    fun K => ∀ i : ℤ, SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u, u + 1} T)
      ((DerivedCategory.homologyFunctor _ i).obj K)
  let PE : ObjectProperty (DerivedCategory (SheafOfModules.{u + 1}
      (structureSheaf (schemeStack T).toSchPseudofunctor))) :=
    qcDerivedSubcategory (schemeStack T).toSchPseudofunctor
  have hGenericZ : ∀ (e : DerivedCategory (SheafOfModules.{u + 1}
        (zariskiLiftedStructureSheaf.{u, u + 1} T)) ≌
        DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf Z)))
      (P : ObjectProperty (DerivedCategory (SheafOfModules.{u + 1}
        (zariskiLiftedStructureSheaf.{u, u + 1} T))))
      (Q : ObjectProperty (DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf Z))))
      (hiff : ∀ K, P K ↔ Q (e.functor.obj K))
      (hiso : ∀ {X Y : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf Z))}
        (φ : X ≅ Y), Q X → Q Y),
      (Q.lift (P.ι ⋙ e.functor) (fun A => (hiff A.obj).mp A.property)).IsEquivalence := by
    intro e P Q hiff hiso
    have hPB : ∀ B : Q.FullSubcategory, P (e.inverse.obj B.obj) := fun B => by
      apply (hiff _).mpr
      exact hiso (e.counitIso.app B.obj).symm B.property
    refine { essSurj := ⟨fun B => ?_⟩ }
    exact ⟨⟨e.inverse.obj B.obj, hPB B⟩, ⟨Q.isoMk (e.counitIso.app B.obj)⟩⟩
  have hGenericE : ∀ (e : DerivedCategory (SheafOfModules.{u + 1}
        (structureSheaf (schemeStack T).toSchPseudofunctor)) ≌
        DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf E)))
      (P : ObjectProperty (DerivedCategory (SheafOfModules.{u + 1}
        (structureSheaf (schemeStack T).toSchPseudofunctor))))
      (Q : ObjectProperty (DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf E))))
      (hiff : ∀ K, P K ↔ Q (e.functor.obj K))
      (hiso : ∀ {X Y : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf E))}
        (φ : X ≅ Y), Q X → Q Y),
      (Q.lift (P.ι ⋙ e.functor) (fun A => (hiff A.obj).mp A.property)).IsEquivalence := by
    intro e P Q hiff hiso
    have hPB : ∀ B : Q.FullSubcategory, P (e.inverse.obj B.obj) := fun B => by
      apply (hiff _).mpr
      exact hiso (e.counitIso.app B.obj).symm B.property
    refine { essSurj := ⟨fun B => ?_⟩ }
    exact ⟨⟨e.inverse.obj B.obj, hPB B⟩, ⟨Q.isoMk (e.counitIso.app B.obj)⟩⟩
  let EZ' : PZ.FullSubcategory ⥤ QZ.FullSubcategory :=
    QZ.lift (PZ.ι ⋙ eZ.functor) (fun A => (hQZ A.obj).mp A.property)
  have hisoZ : ∀ {X Y : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf Z))}
      (φ : X ≅ Y), QZ X → QZ Y := by
    intro X Y φ hX
    have hX' : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf Z)
        ((DerivedCategory.homologyFunctor _ i).obj X) := hX
    exact fun i => (SheafOfModules.isQuasicoherent (ringCatSheaf Z)).prop_of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso φ) (hX' i)
  have hEZ : EZ'.IsEquivalence := hGenericZ eZ PZ QZ hQZ hisoZ
  let EE' : PE.FullSubcategory ⥤ QE.FullSubcategory :=
    QE.lift (PE.ι ⋙ eE.functor) (fun A => (hQE A.obj).mp A.property)
  have hisoE : ∀ {X Y : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf E))}
      (φ : X ≅ Y), QE X → QE Y := by
    intro X Y φ hX
    have hX' : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf E)
        ((DerivedCategory.homologyFunctor _ i).obj X) := hX
    exact fun i => (SheafOfModules.isQuasicoherent (ringCatSheaf E)).prop_of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso φ) (hX' i)
  have hEE : EE'.IsEquivalence := hGenericE eE PE QE hQE hisoE
  let Adj := etaleZariskiDerivedAdjunction T
  let G : PZ.FullSubcategory ⥤ PE.FullSubcategory :=
    PE.lift (PZ.ι ⋙ Adj.1) (fun K => (etaleZariskiDerivedUnit T K.obj K.property).1)
  let Rold : PE.FullSubcategory ⥤ PZ.FullSubcategory :=
    PZ.lift (PE.ι ⋙ Adj.2.1) (fun K => (etaleZariskiDerivedCounit T K.obj K.property).1)
  let equivOld : PZ.FullSubcategory ≌ PE.FullSubcategory :=
    { functor := G
      inverse := Rold
      unitIso := NatIso.ofComponents
        (fun K => by
          have := (etaleZariskiDerivedUnit T K.obj K.property).2
          exact PZ.isoMk (asIso (Adj.2.2.unit.app K.obj)))
        (by
          intro K M f
          apply ObjectProperty.hom_ext
          exact Adj.2.2.unit.naturality f.hom)
      counitIso := NatIso.ofComponents
        (fun K => by
          have := (etaleZariskiDerivedCounit T K.obj K.property).2
          exact PE.isoMk (asIso (Adj.2.2.counit.app K.obj)))
        (by
          intro K M f
          apply ObjectProperty.hom_ext
          exact Adj.2.2.counit.naturality f.hom)
      functor_unitIso_comp := fun K => by
        apply ObjectProperty.hom_ext
        exact Adj.2.2.left_triangle_components K.obj }
  haveI : G.IsEquivalence := equivOld.isEquivalence_functor
  let D : QZ.FullSubcategory ⥤ QE.FullSubcategory :=
    QE.lift (QZ.ι ⋙ L(etaleZariskiRingedToposMorphism T))
      (fun A => h A.obj A.property)
  have hLift : G ⋙ EE' ≅ EZ' ⋙ D :=
    NatIso.ofComponents (fun A => QE.isoMk (hComp.app A.obj))
      (fun k => by
        apply ObjectProperty.hom_ext
        exact hComp.hom.naturality k.hom)
  haveI : EZ'.IsEquivalence := hEZ
  haveI : EE'.IsEquivalence := hEE
  haveI : (G ⋙ EE').IsEquivalence := by infer_instance
  haveI : (EZ' ⋙ D).IsEquivalence := Functor.isEquivalence_of_iso hLift
  exact Functor.isEquivalence_of_comp_left EZ' D

/-- The pullback square on quasi-coherent derived subcategories carries the restricted adjunctions
and has the ambient direct-image comparison as its right mate. -/
@[blueprint "scheme_etale_zariski_qc_mate_square_data"]
theorem schemeEtaleZariskiQcMateSquareData {X S : Scheme.{u}} (f : X ⟶ S)
    [CompactSpace X] [CompactSpace S] [QuasiSeparatedSpace X] [QuasiSeparatedSpace S]
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f] :
    let hX : IsDeligneMumford (schemeStack X) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS : IsDeligneMumford (schemeStack S) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let fZ := zariskiLiftedRingedToposMorphism.{u,u + 1} f
    let fE := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    let εX := etaleZariskiRingedToposMorphism X
    let εS := etaleZariskiRingedToposMorphism S
    let Z := fun T : Scheme.{u} => (zariskiLiftedCommRingSheaf.{u,u + 1} T).1
    let E := fun T : Scheme.{u} => structureSheafCommRing (schemeStack T).toSchPseudofunctor
    let QZ : (T : Scheme.{u}) →
        ObjectProperty (DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (Z T)))) := fun T K =>
      ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (Z T))
        ((DerivedCategory.homologyFunctor _ i).obj K)
    let QE : (T : Scheme.{u}) →
        ObjectProperty (DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (E T)))) := fun T K =>
      ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (E T))
        ((DerivedCategory.homologyFunctor _ i).obj K)
    let operations := schemeEtaleZariskiQcOperations f
    let CZS := (QZ S).FullSubcategory
    let CZX := (QZ X).FullSubcategory
    let CES := (QE S).FullSubcategory
    let CEX := (QE X).FullSubcategory
    let FZ := (QZ X).lift ((QZ S).ι ⋙ L(fZ))
      (fun A => operations.2.1 A.obj A.property)
    let RZ := (QZ S).lift ((QZ X).ι ⋙ unboundedTotalDirectImage fZ)
      (fun A => operations.2.2.2.1 A.obj A.property)
    let GS := (QE S).lift ((QZ S).ι ⋙ L(εS))
      (fun A => (operations.1 S).2.2.2.2 A.obj A.property)
    let GX := (QE X).lift ((QZ X).ι ⋙ L(εX))
      (fun A => (operations.1 X).2.2.2.2 A.obj A.property)
    let FE := (QE X).lift ((QE S).ι ⋙ L(fE))
      (fun A => operations.2.2.1 A.obj A.property)
    let RE := (QE S).lift ((QE X).ι ⋙ unboundedTotalDirectImage fE)
      (fun A => operations.2.2.2.2 A.obj A.property)
    let adjZ : FZ ⊣ RZ :=
      (derivedPullbackDirectImageAdjunction _ _ fZ).derivedAdj.restrictFullyFaithful
        (QZ S).fullyFaithfulι (QZ X).fullyFaithfulι
        ((QZ X).liftCompιIso _ (fun A => operations.2.1 A.obj A.property)).symm
        ((QZ S).liftCompιIso _ (fun A => operations.2.2.2.1 A.obj A.property)).symm
    let adjE : FE ⊣ RE :=
      (derivedPullbackDirectImageAdjunction _ _ fE).derivedAdj.restrictFullyFaithful
        (QE S).fullyFaithfulι (QE X).fullyFaithfulι
        ((QE X).liftCompιIso _ (fun A => operations.2.2.1 A.obj A.property)).symm
        ((QE S).liftCompιIso _ (fun A => operations.2.2.2.2 A.obj A.property)).symm
    let ambient := schemeEtaleZariskiDerivedPullbackComparison f
    let θCanonical : FZ ⋙ GX ≅ GS ⋙ FE :=
      NatIso.ofComponents
        (fun A => (QE X).isoMk (ambient.app A.obj))
        (fun k => by
          apply ObjectProperty.hom_ext
          exact ambient.hom.naturality k.hom)
    ∃ (HS : CES ⥤ CZS) (HX : CEX ⥤ CZX)
      (adjS : GS ⊣ HS) (adjX : GX ⊣ HX),
      (∀ A, IsIso (adjS.unit.app A)) ∧ (∀ A, IsIso (adjS.counit.app A)) ∧
      (∀ A, IsIso (adjX.unit.app A)) ∧ (∀ A, IsIso (adjX.counit.app A)) ∧
      ∃ θ : FZ ⋙ GX ≅ GS ⋙ FE,
        (∀ A : CZS, (QE X).ι.map (θ.hom.app A) = ambient.hom.app A.obj) ∧
        (∀ A (hA : QZ X A),
          IsIso ((mateEquiv adjZ adjE θ.inv).app ⟨A, hA⟩) →
            IsIso ((schemeEtaleZariskiDerivedDirectImageComparison f).app A)) := by
  intro hX hS fZ fE εX εS Z E QZ QE operations CZS CZX CES CEX FZ RZ GS GX FE RE
    adjZ adjE ambient θCanonical
  haveI : GS.IsEquivalence :=
    qcMate_changeTopology_isEquivalence S (operations.1 S).2.2.2.2
  haveI : GX.IsEquivalence :=
    qcMate_changeTopology_isEquivalence X (operations.1 X).2.2.2.2
  refine ⟨GS.asEquivalence.inverse, GX.asEquivalence.inverse,
    GS.asEquivalence.toAdjunction, GX.asEquivalence.toAdjunction,
    ?_, ?_, ?_, ?_, θCanonical, fun A => rfl, ?_⟩
  · intro A
    rw [Equivalence.toAdjunction_unit]
    infer_instance
  · intro A
    rw [Equivalence.toAdjunction_counit]
    infer_instance
  · intro A
    rw [Equivalence.toAdjunction_unit]
    infer_instance
  · intro A
    rw [Equivalence.toAdjunction_counit]
    infer_instance
  · intro A hA hiso
    have hmap := qcMate_restrictFullyFaithful_app (QZS := QZ S) (QZX := QZ X)
      (QES := QE S) (QEX := QE X)
      (derivedPullbackDirectImageAdjunction _ _ fZ).derivedAdj
      (derivedPullbackDirectImageAdjunction _ _ fE).derivedAdj
      ambient
      (fun A => operations.2.1 A.obj A.property)
      (fun A => operations.2.2.2.1 A.obj A.property)
      (fun A => operations.2.2.1 A.obj A.property)
      (fun A => operations.2.2.2.2 A.obj A.property)
      (fun A => (operations.1 S).2.2.2.2 A.obj A.property)
      (fun A => (operations.1 X).2.2.2.2 A.obj A.property)
      ⟨A, hA⟩
    haveI := hiso
    have hisoMap : IsIso ((QE S).ι.map
        ((mateEquiv adjZ adjE θCanonical.inv).app ⟨A, hA⟩)) :=
      Functor.map_isIso (QE S).ι ((mateEquiv adjZ adjE θCanonical.inv).app ⟨A, hA⟩)
    have hisoAmb : IsIso ((mateEquiv
        (derivedPullbackDirectImageAdjunction _ _ fZ).derivedAdj
        (derivedPullbackDirectImageAdjunction _ _ fE).derivedAdj ambient.inv).app A) :=
      hmap ▸ hisoMap
    exact hisoAmb

end HodgeAtoms.SchemeEtaleZariski
