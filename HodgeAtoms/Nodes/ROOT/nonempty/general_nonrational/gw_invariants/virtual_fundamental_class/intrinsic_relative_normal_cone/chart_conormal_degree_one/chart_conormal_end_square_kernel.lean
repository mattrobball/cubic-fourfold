module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.conormal_end_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.presentation_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Ring(" U ")" => structureSheafCommRing (schemeStack U).toSchPseudofunctor

set_option quotPrecheck false in
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

/-- The kernel part of the base change of the chart conormal end: given conormal truncations
of the two presentations and the identifications of the target modules with the conormal
kernels, there is a map of conormal kernels on the pullback side which sends classes of kernel
sections to classes of their images, and which intertwines the descended cotangent comparison
with the pullback of the truncation maps. -/
theorem exists_conormalEnd_baseChange_kernel
    {U P U' P' : Scheme.{u}} {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {r : P' ⟶ P}
    (hU : IsDeligneMumford (schemeStack U)) (hU' : IsDeligneMumford (schemeStack U'))
    (hP : IsAlgebraicStack (schemeStack P)) (hP' : IsAlgebraicStack (schemeStack P'))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf Ring(U)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf Ring(U')))]
    (I : RelativeDmCotangentPresentation (schemeStackMap i))
    (I' : RelativeDmCotangentPresentation (schemeStackMap i'))
    (γ : (show (schemeStack U').toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor from schemeStackMap h) ≫
        (show (schemeStack U).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor from schemeStackMap i) ≅
      (show (schemeStack U').toSchPseudofunctor ⟶ (schemeStack P').toSchPseudofunctor from schemeStackMap i') ≫
        (show (schemeStack P').toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor from schemeStackMap r))
    {M : SheafOfModules.{u + 1} (ringCatSheaf Ring(U))}
    {M' : SheafOfModules.{u + 1} (ringCatSheaf Ring(U'))}
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (closed' : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I'.cotangentObject hU' hP') ≅
      ((DerivedCategory.singleFunctor _ 0).obj M')⟦(1 : ℤ)⟧) :
    let hPdm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hUdm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let hP'dm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
    let hU'dm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U')
    let gi := inducedEtaleRingedToposMorphism (schemeStackMap i) hPdm hUdm
    let gi' := inducedEtaleRingedToposMorphism (schemeStackMap i') hP'dm hU'dm
    let gr := inducedEtaleRingedToposMorphism (schemeStackMap r) hPdm hP'dm
    let gh := inducedEtaleRingedToposMorphism (schemeStackMap h) hU hU'
    let D := SheafOfModules.{u + 1} (ringCatSheaf Ring(U))
    let D' := SheafOfModules.{u + 1} (ringCatSheaf Ring(U'))
    let τ := DerivedCategory.TStructure.t (C := D)
    let τ' := DerivedCategory.TStructure.t (C := D')
    let Q := cotangentKernelInQuotientRing.{u + 1} gi.structureMap
    let Q' := cotangentKernelInQuotientRing.{u + 1} gi'.structureMap
    let e_ring : Sheaf.RingedToposMorphism.Iso (gi.comp gh) (gr.comp gi') :=
      (ringedToposIsoSymm (etaleRingedToposCompositionIso (schemeStackMap i)
          (schemeStackMap h) hPdm hU hU')).trans
        ((etaleRingedToposTwoCellIso hPdm hU' γ).trans
          (etaleRingedToposCompositionIso (schemeStackMap r) (schemeStackMap i')
            hPdm hP'dm hU'))
    let base := Sheaf.RingedToposMorphism.squareBaseRingMap gi gi' gr gh e_ring
    ∀ (c₁ : Q ≅ M) (c₁' : Q' ≅ M')
      (e : (τ.truncGE (-1)).obj (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} gi.structureMap)) ≅
        ((DerivedCategory.singleFunctor D 0).obj Q)⟦(1 : ℤ)⟧)
      (e' : (τ'.truncGE (-1)).obj (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} gi'.structureMap)) ≅
        ((DerivedCategory.singleFunctor D' 0).obj Q')⟦(1 : ℤ)⟧),
      isCotangentConormalTruncation.{u + 1} gi.structureMap e →
      isCotangentConormalTruncation.{u + 1} gi'.structureMap e' →
      closed.hom = (τ.truncGE (-1)).map (@schemeCotangentPresentationIso U P i I _).inv ≫
        e.hom ≫ ((DerivedCategory.singleFunctor D 0).map c₁.hom)⟦(1 : ℤ)⟧' →
      closed'.hom = (τ'.truncGE (-1)).map (@schemeCotangentPresentationIso U' P' i' I' _).inv ≫
        e'.hom ≫ ((DerivedCategory.singleFunctor D' 0).map c₁'.hom)⟦(1 : ℤ)⟧' →
      ∃ cbar : (Sheaf.modulePullback.{u + 1} _ _ gh).obj Q ⟶ Q',
        (∀ (V : AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor)
            (U_ : AlgebraicSpaceEtaleObject (schemeStack U').toSchPseudofunctor)
            (p : (gh.geometric.L.obj
              ((presheafToSheaf (etaleTopology (schemeStack U).toSchPseudofunctor)
                (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U_))
            (s : (cotangentKernelInSourceRing.{u + 1} gi.structureMap).val.obj (op V))
            (s' : (cotangentKernelInSourceRing.{u + 1} gi'.structureMap).val.obj (op U_)),
            cotangentKernelSectionValue gi'.structureMap s' =
                cotangentPulledBackRingSections gh.geometric base.1 p
                  (cotangentKernelSectionValue gi.structureMap s) →
              (cbar.val.app (op U_)).hom
                  (modulePullbackPointValue gh (cotangentKernelInQuotientRing.{u + 1}
                    gi.structureMap) p (cotangentKernelSectionClass gi.structureMap s)) =
                cotangentKernelSectionClass gi'.structureMap s') ∧
        (RelativeDmCotangentDescent hU hU' hP hP' (schemeStackMap i) (schemeStackMap i')
            (schemeStackMap h) (schemeStackMap r) γ I I').val ≫
            conormalTruncationMap closed' =
          (dmStackDerivedPullback (schemeStackMap h) hU hU').map (conormalTruncationMap closed) ≫
            ringedToposSinglePullbackComparison gh (-1) M ≫
            (DerivedCategory.singleFunctor _ (-1)).map
              ((Sheaf.modulePullback.{u + 1} _ _ gh).map c₁.inv ≫ cbar ≫ c₁'.hom) := by
  intro hPdm hUdm hP'dm hU'dm gi gi' gr gh D D' τ τ' Q Q' e_ring base
    c₁ c₁' e e' hT hT' hcl hcl'
  have hd := dmCotangentPresentationIso_descent hU hPdm hU' hP'dm γ I I'
  rw [ringedToposCotangentBaseChange_def] at hd
  let d := (RelativeDmCotangentDescent hU hU' hP hP' (schemeStackMap i) (schemeStackMap i')
    (schemeStackMap h) (schemeStackMap r) γ I I').val
  obtain ⟨cbar, hsec, heq⟩ := exists_conormalEnd_baseChange
    (A := (Sheaf.ringedInverseImage gi.geometric).obj (EtaleRing P))
    (B := EtaleRing U)
    (A' := (Sheaf.ringedInverseImage gi'.geometric).obj (EtaleRing P'))
    (B' := EtaleRing U')
    gi.structureMap gi'.structureMap gh base.1 base.2
    (l := schemeCotangentPresentationIso i I)
    (l' := schemeCotangentPresentationIso i' I')
    d hd
    (M := M) (M' := M')
    (closed := closed) (closed' := closed')
    (e := e) (e' := e')
    hT hT' c₁ c₁' hcl hcl'
  exact ⟨cbar, hsec, heq⟩

end HodgeAtoms.Stack
