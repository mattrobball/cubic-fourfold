module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_etale_cotangent_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space.spaceEtaleToposBridge
public import StacksFrontier.Cotangent.Spaces.CotangentComplex
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UniverseLiftFunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space.spaceEtaleRingSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space.cotangentComplexBridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_scheme_chart_dense_subsite
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_dense_subsite_public.schemeEtaleComparison_denseSubsite
import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleDenseSubsite
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedQuasicoherent
import StacksFrontier.Cotangent.Spaces.ModelCotangentDerivedCoherent
import StacksFrontier.Cotangent.SheavesOfRings.CotangentComplexULift
import StacksFrontier.Cotangent.SheavesOfRings.InverseImageCotangentComplex
import StacksFrontier.Cotangent.SheavesOfRings.SquareFunctoriality
import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.SpacesEtaleModuleQuasicoherent
import StacksFrontier.Deformation.ToposThickening.SolutionSiteTransport
import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
import StacksFrontier.AlgebraicGeometry.Spaces.ModulesAbelian
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardEssentialSurjectivity
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImageRestrictScalars
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedPoint
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposModules
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullback.RingTransport
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposModulesComp
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposModulePushforwardRestriction
import StacksFrontier.Cotangent.SheavesOfRings.TargetModulesTransport

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

set_option quotPrecheck false in
local notation "Ysp[" B "," V "," hV "," hW "," t "]" =>
  Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)
set_option quotPrecheck false in
local notation "Jtop[" B "," V "," hV "," hW "," t "]" =>
  Stacks.AlgebraicGeometry.Space.SmallEtale.topology B V hV (Ysp[B, V, hV, hW, t]).obj
set_option quotPrecheck false in
local notation "Ktop[" W "]" => etaleTopology (schemeStack W).toSchPseudofunctor
local notation "Ffun[" t "," B "," hV "," hW "]" => spaceEtaleToStackFunctor t B hV hW
set_option quotPrecheck false in
local notation "Dfun[" B "," V "," hV "," hW "," t "]" =>
  (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B V hV
      (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).functor ⋙
    Stacks.AlgebraicGeometry.SmallEtale.toEtaleSite
      (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) _ hW
set_option quotPrecheck false in
local notation "fSpace[" V "," t "," B "," hV "," hW "]" =>
  (Stacks.AlgebraicGeometry.schemeSpaceMap (Over.homMk (ObjectProperty.homMk t)
    (by exact congrArg ObjectProperty.homMk (Category.comp_id t))) :
    Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t) ⟶
      Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hV (𝟙 V)))

set_option quotPrecheck false in
local notation "ULs[" B "," V "," hV "," hW "," t "]" =>
  Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift B V hV (Ysp[B, V, hV, hW, t])
set_option quotPrecheck false in
local notation "O₁[" B "," V "," hV "," hW "," t "]" =>
  Stacks.SheafOfModules.Tensor.ringSheaf (ULs[B, V, hV, hW, t])

/-- Sheafification of presheaves of commutative rings on the etale site of a scheme stack. -/
instance schemeSiteHasWeakSheafify {W : Scheme.{u}} : HasWeakSheafify Ktop[W] CommRingCat.{u + 1} :=
  @CategoryTheory.instHasWeakSheafifyOfHasSheafify _ _ Ktop[W] CommRingCat.{u + 1} _
    (Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_commRingCat.{u + 1, u + 1, u + 1}
      Ktop[W])

/-- The functor from the small etale site of the scheme space to the etale site of the
scheme stack is continuous. -/
instance schemeSiteIsContinuous {W V : Scheme.{u}} (t : W ⟶ V)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hV : B.Contains V) (hW : B.Contains W) :
    (Ffun[t, B, hV, hW]).IsContinuous Jtop[B, V, hV, hW, t] Ktop[W] :=
  (spaceEtaleToStackFunctor_isContinuous_and_equiv t B hV hW).1

/-- The ring comparison for the scheme-site comparison: at a small etale chart `C` of the
scheme space, a function on the chart scheme, lifted through `ULift`, is sent to its image
in the structure sheaf of the scheme stack at the corresponding etale object, by
`schemeEtaleRingEquiv`. -/
noncomputable def schemeSitePsi {W V : Scheme.{u}} (t : W ⟶ V)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hV : B.Contains V) (hW : B.Contains W) :
    Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.SheafOfModules.CoherentLift.liftRingedSite
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B V hV
            (Ysp[B, V, hV, hW, t]).obj (Ysp[B, V, hV, hW, t]).property)).O ≅
      ((Ffun[t, B, hV, hW]).sheafPushforwardContinuous RingCat.{u + 1}
        Jtop[B, V, hV, hW, t] Ktop[W]).obj
        (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)) := by
  have hcont : (Ffun[t, B, hV, hW]).IsContinuous Jtop[B, V, hV, hW, t] Ktop[W] :=
    (spaceEtaleToStackFunctor_isContinuous_and_equiv t B hV hW).1
  refine ObjectProperty.isoMk _ (NatIso.ofComponents (fun C => ?_) (fun {C C'} k => ?_))
  · let chartHom : Stacks.AlgebraicGeometry.Space.chartScheme C.unop ⟶ W :=
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B V hV).map (yonedaEquiv C.unop.obj.hom)
    haveI : Etale chartHom :=
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B V hV
        (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).functor.obj C.unop).property
    exact (ULift.ringEquiv.{u, u + 1}.trans (schemeEtaleRingEquiv W chartHom)).toRingCatIso
  · apply RingCat.hom_ext
    apply RingHom.ext
    rintro ⟨r⟩
    let chartHomU : Stacks.AlgebraicGeometry.Space.chartScheme C.unop ⟶ W :=
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B V hV).map (yonedaEquiv C.unop.obj.hom)
    let chartHomU' : Stacks.AlgebraicGeometry.Space.chartScheme C'.unop ⟶ W :=
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B V hV).map (yonedaEquiv C'.unop.obj.hom)
    haveI : Etale chartHomU :=
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B V hV
        (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).functor.obj C.unop).property
    haveI : Etale chartHomU' :=
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B V hV
        (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).functor.obj C'.unop).property
    let f : Stacks.AlgebraicGeometry.Space.chartScheme C'.unop ⟶
        Stacks.AlgebraicGeometry.Space.chartScheme C.unop :=
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B V hV).map k.unop.hom.left
    change schemeEtaleRingEquiv W chartHomU' (Scheme.Γ.map f.op r) =
      (structureSheafCommRing (schemeStack W).toSchPseudofunctor).obj.map
        ((Ffun[t, B, hV, hW]).map k.unop).op
        (schemeEtaleRingEquiv W chartHomU r)
    refine (schemeEtaleRingEquiv_apply W chartHomU' (Scheme.Γ.map f.op r)).trans ?_
    refine Eq.trans ?_
      (congrArg ((structureSheafCommRing (schemeStack W).toSchPseudofunctor).obj.map
        ((Ffun[t, B, hV, hW]).map k.unop).op)
        (schemeEtaleRingEquiv_apply W chartHomU r).symm)
    have hnat := ConcreteCategory.congr_hom
      ((toSheafify Ktop[W] (structurePresheaf (schemeStack W).toSchPseudofunctor)).naturality
        ((Ffun[t, B, hV, hW]).map k.unop).op)
      ((representedGlobalSectionsEvaluation
        (Stacks.AlgebraicGeometry.Space.chartScheme C.unop)).symm r)
    refine (congrArg ((toSheafify Ktop[W]
        (structurePresheaf (schemeStack W).toSchPseudofunctor)).app
      (op ((Ffun[t, B, hV, hW]).obj C'.unop))) ?_).trans hnat
    apply Subtype.ext
    funext j
    have hgm := globalFunctionsMap_apply_val ((Ffun[t, B, hV, hW]).map k.unop).φ.hom
      ((representedGlobalSectionsEvaluation
        (Stacks.AlgebraicGeometry.Space.chartScheme C.unop)).symm r) j
    refine Eq.trans ?_ hgm.symm
    change (Scheme.Γ.map f.op ≫ Scheme.Γ.map j.val.op) r =
      Scheme.Γ.map (j.val ≫ f).op r
    rw [← Functor.map_comp, op_comp]

/-- The ring comparison `schemeSitePsi` sends the universe lift of the value of a global
function at the identity of its chart scheme to the sheafification of that global function. -/
theorem schemeSitePsi_apply {W V : Scheme.{u}} (t : W ⟶ V)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hV : B.Contains V) (hW : B.Contains W)
    (C : Stacks.AlgebraicGeometry.Space.SmallEtale B V hV (Ysp[B, V, hV, hW, t]).obj)
    (s : globalFunctions (yoneda.obj ((Dfun[B, V, hV, hW, t]).obj C).left)) :
    ((schemeSitePsi t B hV hW).hom.hom.app (op C))
        (ULift.up (s.val { obj := op ((Dfun[B, V, hV, hW, t]).obj C).left, val := 𝟙 ((Dfun[B, V, hV, hW, t]).obj C).left })) =
      ((toSheafify Ktop[W] (structurePresheaf (schemeStack W).toSchPseudofunctor)).app
        (op ((Ffun[t, B, hV, hW]).obj C))).hom s := by
  haveI : Etale ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B V hV).map
      (yonedaEquiv C.obj.hom)) :=
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B V hV
      (Stacks.AlgebraicGeometry.siteObject B V hV hW t)).functor.obj C).property
  have h1 : ((schemeSitePsi t B hV hW).hom.hom.app (op C)) (ULift.up (s.val { obj := op ((Dfun[B, V, hV, hW, t]).obj C).left, val := 𝟙 ((Dfun[B, V, hV, hW, t]).obj C).left })) = schemeEtaleRingEquiv W ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B V hV).map (yonedaEquiv C.obj.hom)) (s.val { obj := op ((Dfun[B, V, hV, hW, t]).obj C).left, val := 𝟙 ((Dfun[B, V, hV, hW, t]).obj C).left }) := rfl
  have h2 := schemeEtaleRingEquiv_apply W ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B V hV).map (yonedaEquiv C.obj.hom)) (s.val { obj := op ((Dfun[B, V, hV, hW, t]).obj C).left, val := 𝟙 ((Dfun[B, V, hV, hW, t]).obj C).left })
  rw [h1, h2]
  change ((toSheafify Ktop[W] (structurePresheaf (schemeStack W).toSchPseudofunctor)).app (op ((Ffun[t, B, hV, hW]).obj C))) ((representedGlobalSectionsEvaluation ((Dfun[B, V, hV, hW, t]).obj C).left).symm (s.val { obj := op ((Dfun[B, V, hV, hW, t]).obj C).left, val := 𝟙 ((Dfun[B, V, hV, hW, t]).obj C).left })) = ((toSheafify Ktop[W] (structurePresheaf (schemeStack W).toSchPseudofunctor)).app (op ((Ffun[t, B, hV, hW]).obj C))) s
  congr 1
  apply (representedGlobalSectionsEvaluation ((Dfun[B, V, hV, hW, t]).obj C).left).injective
  refine Eq.trans (RingEquiv.apply_symm_apply _ _) ?_
  exact (representedGlobalSectionsEvaluation_apply ((Dfun[B, V, hV, hW, t]).obj C).left s).symm

/-- The extension functor from universe-lifted small etale modules on the scheme space to
modules on the etale site of the scheme stack: inverse image along
`spaceEtaleToStackToposHom`, then restriction of scalars along the inverse of the explicit
target ring comparison `spaceEtale_eTgt`. -/
noncomputable def schemeSiteExtensionFunctor {W V : Scheme.{u}} (t : W ⟶ V)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hV : B.Contains V) (hW : B.Contains W) :
    Stacks.AlgebraicGeometry.Space.smallEtaleModulesULift B V hV (Ysp[B, V, hV, hW, t]) ⥤
      SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)) :=
  Stacks.CategoryTheory.Sheaf.inverseImageTargetModules.{u + 1, u + 1, u + 1, u + 1, u, u}
      Ktop[W] Jtop[B, V, hV, hW, t] (spaceEtaleToStackToposHom t B hV hW)
      (B := Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift B V hV
        (Ysp[B, V, hV, hW, t])) ⋙
    Stacks.CategoryTheory.Sheaf.squareRestrict.{u + 1, u + 1, u + 1} Ktop[W]
      (CategoryTheory.inv (spaceEtale_eTgt t B hV hW).hom)

/-- The project cotangent complex of `schemeStackMap t` is isomorphic to the image of the
Space cotangent complex of the scheme space map under `schemeSiteExtensionFunctor`. -/
theorem schemeSiteExtensionFunctor_cotangentIso {W V : Scheme.{u}} (t : W ⟶ V)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hV : B.Contains V) (hW : B.Contains W)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)))] :
    ∃ (hF : (schemeSiteExtensionFunctor t B hV hW).PreservesZeroMorphisms),
      Nonempty (cotangentCochainComplexOfSheafMap.{u + 1}
          (Sheaf.RingedToposMorphism.structureMap
            (inducedEtaleRingedToposMorphism
              (schemeStackMap t :
                StackInGroupoids.Hom (schemeStack W) (schemeStack V))
              (schemeStack_isDeligneMumford V) (schemeStack_isDeligneMumford W))) ≅
        (@CategoryTheory.Functor.mapHomologicalComplex _ _ _ _ _ _ _
          (schemeSiteExtensionFunctor t B hV hW) hF (ComplexShape.up ℤ)).obj
          (Stacks.AlgebraicGeometry.Space.cotangentComplex B V hV fSpace[V, t, B, hV, hW])) := by
  obtain ⟨eSrc, hsq, -⟩ := spaceEtale_ringSquare_eTgt t t (𝟙 V) (Category.comp_id t) B hV hW hV
  let uX := spaceEtaleToStackToposHom t B hV hW
  let aSp := (Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u}
      Jtop[B, V, hV, hW, t]).map
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B V hV
      fSpace[V, t, B, hV, hW]).fSharpInverseImage
  let φProj := Sheaf.RingedToposMorphism.structureMap
    (inducedEtaleRingedToposMorphism
      (schemeStackMap t : StackInGroupoids.Hom (schemeStack W) (schemeStack V))
      (schemeStack_isDeligneMumford V) (schemeStack_isDeligneMumford W))
  let Fi := Stacks.CategoryTheory.Sheaf.inverseImageTargetModules.{u + 1, u + 1, u + 1, u + 1, u, u}
    Ktop[W] Jtop[B, V, hV, hW, t] uX
    (B := Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift B V hV
      (Ysp[B, V, hV, hW, t]))
  let Fr := Stacks.CategoryTheory.Sheaf.squareRestrict.{u + 1, u + 1, u + 1} Ktop[W]
    (CategoryTheory.inv (spaceEtale_eTgt t B hV hW).hom)
  have hFi : Fi.Additive := Stacks.CategoryTheory.Sheaf.inverseImageTargetModules_additive _ _ _
  have hFr : Fr.Additive := inferInstance
  have hFA : (Fi ⋙ Fr).Additive := inferInstance
  have hFZ : (Fi ⋙ Fr).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  have hF : (schemeSiteExtensionFunctor t B hV hW).PreservesZeroMorphisms := hFZ
  refine ⟨hF, ?_⟩
  obtain ⟨eBridge⟩ := cotangentCochainComplexOfSheafMap_iso_stacksCotangentComplex φProj
  let s4 := Stacks.CategoryTheory.Sheaf.inverseImageCotangentComplexIso.{u + 1, u + 1, u + 1, u + 1, u, u}
    Ktop[W] Jtop[B, V, hV, hW, t] uX aSp
  let s3 := Stacks.CategoryTheory.Sheaf.squareCotangentComplexIso.{u + 1, u + 1, u + 1}
    (J := Ktop[W]) (f := uX.inverseImageRing.map aSp) (f' := φProj)
    (a := eSrc.hom) (b := (spaceEtale_eTgt t B hV hW).hom) hsq
  let eTgt := spaceEtale_eTgt t B hV hW
  let cu : (Stacks.CategoryTheory.Sheaf.squareRestrict.{u + 1, u + 1, u + 1} Ktop[W]
        eTgt.hom ⋙ Fr) ≅ 𝟭 _ :=
    (Stacks.CategoryTheory.Sheaf.targetModulesTransport.{u + 1, u + 1, u + 1} Ktop[W]
      (asIso eTgt.hom)).counitIso
  let L := Stacks.CategoryTheory.Sheaf.cotangentComplex.{u + 1, u + 1, u + 1} Ktop[W] φProj
  let Rb := Stacks.CategoryTheory.Sheaf.squareRestrict.{u + 1, u + 1, u + 1} Ktop[W] eTgt.hom
  let c := ComplexShape.up ℤ
  let i0 : L ≅ ((𝟭 (Stacks.CategoryTheory.Sheaf.targetModules.{u + 1, u + 1, u + 1} Ktop[W]
      (structureSheafCommRing (schemeStack W).toSchPseudofunctor))).mapHomologicalComplex c).obj L :=
    Iso.refl _
  let i1 := i0 ≪≫ ((NatIso.mapHomologicalComplex cu c).app L).symm
  let i2 : ((Rb ⋙ Fr).mapHomologicalComplex c).obj L ≅
      (Fr.mapHomologicalComplex c).obj ((Rb.mapHomologicalComplex c).obj L) :=
    Iso.refl _
  let i3 := (Fr.mapHomologicalComplex c).mapIso s3.symm
  let i4 := (Fr.mapHomologicalComplex c).mapIso s4.symm
  let i5 : (Fr.mapHomologicalComplex c).obj ((Fi.mapHomologicalComplex c).obj
      (Stacks.CategoryTheory.Sheaf.cotangentComplex.{u + 1, u, u} Jtop[B, V, hV, hW, t] aSp)) ≅
      ((Fi ⋙ Fr).mapHomologicalComplex c).obj
      (Stacks.CategoryTheory.Sheaf.cotangentComplex.{u + 1, u, u} Jtop[B, V, hV, hW, t] aSp) :=
    Iso.refl _
  exact ⟨eBridge ≪≫ i1 ≪≫ i2 ≪≫ i3 ≪≫ i4 ≪≫ i5⟩

/-- The unit and the counit of the adjunction on sheaves of sets underlying
`spaceEtaleToStackToposHom` are isomorphisms, the morphism of topoi being an equivalence. -/
private theorem schemeSiteTopos_adj_isIso {W V : Scheme.{u}} (t : W ⟶ V)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hV : B.Contains V) (hW : B.Contains W) :
    (∀ A, IsIso ((spaceEtaleToStackToposHom t B hV hW).adj.unit.app A)) ∧
      (∀ A, IsIso ((spaceEtaleToStackToposHom t B hV hW).adj.counit.app A)) := by
  dsimp only [spaceEtaleToStackToposHom]
  have := (spaceEtaleToStackFunctor_isContinuous_and_equiv t B hV hW).1
  have := (spaceEtaleToStackFunctor_isContinuous_and_equiv t B hV hW).2
  exact ⟨fun _ => inferInstanceAs (IsIso ((Functor.asEquivalence _).counitIso.inv.app _)),
    fun _ => inferInstanceAs (IsIso ((Functor.asEquivalence _).unitIso.inv.app _))⟩

/-- The unit and the counit of the adjunction between inverse image and direct image of sheaves
of modules along `spaceEtaleToStackToposHom` are isomorphisms. -/
private theorem schemeSiteModules_adj_isIso {W V : Scheme.{u}} (t : W ⟶ V)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hV : B.Contains V) (hW : B.Contains W) :
    (∀ M, IsIso ((Stacks.Sheaves.RingedToposModules.inverseImageAdjDirectImageModules
        (spaceEtaleToStackToposHom t B hV hW) O₁[B, V, hV, hW, t]).unit.app M)) ∧
      (∀ N, IsIso ((Stacks.Sheaves.RingedToposModules.inverseImageAdjDirectImageModules
        (spaceEtaleToStackToposHom t B hV hW) O₁[B, V, hV, hW, t]).counit.app N)) := by
  obtain ⟨hu, hc⟩ := schemeSiteTopos_adj_isIso t B hV hW
  refine ⟨fun M => ?_, fun N => ?_⟩
  · apply Stacks.Sheaves.PushforwardEssentialImage.isIso_of_isIso_moduleSheafFunctor_map
    have h2 := Stacks.Sheaves.RingedToposModules.moduleSheafFunctor_map_inverseImageAdjDirectImageModules_unit_app'
      (f := spaceEtaleToStackToposHom t B hV hW) (O := O₁[B, V, hV, hW, t]) (N := M)
    rw [h2]
    exact hu _
  · apply Stacks.Sheaves.PushforwardEssentialImage.isIso_of_isIso_moduleSheafFunctor_map
    have h3 := Stacks.Sheaves.RingedToposModules.moduleSheafFunctor_map_toposModulesHomEquiv_symm
      (f := spaceEtaleToStackToposHom t B hV hW) (O := O₁[B, V, hV, hW, t])
      (G := (Stacks.Sheaves.RingedToposModules.directImageModules
        (spaceEtaleToStackToposHom t B hV hW) O₁[B, V, hV, hW, t]).obj N) (F := N) (𝟙 _)
    rw [show (Stacks.Sheaves.RingedToposModules.inverseImageAdjDirectImageModules
        (spaceEtaleToStackToposHom t B hV hW) O₁[B, V, hV, hW, t]).counit.app N =
        (Stacks.Sheaves.RingedToposModules.toposModulesHomEquiv
          (spaceEtaleToStackToposHom t B hV hW) O₁[B, V, hV, hW, t] _ N).symm (𝟙 _) from rfl,
      h3, CategoryTheory.Functor.map_id]
    have h4 : ∀ {X : Sheaf Jtop[B, V, hV, hW, t] (Type (u + 1))} {Y : Sheaf Ktop[W] (Type (u + 1))}
        (g : X ⟶ (spaceEtaleToStackToposHom t B hV hW).pushforward.obj Y),
        ((spaceEtaleToStackToposHom t B hV hW).adj.homEquiv X Y).symm g =
          (spaceEtaleToStackToposHom t B hV hW).inverseImage.map g ≫
            (spaceEtaleToStackToposHom t B hV hW).adj.counit.app Y :=
      fun g => Adjunction.homEquiv_counit _ _ _ g
    first
      | (rw [h4, CategoryTheory.Functor.map_id, Category.id_comp]; exact hc _)
      | (erw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
         exact hc _)
      | (simp only [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
         exact hc _)

/-- `schemeSiteExtensionFunctor` is additive. -/
theorem schemeSiteExtensionFunctor_additive {W V : Scheme.{u}} (t : W ⟶ V)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hV : B.Contains V) (hW : B.Contains W) :
    (schemeSiteExtensionFunctor t B hV hW).Additive := by
  let Fi := Stacks.CategoryTheory.Sheaf.inverseImageTargetModules.{u + 1, u + 1, u + 1, u + 1, u, u}
    Ktop[W] Jtop[B, V, hV, hW, t] (spaceEtaleToStackToposHom t B hV hW)
    (B := ULs[B, V, hV, hW, t])
  let Fr := Stacks.CategoryTheory.Sheaf.squareRestrict.{u + 1, u + 1, u + 1} Ktop[W]
    (CategoryTheory.inv (spaceEtale_eTgt t B hV hW).hom)
  have hFi : Fi.Additive := Stacks.CategoryTheory.Sheaf.inverseImageTargetModules_additive _ _ _
  have hFr : Fr.Additive := inferInstance
  have hFA : (Fi ⋙ Fr).Additive := inferInstance
  exact hFA

/-- `schemeSiteExtensionFunctor` is an equivalence of categories: it is the inverse image of
sheaves of modules along an equivalence of topoi, followed by restriction of scalars along a ring
isomorphism. -/
theorem schemeSiteExtensionFunctor_isEquivalence {W V : Scheme.{u}} (t : W ⟶ V)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hV : B.Contains V) (hW : B.Contains W) :
    (schemeSiteExtensionFunctor t B hV hW).IsEquivalence := by
  obtain ⟨hu, hc⟩ := schemeSiteModules_adj_isIso t B hV hW
  let Fi := Stacks.CategoryTheory.Sheaf.inverseImageTargetModules.{u + 1, u + 1, u + 1, u + 1, u, u}
    Ktop[W] Jtop[B, V, hV, hW, t] (spaceEtaleToStackToposHom t B hV hW)
    (B := ULs[B, V, hV, hW, t])
  let Fr := Stacks.CategoryTheory.Sheaf.squareRestrict.{u + 1, u + 1, u + 1} Ktop[W]
    (CategoryTheory.inv (spaceEtale_eTgt t B hV hW).hom)
  have h1 : Fi.IsEquivalence :=
    (@Adjunction.toEquivalence _ _ _ _ _ _
      (Stacks.Sheaves.RingedToposModules.inverseImageAdjDirectImageModules
        (spaceEtaleToStackToposHom t B hV hW) O₁[B, V, hV, hW, t]) hu hc).isEquivalence_functor
  have h2 : Fr.IsEquivalence :=
    (Stacks.CategoryTheory.Sheaf.targetModulesTransport.{u + 1, u + 1, u + 1} Ktop[W]
      (asIso (spaceEtale_eTgt t B hV hW).hom)).isEquivalence_functor
  have h3 : (Fi ⋙ Fr).IsEquivalence := inferInstance
  exact h3

/-- The ring comparison `schemeSitePsi` is the unit of the inverse image of rings along
`spaceEtaleToStackToposHom`, followed by the restriction comparison and the target ring
comparison `spaceEtale_eTgt`. -/
private theorem schemeSiteRingUnit_comp {W V : Scheme.{u}} (t : W ⟶ V)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hV : B.Contains V) (hW : B.Contains W) :
    (Stacks.Sheaves.ToposPushforward.ringUnit (spaceEtaleToStackToposHom t B hV hW)
        O₁[B, V, hV, hW, t] :
        O₁[B, V, hV, hW, t] ⟶ Stacks.Sheaves.ToposPullback.pullbackRingSheaf
          Jtop[B, V, hV, hW, t]
          ((Ffun[t, B, hV, hW]).sheafPushforwardContinuous (Type (u + 1))
            Jtop[B, V, hV, hW, t] Ktop[W])
          (Stacks.SheafOfModules.Tensor.ringSheaf
            ((spaceEtaleToStackToposHom t B hV hW).inverseImageRing.obj
              ULs[B, V, hV, hW, t]))) ≫
      (Stacks.Sheaves.ToposPullback.restrictionRingIso Jtop[B, V, hV, hW, t] Ktop[W]
        Ffun[t, B, hV, hW]
        (Stacks.SheafOfModules.Tensor.ringSheaf
          ((spaceEtaleToStackToposHom t B hV hW).inverseImageRing.obj
            ULs[B, V, hV, hW, t]))).hom ≫
      ((Ffun[t, B, hV, hW]).sheafPushforwardContinuous RingCat.{u + 1}
        Jtop[B, V, hV, hW, t] Ktop[W]).map
        ((sheafCompose Ktop[W] (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          (spaceEtale_eTgt t B hV hW).hom) =
    (schemeSitePsi t B hV hW).hom := by
  obtain ⟨-, -, heTgt⟩ := spaceEtale_ringSquare_eTgt t t (𝟙 V) (Category.comp_id t) B hV hW hV
  have hU : (spaceEtaleToStackToposHom t B hV hW).adj.unit.app
        ((sheafCompose Jtop[B, V, hV, hW, t] (forget CommRingCat.{u + 1})).obj ULs[B, V, hV, hW, t]) ≫
      ((Ffun[t, B, hV, hW]).sheafPushforwardContinuous (Type (u + 1))
          Jtop[B, V, hV, hW, t] Ktop[W]).map
        ((sheafCompose Ktop[W] (forget CommRingCat.{u + 1})).map (spaceEtale_eTgt t B hV hW).hom) =
      (sheafCompose Jtop[B, V, hV, hW, t] (forget CommRingCat.{u + 1})).map
        (spaceEtaleStructureSheafIso t B hV hW).hom := by
    rw [heTgt]
    exact ((spaceEtaleToStackToposHom t B hV hW).adj.homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  have hψ : (sheafCompose Jtop[B, V, hV, hW, t] (forget RingCat.{u + 1})).map
      (schemeSitePsi t B hV hW).hom =
      (sheafCompose Jtop[B, V, hV, hW, t] (forget CommRingCat.{u + 1})).map
        (spaceEtaleStructureSheafIso t B hV hW).hom :=
    Stacks.CategoryTheory.Sheaf.hom_ext_sections fun X s => by
      have h := spaceEtaleStructureSheafIso_apply t B hV hW X.unop s
      dsimp only at h
      refine Eq.trans ?_ h.symm
      rfl
  apply (sheafCompose Jtop[B, V, hV, hW, t] (forget RingCat.{u + 1})).map_injective
  refine Stacks.CategoryTheory.Sheaf.hom_ext_sections fun X s => ?_
  exact congrArg (fun m => ConcreteCategory.hom
    ((Stacks.CategoryTheory.Sheaf.sectionsFunctor Jtop[B, V, hV, hW, t] X).map m) s) (hU.trans hψ.symm)

set_option backward.isDefEq.respectTransparency false in
/-- Restricting `schemeSiteExtensionFunctor` along the ring comparison `schemeSitePsi` is the
identity of universe-lifted small etale modules of the scheme space. -/
theorem schemeSiteExtensionFunctor_pushforwardIso {W V : Scheme.{u}} (t : W ⟶ V)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hV : B.Contains V) (hW : B.Contains W) :
    Nonempty (schemeSiteExtensionFunctor t B hV hW ⋙
        SheafOfModules.pushforward.{u + 1} (F := Ffun[t, B, hV, hW])
          (J := Jtop[B, V, hV, hW, t]) (K := Ktop[W]) (schemeSitePsi t B hV hW).hom ≅
      𝟭 (Stacks.AlgebraicGeometry.Space.smallEtaleModulesULift B V hV
        (Ysp[B, V, hV, hW, t]))) := by
  obtain ⟨hu, -⟩ := schemeSiteModules_adj_isIso t B hV hW
  let uX := spaceEtaleToStackToposHom t B hV hW
  let eT := spaceEtale_eTgt t B hV hW
  let P := (Ffun[t, B, hV, hW]).sheafPushforwardContinuous (Type (u + 1))
    Jtop[B, V, hV, hW, t] Ktop[W]
  let Rb := Stacks.SheafOfModules.Tensor.ringSheaf (uX.inverseImageRing.obj ULs[B, V, hV, hW, t])
  let Sring := ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)
  let τ : Rb ⟶ Sring :=
    (sheafCompose Ktop[W] (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map eT.hom
  let ν : O₁[B, V, hV, hW, t] ⟶ Stacks.Sheaves.ToposPullback.pullbackRingSheaf
      Jtop[B, V, hV, hW, t] P Rb :=
    Stacks.Sheaves.ToposPushforward.ringUnit uX O₁[B, V, hV, hW, t]
  have key : Stacks.Sheaves.ToposPullback.restrictionPushforwardRingMap Jtop[B, V, hV, hW, t]
      Ktop[W] Ffun[t, B, hV, hW] Rb Sring τ O₁[B, V, hV, hW, t] ν =
      (schemeSitePsi t B hV hW).hom :=
    schemeSiteRingUnit_comp t B hV hW
  have hunit : IsIso (Stacks.Sheaves.RingedToposModules.inverseImageAdjDirectImageModules uX
      O₁[B, V, hV, hW, t]).unit :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _
      (Stacks.Sheaves.RingedToposModules.inverseImageAdjDirectImageModules uX
        O₁[B, V, hV, hW, t]).unit hu
  let L := Stacks.CategoryTheory.Sheaf.inverseImageTargetModules.{u + 1, u + 1, u + 1, u + 1, u, u}
    Ktop[W] Jtop[B, V, hV, hW, t] uX (B := ULs[B, V, hV, hW, t])
  let κR := Stacks.CategoryTheory.Sheaf.squareRestrict.{u + 1, u + 1, u + 1} Ktop[W]
    (CategoryTheory.inv eT.hom)
  let D := Stacks.Sheaves.ToposPullback.pullbackModuleFunctor Jtop[B, V, hV, hW, t] P Rb ⋙
    SheafOfModules.restrictScalars.{u + 1} ν
  let i1 := eqToIso (congrArg (fun φ => SheafOfModules.pushforward.{u + 1}
    (F := Ffun[t, B, hV, hW]) (J := Jtop[B, V, hV, hW, t]) (K := Ktop[W]) φ) key.symm)
  let i2 := (Stacks.Sheaves.ToposPullback.pushforwardRestrictionModulesIso Jtop[B, V, hV, hW, t]
    Ktop[W] Ffun[t, B, hV, hW] Rb Sring τ O₁[B, V, hV, hW, t] ν).symm
  let i3 := (Stacks.CategoryTheory.Sheaf.targetModulesTransport.{u + 1, u + 1, u + 1} Ktop[W]
    (asIso eT.hom)).unitIso.symm
  let i4 : L ⋙ D ≅ 𝟭 _ := (@asIso _ _ _ _ (Stacks.Sheaves.RingedToposModules.inverseImageAdjDirectImageModules uX
      O₁[B, V, hV, hW, t]).unit hunit).symm
  exact ⟨Functor.isoWhiskerLeft L (Functor.isoWhiskerLeft κR (i1 ≪≫ i2)) ≪≫
    Functor.isoWhiskerLeft L ((Functor.associator κR _ D).symm ≪≫ Functor.isoWhiskerRight i3 D ≪≫
      Functor.leftUnitor D) ≪≫ i4⟩

end HodgeAtoms.Stack
