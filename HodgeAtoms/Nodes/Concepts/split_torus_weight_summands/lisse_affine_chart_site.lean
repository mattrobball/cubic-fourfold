module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smoothChartSheafDescent
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.lisseEtaleAugmentationChartTopology.space_preserving
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
public import HodgeAtoms.Nodes.def.stack_layer.represented_global_sections_evaluation.api
public import HodgeAtoms.Nodes.def.stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
public import HodgeAtoms.Nodes.def.stack_layer.scheme_point.api
public import HodgeAtoms.Nodes.def.stack_layer.scheme_point.api.schemePoint_map
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import StacksFrontier.AlgebraicGeometry.Topologies.CartesianFlatAffineSite
public import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentOnSiteOfPresentation
public import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentDenseSubsite
public import StacksFrontier.AlgebraicGeometry.TwistBaseChange.DegreewiseIso
public import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentRestrictScalars

public import StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.TerminalBaseChangeCorepresentation
public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans IsMulCommutative

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

local instance lisseStrongTransCategory {X Y : SchPseudofunctor.{u}} :
    Category (Pseudofunctor.StrongTrans X Y) :=
  Bicategory.homCategory X Y

/-- The affine scheme charts of a stack in groupoids inside the smooth chart category. -/
def IsAffineSchemeChart {Z : StackInGroupoids.{u}}
    (U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth) : Prop :=
  ∃ A : Scheme.{u}, IsAffine A ∧ Nonempty (U.V ≅ AlgSpace.ofScheme.obj A)

/-- The full subcategory of the smooth chart category consisting of affine scheme charts. -/
abbrev AffineSchemeChart (Z : StackInGroupoids.{u}) :=
  ObjectProperty.FullSubcategory (fun U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth =>
    IsAffineSchemeChart U)

noncomputable def affineChartScheme {Z : StackInGroupoids.{u}} (X : AffineSchemeChart Z) : Scheme.{u} :=
  Classical.choose X.property

theorem chartScheme_isAffine {Z : StackInGroupoids.{u}} (X : AffineSchemeChart Z) :
    IsAffine (affineChartScheme X) :=
  (Classical.choose_spec X.property).1

noncomputable def chartIso {Z : StackInGroupoids.{u}} (X : AffineSchemeChart Z) :
    X.1.V ≅ AlgSpace.ofScheme.obj (affineChartScheme X) :=
  Classical.choice (Classical.choose_spec X.property).2

noncomputable def chartPresheafIso {Z : StackInGroupoids.{u}} (X : AffineSchemeChart Z) :
    X.1.V.obj ≅ yoneda.obj (affineChartScheme X) :=
  let e := chartIso X
  { hom := e.hom.hom
    inv := e.inv.hom
    hom_inv_id := congrArg (fun k : X.1.V ⟶ X.1.V => k.hom) e.hom_inv_id
    inv_hom_id := congrArg (fun k : AlgSpace.ofScheme.obj (affineChartScheme X) ⟶
      AlgSpace.ofScheme.obj (affineChartScheme X) => k.hom) e.inv_hom_id }

/-- Pure renaming: the inclusion of the full subcategory of affine scheme charts. -/
abbrev affineChartInclusion (Z : StackInGroupoids.{u}) :
    AffineSchemeChart Z ⥤ AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth :=
  ObjectProperty.ι (fun U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth =>
    IsAffineSchemeChart U)

instance chartInclusion_full (Z : StackInGroupoids.{u}) : (affineChartInclusion Z).Full :=
  (ObjectProperty.fullyFaithfulι
    (fun U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth =>
      IsAffineSchemeChart U)).full

instance chartInclusion_faithful (Z : StackInGroupoids.{u}) : (affineChartInclusion Z).Faithful :=
  (ObjectProperty.fullyFaithfulι
    (fun U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth =>
      IsAffineSchemeChart U)).faithful

noncomputable def chartSchemeMap {Z : StackInGroupoids.{u}} {X Y : AffineSchemeChart Z}
    (f : X ⟶ Y) : affineChartScheme X ⟶ affineChartScheme Y :=
  Functor.preimage AlgSpace.ofScheme
    ((chartIso X).inv ≫ (EtaleSiteHom.φ ((affineChartInclusion Z).map f)) ≫ (chartIso Y).hom)

theorem ofScheme_map_chartSchemeMap {Z : StackInGroupoids.{u}} {X Y : AffineSchemeChart Z}
    (f : X ⟶ Y) :
    AlgSpace.ofScheme.map (chartSchemeMap f) =
      (chartIso X).inv ≫ (EtaleSiteHom.φ ((affineChartInclusion Z).map f)) ≫ (chartIso Y).hom := by
  unfold chartSchemeMap
  exact Functor.map_preimage AlgSpace.ofScheme _

theorem isEtaleSpaceHom_ofSchemeMap {A B : Scheme.{u}} (f : A ⟶ B) [Etale f] :
    IsEtaleSpaceHom (AlgSpace.ofScheme.map f) := by
  rw [isEtaleSpaceHom_iff]
  change IsRepresentableWith (HoldsViaSome @Etale)
    (HodgeAtoms.schemeStackMap f)
  exact schemeStackMap_representableEtale f

noncomputable def chartSchemeFunctor (Z : StackInGroupoids.{u}) :
    AffineSchemeChart Z ⥤ Scheme.{u} where
  obj := affineChartScheme
  map := chartSchemeMap
  map_id X := by
    apply Functor.map_injective AlgSpace.ofScheme
    rw [ofScheme_map_chartSchemeMap]
    have hφid : EtaleSiteHom.φ ((affineChartInclusion Z).map (𝟙 X)) = 𝟙 X.1.V := rfl
    rw [hφid, AlgSpace.ofScheme.map_id]
    have hcancel : (chartIso X).inv ≫ (chartIso X).hom =
        𝟙 (AlgSpace.ofScheme.obj (affineChartScheme X)) := (chartIso X).inv_hom_id
    simp [hcancel]
  map_comp := fun {X Y W} f g => by
    apply Functor.map_injective AlgSpace.ofScheme
    rw [ofScheme_map_chartSchemeMap]
    simp only [Functor.map_comp]
    rw [ofScheme_map_chartSchemeMap, ofScheme_map_chartSchemeMap, EtaleSiteHom.comp_φ]
    have hcancel : (chartIso Y).hom ≫ (chartIso Y).inv = 𝟙 Y.1.V :=
      (chartIso Y).hom_inv_id
    simp [hcancel]

abbrev chartTopology (Z : StackInGroupoids.{u}) :
    GrothendieckTopology (AffineSchemeChart Z) :=
  (affineChartInclusion Z).restrictedTopology
    (chartEtaleTopology Z.toSchPseudofunctor @Smooth)


theorem globalFunctionsEquivOfIso_naturality {W V : Scheme.{u}ᵒᵖ ⥤ Type u}
    {A B : Scheme.{u}} (eW : W ≅ yoneda.obj A) (eV : V ≅ yoneda.obj B)
    (φ : W ⟶ V) (g : A ⟶ B)
    (hg : yoneda.map g = eW.inv ≫ φ ≫ eV.hom) (s : globalFunctions V) :
    globalFunctionsEquivOfIso eW (globalFunctionsMap φ s) =
      g.appTop.hom (globalFunctionsEquivOfIso eV s) := by
  let t : globalFunctions (yoneda.obj B) := globalFunctionsMap eV.inv s
  have hcomp : eW.inv ≫ φ = yoneda.map g ≫ eV.inv := by
    rw [hg]
    simp [Category.assoc, eV.hom_inv_id]
  have heq : globalFunctionsMap eW.inv (globalFunctionsMap φ s) =
      globalFunctionsMap (yoneda.map g) t := by
    calc
      globalFunctionsMap eW.inv (globalFunctionsMap φ s)
          = globalFunctionsMap (eW.inv ≫ φ) s := globalFunctionsMap_comp_apply eW.inv φ s
      _ = globalFunctionsMap (yoneda.map g ≫ eV.inv) s := by rw [hcomp]
      _ = globalFunctionsMap (yoneda.map g) (globalFunctionsMap eV.inv s) :=
            (globalFunctionsMap_comp_apply (yoneda.map g) eV.inv s).symm
      _ = globalFunctionsMap (yoneda.map g) t := rfl
  calc
    globalFunctionsEquivOfIso eW (globalFunctionsMap φ s)
        = representedGlobalSectionsEvaluation A (globalFunctionsMap eW.inv (globalFunctionsMap φ s)) :=
            globalFunctionsEquivOfIso_apply eW _
    _ = representedGlobalSectionsEvaluation A (globalFunctionsMap (yoneda.map g) t) := by rw [heq]
    _ = g.appTop.hom (representedGlobalSectionsEvaluation B t) := by
          have h := representedGlobalSectionsEvaluation_transport B A g
            (representedGlobalSectionsEvaluation B t)
          rw [RingEquiv.symm_apply_apply] at h
          have h2 := congrArg (representedGlobalSectionsEvaluation A) h
          rw [RingEquiv.apply_symm_apply] at h2
          simpa using h2
    _ = g.appTop.hom (globalFunctionsEquivOfIso eV s) := by
          rw [globalFunctionsEquivOfIso_apply]

abbrev chartRestrictedRings (Z : StackInGroupoids.{u}) :
    (AffineSchemeChart Z)ᵒᵖ ⥤ CommRingCat.{u + 1} :=
  (affineChartInclusion Z).op ⋙ structurePresheaf Z.toSchPseudofunctor @Smooth

noncomputable def chartLiftedRings (Z : StackInGroupoids.{u}) :
    (AffineSchemeChart Z)ᵒᵖ ⥤ CommRingCat.{u + 1} :=
  Stacks.Sites.liftedSchemeRings.{u, u + 1, u + 1, u + 1} (chartSchemeFunctor Z)

noncomputable def chartRingEquiv (Z : StackInGroupoids.{u}) (X : AffineSchemeChart Z) :
    (chartRestrictedRings Z).obj (op X) ≃+* (chartLiftedRings Z).obj (op X) := by
  let e := globalFunctionsEquivOfIso (chartPresheafIso X)
  exact e.trans (ULift.ringEquiv.{u, u + 1} (R := (↑Γ(affineChartScheme X, ⊤) : Type u))).symm

theorem chartRingEquiv_naturality (Z : StackInGroupoids.{u}) {X Y : AffineSchemeChart Z}
    (f : X ⟶ Y)
    (s : (chartRestrictedRings Z).obj (op Y)) :
    (chartRingEquiv Z X) (((chartRestrictedRings Z).map f.op).hom s) =
      ((chartLiftedRings Z).map f.op).hom ((chartRingEquiv Z Y) s) := by
  -- both are ULift wrappers of the same global-functions identification
  have hbase : globalFunctionsEquivOfIso (chartPresheafIso X)
        (((chartRestrictedRings Z).map f.op).hom s) =
      (chartSchemeMap f).appTop.hom
        (globalFunctionsEquivOfIso (chartPresheafIso Y) s) := by
    apply globalFunctionsEquivOfIso_naturality (eW := chartPresheafIso X)
      (eV := chartPresheafIso Y)
      (φ := (EtaleSiteHom.φ ((affineChartInclusion Z).map f)).hom)
      (g := chartSchemeMap f)
    · have h := congrArg (fun k : AlgSpace.ofScheme.obj (affineChartScheme X) ⟶
          AlgSpace.ofScheme.obj (affineChartScheme Y) => k.hom)
        (ofScheme_map_chartSchemeMap (Z := Z) f)
      exact h
  change ULift.up (globalFunctionsEquivOfIso (chartPresheafIso X)
      (((chartRestrictedRings Z).map f.op).hom s)) =
    ULift.up ((chartSchemeMap f).appTop.hom
      (globalFunctionsEquivOfIso (chartPresheafIso Y) s))
  rw [hbase]


noncomputable def chartBigCommSheaf (Z : StackInGroupoids.{u}) :
    Sheaf (chartEtaleTopology Z.toSchPseudofunctor @Smooth) CommRingCat.{u + 1} :=
  ⟨structurePresheaf Z.toSchPseudofunctor @Smooth,
    Presheaf.isSheaf_of_isSheaf_comp (chartEtaleTopology Z.toSchPseudofunctor @Smooth)
      (structurePresheaf Z.toSchPseudofunctor @Smooth)
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})
      (structurePresheaf_isSheaf_smoothChart Z)⟩

noncomputable def chartBigRingSheaf (Z : StackInGroupoids.{u}) :
    Sheaf (chartEtaleTopology Z.toSchPseudofunctor @Smooth) RingCat.{u + 1} :=
  TauCeti.SheafOfModules.ringCatSheaf (chartBigCommSheaf Z)

theorem chartBigRingSheaf_isSheaf_eq (Z : StackInGroupoids.{u}) :
    Presheaf.IsSheaf (chartEtaleTopology Z.toSchPseudofunctor @Smooth)
      (structurePresheaf Z.toSchPseudofunctor @Smooth ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) :=
  structurePresheaf_isSheaf_smoothChart Z

noncomputable def chartBigRingSheafIso (Z : StackInGroupoids.{u}) :
    chartBigRingSheaf Z ≅ chartStructureSheaf Z.toSchPseudofunctor @Smooth := by
  let K := chartEtaleTopology Z.toSchPseudofunctor @Smooth
  let P' : (AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth)ᵒᵖ ⥤ RingCat.{u + 1} :=
    structurePresheaf Z.toSchPseudofunctor @Smooth ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1}
  have hP' : Presheaf.IsSheaf K P' := chartBigRingSheaf_isSheaf_eq Z
  let e : P' ≅ sheafify K P' := CategoryTheory.isoSheafify K hP'
  exact ObjectProperty.isoMk
    (fun F : (AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth)ᵒᵖ ⥤ RingCat.{u + 1} =>
      Presheaf.IsSheaf K F)
    e


noncomputable def chartRestrictedRingsIsoComm (Z : StackInGroupoids.{u}) :
    chartRestrictedRings Z ≅ chartLiftedRings Z :=
  NatIso.ofComponents
    (fun X =>
      { hom := CommRingCat.ofHom (chartRingEquiv Z (unop X)).toRingHom
        inv := CommRingCat.ofHom (chartRingEquiv Z (unop X)).symm.toRingHom
        hom_inv_id := by
          apply CommRingCat.hom_ext
          ext x
          change (chartRingEquiv Z (unop X)).symm ((chartRingEquiv Z (unop X)) x) = x
          exact (chartRingEquiv Z (unop X)).symm_apply_apply x
        inv_hom_id := by
          apply CommRingCat.hom_ext
          ext x
          change (chartRingEquiv Z (unop X)) ((chartRingEquiv Z (unop X)).symm x) = x
          exact (chartRingEquiv Z (unop X)).apply_symm_apply x })
    (by
      intro X Y f
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro s
      have h := chartRingEquiv_naturality Z (unop f) s
      have hop : (unop f).op = f := rfl
      rw [hop] at h
      change (chartRingEquiv Z (unop Y))
          ((CommRingCat.Hom.hom
            ((structurePresheaf Z.toSchPseudofunctor @Smooth).map f.unop.hom.op)) s) =
        (CommRingCat.Hom.hom ((chartLiftedRings Z).map f))
          ((chartRingEquiv Z (unop X)) s)
      exact h)

noncomputable def chartRestrictedRingsIsoRing (Z : StackInGroupoids.{u}) :
    (chartRestrictedRings Z ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) ≅
      (chartLiftedRings Z ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) :=
  NatIso.ofComponents
    (fun X => (forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).mapIso
      ((chartRestrictedRingsIsoComm Z).app X))
    (by
      intro X Y f
      exact congrArg (fun k => (forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).map k)
        ((chartRestrictedRingsIsoComm Z).hom.naturality f))

instance chartInclusion_isCoverDense (Z : StackInGroupoids.{u}) :
    (affineChartInclusion Z).IsCoverDense (chartEtaleTopology Z.toSchPseudofunctor @Smooth) := by
  refine ⟨fun U => ?_⟩
  classical
  let K := chartEtaleTopology Z.toSchPseudofunctor @Smooth
  let P := chartEtalePrecoverage Z.toSchPseudofunctor @Smooth
  obtain ⟨W, a, ha⟩ := U.V.property.exists_etaleAtlas
  let φa : AlgSpace.ofScheme.obj W ⟶ U.V := ObjectProperty.homMk a
  have hφa : IsEtaleSpaceHom φa := isEtaleSpaceHom_of_etaleAtlas φa ha
  let I := W.affineOpens
  let φ (i : I) : AlgSpace.ofScheme.obj i.1.toScheme ⟶ U.V :=
    AlgSpace.ofScheme.map i.1.ι ≫ φa
  have hφ (i : I) : IsEtaleSpaceHom (φ i) :=
    isEtaleSpaceHom_comp _ _ (isEtaleSpaceHom_ofSchemeMap i.1.ι) hφa
  let v (i : I) :
      (ofAlgSpace (AlgSpace.ofScheme.obj i.1.toScheme)).toSchPseudofunctor.StrongTrans
        Z.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.vcomp
      (CategoryTheory.Pseudofunctor.ofPresheafMap (φ i).hom) U.v
  have hv (i : I) : IsRepresentableWith (HoldsViaSome @Smooth) (v i) :=
    smoothChart_precomp_etale (φ i) U.v (hφ i) U.isEtale
  let Uc (i : I) : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth :=
    ⟨AlgSpace.ofScheme.obj i.1.toScheme, v i, hv i⟩
  have hUc (i : I) : IsAffineSchemeChart (Uc i) :=
    ⟨i.1.toScheme, i.2, ⟨Iso.refl _⟩⟩
  let g (i : I) : Uc i ⟶ U :=
    ⟨φ i, Iso.refl (v i)⟩
  let R : Presieve U := Presieve.ofArrows Uc g
  have hP : R ∈ P U := by
    refine ⟨?_, ?_⟩
    · intro W' f hf
      cases hf with
      | mk i => exact hφ i
    · intro x
      obtain ⟨w, hw⟩ := etaleAtlas_points_surjective a ha x
      have hmem : w ∈ ⨆ i : I, (i : W.Opens) := by
        have := congrArg (fun O : W.Opens => w ∈ O)
          (AlgebraicGeometry.iSup_affineOpens_eq_top W)
        simpa using this
      rw [TopologicalSpace.Opens.mem_iSup] at hmem
      obtain ⟨i, hwi⟩ := hmem
      let y : i.1.toScheme := ⟨w, hwi⟩
      refine ⟨Uc i, g i, ⟨i⟩, schemePoint i.1.toScheme y, ?_⟩
      have hscheme : Points.map (yoneda.map i.1.ι)
          (schemePoint i.1.toScheme y) = schemePoint W w := by
        rw [schemePoint_map]
        rfl
      have hcomp : (φ i).hom = (yoneda.map i.1.ι) ≫ a := by
        change (AlgSpace.ofScheme.map i.1.ι ≫ φa).hom = _
        rfl
      calc Points.map (EtaleSiteHom.φ (g i)).hom (schemePoint i.1.toScheme y)
          = Points.map (φ i).hom (schemePoint i.1.toScheme y) := rfl
        _ = Points.map ((yoneda.map i.1.ι) ≫ a) (schemePoint i.1.toScheme y) := rfl
        _ = Points.map a (Points.map (yoneda.map i.1.ι)
              (schemePoint i.1.toScheme y)) :=
              HodgeAtoms.Stack.pointsMap_comp _ _ _
        _ = Points.map a (schemePoint W w) := by rw [hscheme]
        _ = x := hw
  have hgen : Sieve.generate R ∈ K U := Precoverage.generate_mem_toGrothendieck hP
  refine K.superset_covering ?_ hgen
  rw [Sieve.generate_le_iff]
  intro Y f hf
  cases hf with
  | mk i =>
      refine ⟨⟨⟨Uc i, hUc i⟩, 𝟙 ((affineChartInclusion Z).obj ⟨Uc i, hUc i⟩),
        show (affineChartInclusion Z).obj ⟨Uc i, hUc i⟩ ⟶ U from g i, ?_⟩⟩
      exact Category.id_comp (g i)

instance chartInclusion_isDenseSubsite (Z : StackInGroupoids.{u}) :
    (affineChartInclusion Z).IsDenseSubsite (chartTopology Z)
      (chartEtaleTopology Z.toSchPseudofunctor @Smooth) :=
  inferInstance

/-- Smooth-chart restriction of a quasi-coherent module across affine chart morphisms is
scalar extension. -/
noncomputable def chartRestrictedRingSheaf (Z : StackInGroupoids.{u}) :
    Sheaf (chartTopology Z) RingCat.{u + 1} :=
  ((affineChartInclusion Z).sheafPushforwardContinuous RingCat.{u + 1}
    (chartTopology Z) (chartEtaleTopology Z.toSchPseudofunctor @Smooth)).obj
      (chartBigRingSheaf Z)

noncomputable def chartRestrictedRingSheafObjIso (Z : StackInGroupoids.{u}) :
    (chartRestrictedRingSheaf Z).obj ≅
      (chartRestrictedRings Z ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) :=
  (Functor.associator (affineChartInclusion Z).op
    (structurePresheaf Z.toSchPseudofunctor @Smooth)
    (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).symm

noncomputable def chartLiftedRingSheaf (Z : StackInGroupoids.{u}) :
    Sheaf (chartTopology Z) RingCat.{u + 1} :=
  let h : Presheaf.IsSheaf (chartTopology Z)
      (chartRestrictedRings Z ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) :=
    (Presheaf.isSheaf_of_iso_iff (chartRestrictedRingSheafObjIso Z)).mp
      (chartRestrictedRingSheaf Z).property
  ⟨chartLiftedRings Z ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1},
    (Presheaf.isSheaf_of_iso_iff (chartRestrictedRingsIsoRing Z)).mp h⟩

noncomputable def chartRestrictedRingSheafIsoLifted (Z : StackInGroupoids.{u}) :
    chartRestrictedRingSheaf Z ≅ chartLiftedRingSheaf Z :=
  ObjectProperty.isoMk
    (fun F : (AffineSchemeChart Z)ᵒᵖ ⥤ RingCat.{u + 1} =>
      Presheaf.IsSheaf (chartTopology Z) F)
    (chartRestrictedRingSheafObjIso Z ≪≫ chartRestrictedRingsIsoRing Z)


noncomputable def chartModuleBig (Z : StackInGroupoids.{u})
    (M : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth)) :
    SheafOfModules.{u + 1} (chartBigRingSheaf Z) :=
  (SheafOfModules.restrictScalars.{u + 1} (chartBigRingSheafIso Z).hom).obj M

theorem chartModuleBig_isQuasicoherent (Z : StackInGroupoids.{u})
    (M : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))
    (hM : M.IsQuasicoherent) :
    Stacks.SheafOfModules.IsQuasicoherentOnSite (chartModuleBig Z M) :=
  Stacks.SheafOfModules.isQuasicoherentOnSite_restrictScalars_of_isIso
    (chartBigRingSheafIso Z).hom M
    (Stacks.SheafOfModules.isQuasicoherentOnSite_of_isQuasicoherent M)

noncomputable def chartModuleSmall (Z : StackInGroupoids.{u})
    (N : SheafOfModules.{u + 1} (chartBigRingSheaf Z)) :
    SheafOfModules.{u + 1} (chartRestrictedRingSheaf Z) :=
  (SheafOfModules.pushforward.{u + 1} (𝟙 (chartRestrictedRingSheaf Z))).obj N

theorem chartModuleSmall_isQuasicoherent (Z : StackInGroupoids.{u})
    (N : SheafOfModules.{u + 1} (chartBigRingSheaf Z))
    (hN : Stacks.SheafOfModules.IsQuasicoherentOnSite N) :
    Stacks.SheafOfModules.IsQuasicoherentOnSite (chartModuleSmall Z N) := by
  haveI : ∀ (X : AffineSchemeChart Z),
      (Over.post (X := X) (affineChartInclusion Z)).IsDenseSubsite
        ((chartTopology Z).over X)
        ((chartEtaleTopology Z.toSchPseudofunctor @Smooth).over ((affineChartInclusion Z).obj X)) :=
    fun X => Stacks.Sites.overPost_isDenseSubsite (affineChartInclusion Z) X
  exact Stacks.SheafOfModules.isQuasicoherentOnSite_restriction (C := AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth)
    (D := AffineSchemeChart Z) (J := chartEtaleTopology Z.toSchPseudofunctor @Smooth)
    (K := chartTopology Z) (affineChartInclusion Z) (chartBigRingSheaf Z) N hN

noncomputable def chartModuleLifted (Z : StackInGroupoids.{u})
    (N : SheafOfModules.{u + 1} (chartRestrictedRingSheaf Z)) :
    SheafOfModules.{u + 1} (chartLiftedRingSheaf Z) :=
  (SheafOfModules.restrictScalars.{u + 1} (chartRestrictedRingSheafIsoLifted Z).inv).obj N

theorem chartModuleLifted_isQuasicoherent (Z : StackInGroupoids.{u})
    (N : SheafOfModules.{u + 1} (chartRestrictedRingSheaf Z))
    (hN : Stacks.SheafOfModules.IsQuasicoherentOnSite N) :
    Stacks.SheafOfModules.IsQuasicoherentOnSite (chartModuleLifted Z N) :=
  Stacks.SheafOfModules.isQuasicoherentOnSite_restrictScalars_of_isIso
    (chartRestrictedRingSheafIsoLifted Z).inv N hN

/-- Constructor for the affine scheme chart predicate from an identification with an affine scheme. -/
theorem isAffineSchemeChart_of_iso {Z : StackInGroupoids.{u}}
    {U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth}
    {A : Scheme.{u}} (hA : IsAffine A) (e : U.V ≅ AlgSpace.ofScheme.obj A) :
    IsAffineSchemeChart U :=
  ⟨A, hA, ⟨e⟩⟩

/-- The restricted commutative rings of an affine chart agree with the sections of the big
ring sheaf. -/
noncomputable def chartRestrictedRingsBigEquiv (Z : StackInGroupoids.{u}) (X : AffineSchemeChart Z) :
    ((chartRestrictedRings Z ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).obj (op X)) ≃+*
      ((chartBigRingSheaf Z).obj.obj (op X.1)) := by
  unfold chartBigRingSheaf chartBigCommSheaf
  exact RingEquiv.refl _

theorem chartRestrictedRingsBigEquiv_naturality (Z : StackInGroupoids.{u})
    {X Y : AffineSchemeChart Z} (a : Y ⟶ X)
    (r : ((chartRestrictedRings Z ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).obj (op X))) :
    chartRestrictedRingsBigEquiv Z Y
        (((chartRestrictedRings Z ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).map a.op).hom r) =
      ((chartBigRingSheaf Z).obj.map ((affineChartInclusion Z).map a).op).hom
        (chartRestrictedRingsBigEquiv Z X r) := by
  unfold chartRestrictedRingsBigEquiv chartBigRingSheaf chartBigCommSheaf
  rfl

/-- The sections of the big ring sheaf are commutative. -/
theorem chartBigRingSheaf_commSections (Z : StackInGroupoids.{u}) :
    Stacks.TerminalBaseChange.CommSections (chartBigRingSheaf Z).obj := by
  unfold chartBigRingSheaf chartBigCommSheaf TauCeti.SheafOfModules.ringCatSheaf
  exact Stacks.TerminalBaseChange.commSections_comp_forget₂
    (structurePresheaf Z.toSchPseudofunctor @Smooth)

end HodgeAtoms.Stack

