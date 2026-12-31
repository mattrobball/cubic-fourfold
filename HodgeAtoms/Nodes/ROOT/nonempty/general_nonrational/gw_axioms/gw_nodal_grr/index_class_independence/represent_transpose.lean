module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_to_stack_module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_finite_locally_free_zariski
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.represent_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_etale_square_unique
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_to_stack_module.point_pentagon.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scheme_curve_index_comparison_public.curveIndexDirectImageCommShift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])

/-- The comparison identifying the `dmModulePullback` functor with the ringed-topos module
pullback functor, as an isomorphism on the coefficient module. -/
noncomputable def representDmIso {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (M0 : SheafOfModules.{u+1} (Oet[X]))
    (y : X.toSchPseudofunctor.CoGrothendieck) :
    (dmModulePullback (projectiveBundlePoint y) hX
      (schemeStack_isDeligneMumford y.base)).obj M0 ≅
    (Sheaf.modulePullback _ _
      (inducedEtaleRingedToposMorphism (projectiveBundlePoint y) hX
        (schemeStack_isDeligneMumford y.base))).obj M0 :=
  eqToIso (by simp only [HodgeAtoms.dmModulePullback_def, Functor.comp_obj])

/-- The test-pullback comparison of a finite locally free small-étale module with a Cartesian
model, transported along an isomorphism of its coefficient module. -/
noncomputable def representTestPullbackIso {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (L0 : SheafOfModules (structureSheaf X.toSchPseudofunctor))
    (M0 : SheafOfModules.{u+1} (Oet[X]))
    (θ : M0 ≅ (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj L0)
    (y : X.toSchPseudofunctor.CoGrothendieck) :
    projectiveBundleTestEtalePullback hX L0 (projectiveBundlePoint y) ≅
      (dmModulePullback (projectiveBundlePoint y) hX
        (schemeStack_isDeligneMumford y.base)).obj M0 := by
  refine (projectiveBundleTestEtalePullbackIso hX L0 (projectiveBundlePoint y)) ≪≫ ?_
  refine (Sheaf.modulePullback _ _
    (inducedEtaleRingedToposMorphism (projectiveBundlePoint y) hX
      (schemeStack_isDeligneMumford y.base))).mapIso θ.symm ≪≫ ?_
  exact (representDmIso hX M0 y).symm

/-- The native lift isomorphism at a test object, with the test-pullback module identified
through `representTestPullbackIso`. -/
noncomputable def representEtaP {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (L0 : SheafOfModules (structureSheaf X.toSchPseudofunctor))
    (M0 : SheafOfModules.{u+1} (Oet[X]))
    (hM0 : SheafOfModules.isFiniteLocallyFree (Oet[X]) M0)
    (θ : M0 ≅ (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj L0)
    (R : RepresentModels hX M0 hM0)
    (y : X.toSchPseudofunctor.CoGrothendieck) :
    (nativeZariskiModuleLift y.base).obj (R.F0 y) ≅
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism y.base)).obj
        (projectiveBundleTestEtalePullback hX L0 (projectiveBundlePoint y)) :=
  R.eta y ≪≫
    (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism y.base)).mapIso
      (representTestPullbackIso hX L0 M0 θ y).symm

/-- Abstract form of the transpose identity: an equality on the étale site, expressed with an
adjunction counit, determines an equality on the lifted Zariski site. -/
theorem lifted_eq_of_chart_eq
    {C D E F : Type*} [Category C] [Category D] [Category E] [Category F]
    {G : C ⥤ E} {H : D ⥤ F}
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : G ⋙ L₂ ⟶ L₁ ⋙ H)
    {A : C} {B : D} {D0 : E} {A' : E} {B' : F}
    (j : A ≅ R₁.obj B) (k : A' ≅ R₂.obj B')
    (n : D0 ≅ G.obj A) (c : H.obj B ⟶ B') (f : D0 ⟶ A')
    (e : L₁.obj A ≅ B) (e' : L₂.obj A' ≅ B')
    (he : e.hom = L₁.map j.hom ≫ adj₁.counit.app B)
    (he' : e'.hom = L₂.map k.hom ≫ adj₂.counit.app B')
    (hφ : L₂.map f = L₂.map n.hom ≫ α.app A ≫ H.map e.hom ≫ c ≫ e'.inv) :
    f = n.hom ≫ G.map j.hom ≫
      (CategoryTheory.mateEquiv adj₁ adj₂ α).app B ≫ R₂.map c ≫ k.inv := by
  let β := CategoryTheory.mateEquiv adj₁ adj₂ α
  have hL : (adj₂.homEquiv D0 B').symm (f ≫ k.hom) =
      L₂.map n.hom ≫ α.app A ≫ H.map e.hom ≫ c := by
    calc
      (adj₂.homEquiv D0 B').symm (f ≫ k.hom)
          = L₂.map (f ≫ k.hom) ≫ adj₂.counit.app B' := rfl
      _ = L₂.map f ≫ L₂.map k.hom ≫ adj₂.counit.app B' := by
              rw [Functor.map_comp, Category.assoc]
      _ = (L₂.map n.hom ≫ α.app A ≫ H.map e.hom ≫ c ≫ e'.inv) ≫
            L₂.map k.hom ≫ adj₂.counit.app B' := by rw [hφ]
      _ = L₂.map n.hom ≫ α.app A ≫ H.map e.hom ≫ c := by
              have hcancel : e'.inv ≫ (L₂.map k.hom ≫ adj₂.counit.app B') = 𝟙 B' := by
                rw [← he', Iso.inv_hom_id]
              rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
                show e'.inv ≫ L₂.map k.hom ≫ adj₂.counit.app B' = 𝟙 B' from hcancel,
                Category.comp_id]
  have hR : (adj₂.homEquiv D0 B').symm
      (n.hom ≫ G.map j.hom ≫ β.app B ≫ R₂.map c) =
      L₂.map n.hom ≫ α.app A ≫ H.map e.hom ≫ c := by
    calc
      (adj₂.homEquiv D0 B').symm (n.hom ≫ G.map j.hom ≫ β.app B ≫ R₂.map c)
          = L₂.map (n.hom ≫ G.map j.hom ≫ β.app B ≫ R₂.map c) ≫
              adj₂.counit.app B' := rfl
      _ = L₂.map n.hom ≫ L₂.map (G.map j.hom) ≫ L₂.map (β.app B) ≫
            L₂.map (R₂.map c) ≫ adj₂.counit.app B' := by
              simp only [Functor.map_comp, Category.assoc]
      _ = L₂.map n.hom ≫ L₂.map (G.map j.hom) ≫ L₂.map (β.app B) ≫
            adj₂.counit.app (H.obj B) ≫ c := by
              rw [show L₂.map (R₂.map c) ≫ adj₂.counit.app B' =
                adj₂.counit.app (H.obj B) ≫ c from adj₂.counit.naturality c]
      _ = L₂.map n.hom ≫ L₂.map (G.map j.hom) ≫
            (L₂.map (β.app B) ≫ adj₂.counit.app (H.obj B)) ≫ c := by
              simp only [Category.assoc]
      _ = L₂.map n.hom ≫ L₂.map (G.map j.hom) ≫
            (α.app (R₁.obj B) ≫ H.map (adj₁.counit.app B)) ≫ c := by
              rw [CategoryTheory.mateEquiv_counit adj₁ adj₂ α B]
      _ = L₂.map n.hom ≫
            (L₂.map (G.map j.hom) ≫ α.app (R₁.obj B)) ≫
            H.map (adj₁.counit.app B) ≫ c := by
              simp only [Category.assoc]
      _ = L₂.map n.hom ≫
            (α.app A ≫ H.map (L₁.map j.hom)) ≫
            H.map (adj₁.counit.app B) ≫ c := by
              have hnat : L₂.map (G.map j.hom) ≫ α.app (R₁.obj B) =
                  α.app A ≫ H.map (L₁.map j.hom) := by
                simpa only [Functor.comp_map] using (α.naturality j.hom)
              rw [hnat]
      _ = L₂.map n.hom ≫ α.app A ≫
            (H.map (L₁.map j.hom) ≫ H.map (adj₁.counit.app B)) ≫ c := by
              simp only [Category.assoc]
      _ = L₂.map n.hom ≫ α.app A ≫
            H.map (L₁.map j.hom ≫ adj₁.counit.app B) ≫ c := by
              rw [← Functor.map_comp]
      _ = L₂.map n.hom ≫ α.app A ≫ H.map e.hom ≫ c := by
              rw [show L₁.map j.hom ≫ adj₁.counit.app B = e.hom from he.symm]
  have h1 : f ≫ k.hom = n.hom ≫ G.map j.hom ≫ β.app B ≫ R₂.map c :=
    (adj₂.homEquiv D0 B').symm.injective (hL.trans hR.symm)
  have h2 := congrArg (fun g => g ≫ k.inv) h1
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h2

/-- Abstract conjugation identity: pushing a pullback isomorphism through an arrow and
comparing through a natural isomorphism of test pullbacks agrees with the transported
base-change isomorphism. -/
theorem conjugate_testPullback_inv
    {A Bx Bx' : Type*} [Category A] [Category Bx] [Category Bx']
    {Sx : A ⥤ Bx} {Sx' : A ⥤ Bx'} {H : Bx ⥤ Bx'}
    (Nfun : Sx' ≅ Sx ⋙ H)
    {R0 M0 : A} (θ : M0 ≅ R0)
    {Px : Bx} {Px' : Bx'} {Dx : Bx} {Dx' : Bx'}
    (Piso : Px ≅ Sx.obj R0) (Piso' : Px' ≅ Sx'.obj R0)
    (eDm : Dx ≅ Sx.obj M0) (eDm' : Dx' ≅ Sx'.obj M0) :
    H.map ((Piso ≪≫ Sx.mapIso θ.symm ≪≫ eDm.symm).hom) ≫
      (H.map eDm.hom ≫ (Nfun.app M0).inv ≫ eDm'.inv) ≫
      (Piso' ≪≫ Sx'.mapIso θ.symm ≪≫ eDm'.symm).inv =
    H.map Piso.hom ≫ (Nfun.app R0).inv ≫ Piso'.inv := by
  have hnat : (Sx'.mapIso θ.symm).hom ≫ (Nfun.app M0).hom =
      (Nfun.app R0).hom ≫ H.map (Sx.mapIso θ.symm).hom := by
    simpa only [Iso.app_hom, Functor.mapIso_hom, Functor.comp_map] using
      (Nfun.hom.naturality θ.symm.hom)
  have hA : (Nfun.app R0).hom ≫
      (H.map (Sx.mapIso θ.symm).hom ≫ (Nfun.app M0).inv ≫
        (Sx'.mapIso θ.symm).inv) = 𝟙 (Sx'.obj R0) := by
    calc
      (Nfun.app R0).hom ≫
          (H.map (Sx.mapIso θ.symm).hom ≫ (Nfun.app M0).inv ≫
            (Sx'.mapIso θ.symm).inv)
          = ((Nfun.app R0).hom ≫ H.map (Sx.mapIso θ.symm).hom) ≫
              (Nfun.app M0).inv ≫ (Sx'.mapIso θ.symm).inv := by
                simp only [Category.assoc]
      _ = ((Sx'.mapIso θ.symm).hom ≫ (Nfun.app M0).hom) ≫
              (Nfun.app M0).inv ≫ (Sx'.mapIso θ.symm).inv := by
                rw [← hnat]
      _ = (Sx'.mapIso θ.symm).hom ≫ ((Nfun.app M0).hom ≫ (Nfun.app M0).inv) ≫
              (Sx'.mapIso θ.symm).inv := by
                simp only [Category.assoc]
      _ = (Sx'.mapIso θ.symm).hom ≫ (Sx'.mapIso θ.symm).inv := by
                rw [(Nfun.app M0).hom_inv_id, Category.id_comp]
      _ = 𝟙 (Sx'.obj R0) := by rw [Iso.hom_inv_id]
  have hmid : H.map (Sx.mapIso θ.symm).hom ≫ (Nfun.app M0).inv ≫
      (Sx'.mapIso θ.symm).inv = (Nfun.app R0).inv :=
    (cancel_epi (Nfun.app R0).hom).mp
      (hA.trans (Nfun.app R0).hom_inv_id.symm)
  have hcancel1 : H.map eDm.inv ≫ H.map eDm.hom = 𝟙 (H.obj (Sx.obj M0)) := by
    rw [← Functor.map_comp, eDm.inv_hom_id]
    exact H.map_id _
  have hcancel2 : eDm'.inv ≫ eDm'.hom = 𝟙 (Sx'.obj M0) := by
    rw [eDm'.inv_hom_id]
  calc
    H.map ((Piso ≪≫ Sx.mapIso θ.symm ≪≫ eDm.symm).hom) ≫
        (H.map eDm.hom ≫ (Nfun.app M0).inv ≫ eDm'.inv) ≫
        (Piso' ≪≫ Sx'.mapIso θ.symm ≪≫ eDm'.symm).inv
        = H.map Piso.hom ≫ H.map (Sx.mapIso θ.symm).hom ≫ H.map eDm.inv ≫
            H.map eDm.hom ≫ (Nfun.app M0).inv ≫ eDm'.inv ≫ eDm'.hom ≫
            (Sx'.mapIso θ.symm).inv ≫ Piso'.inv := by
              simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
                Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, Category.assoc]
    _ = H.map Piso.hom ≫ H.map (Sx.mapIso θ.symm).hom ≫
          (H.map eDm.inv ≫ H.map eDm.hom) ≫ (Nfun.app M0).inv ≫
          (eDm'.inv ≫ eDm'.hom) ≫ (Sx'.mapIso θ.symm).inv ≫ Piso'.inv := by
            simp only [Category.assoc]
    _ = H.map Piso.hom ≫ H.map (Sx.mapIso θ.symm).hom ≫
          (Nfun.app M0).inv ≫ (Sx'.mapIso θ.symm).inv ≫ Piso'.inv := by
            simp only [hcancel1, hcancel2, Category.comp_id, Category.id_comp]
    _ = H.map Piso.hom ≫
          (H.map (Sx.mapIso θ.symm).hom ≫ (Nfun.app M0).inv ≫
            (Sx'.mapIso θ.symm).inv) ≫ Piso'.inv := by
            simp only [Category.assoc]
    _ = H.map Piso.hom ≫ (Nfun.app R0).inv ≫ Piso'.inv := by rw [hmid]

/-- The test-point pullback comparison agrees with the étale base-change comparison of the
projective-bundle test pullbacks. -/
theorem projectiveBundleEtaleBaseChange_inv_eq {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (L0 : SheafOfModules (structureSheaf X.toSchPseudofunctor))
    (M0 : SheafOfModules.{u+1} (Oet[X]))
    (θ : M0 ≅ (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj L0)
    {x' x : X.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x) :
    (Sheaf.modulePullback _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
        (schemeStack_isDeligneMumford x.base)
        (schemeStack_isDeligneMumford x'.base))).map
        (representTestPullbackIso hX L0 M0 θ x).hom ≫
      (dmPointPullbackIso hX a M0).hom ≫
      (representTestPullbackIso hX L0 M0 θ x').inv =
    (projectiveBundleEtaleBaseChange hX L0 a).inv := by
  let R0 := (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj L0
  let Sx : SheafOfModules.{u+1} (Oet[X]) ⥤ SheafOfModules.{u+1} (Oet[schemeStack x.base]) :=
    Sheaf.modulePullback.{u+1} _ _
      (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hX
        (schemeStack_isDeligneMumford x.base))
  let Sx' : SheafOfModules.{u+1} (Oet[X]) ⥤ SheafOfModules.{u+1} (Oet[schemeStack x'.base]) :=
    Sheaf.modulePullback.{u+1} _ _
      (inducedEtaleRingedToposMorphism (projectiveBundlePoint x') hX
        (schemeStack_isDeligneMumford x'.base))
  let H : SheafOfModules.{u+1} (Oet[schemeStack x.base]) ⥤
      SheafOfModules.{u+1} (Oet[schemeStack x'.base]) :=
    Sheaf.modulePullback.{u+1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
        (schemeStack_isDeligneMumford x.base)
        (schemeStack_isDeligneMumford x'.base))
  let Nfun : Sx' ≅ Sx ⋙ H :=
    Sheaf.modulePullbackTwoIso.{u+1} (dmPointEtaleIso hX a) ≪≫
      Sheaf.modulePullbackCompIso.{u+1}
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hX
          (schemeStack_isDeligneMumford x.base))
        (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
          (schemeStack_isDeligneMumford x.base)
          (schemeStack_isDeligneMumford x'.base))
  let Piso : projectiveBundleTestEtalePullback hX L0 (projectiveBundlePoint x) ≅
      Sx.obj R0 :=
    projectiveBundleTestEtalePullbackIso hX L0 (projectiveBundlePoint x)
  let Piso' : projectiveBundleTestEtalePullback hX L0 (projectiveBundlePoint x') ≅
      Sx'.obj R0 :=
    projectiveBundleTestEtalePullbackIso hX L0 (projectiveBundlePoint x')
  have hconc := conjugate_testPullback_inv (Sx := Sx) (Sx' := Sx') (H := H) Nfun
    (θ := θ) Piso Piso' (representDmIso hX M0 x) (representDmIso hX M0 x')
  rw [dmPointPullbackIso_hom, projectiveBundleEtaleBaseChange_def]
  simp only [Nfun, Piso, Piso', Sx, Sx', H, R0] at hconc
  simp only [representTestPullbackIso, representDmIso] at hconc ⊢
  simp only [dmPointEtaleIso_def hX a] at hconc ⊢
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, Category.assoc,
    eqToIso.hom, eqToIso.inv, eqToHom_map] at hconc ⊢
  exact hconc

/-- Compatibility of the chosen transition morphisms with the native lift isomorphisms at the
lifted Zariski site. -/
theorem represent_transpose_of_representModels {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (L0 : SheafOfModules (structureSheaf X.toSchPseudofunctor))
    (M0 : SheafOfModules.{u+1} (Oet[X]))
    (hM0 : SheafOfModules.isFiniteLocallyFree (Oet[X]) M0)
    (θ : M0 ≅ (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj L0)
    (R : RepresentModels hX M0 hM0)
    {x' x : X.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x)
    (sq : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u+1} a.base)
        (etaleZariskiRingedToposMorphism x'.base))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism x.base)
        (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
          (schemeStack_isDeligneMumford x.base)
          (schemeStack_isDeligneMumford x'.base)))) :
    (nativeZariskiModuleLift x'.base).map (R.phi a) =
      ((asIso (nativeZariskiLift_pullback a.base)).inv.app (R.F0 x)) ≫
      (Sheaf.modulePullback.{u+1} _ _
        (zariskiLiftedRingedToposMorphism.{u, u+1} a.base)).map
          (representEtaP hX L0 M0 hM0 θ R x).hom ≫
      (projectiveBundleZariskiBaseChange a.base sq).app
        (projectiveBundleTestEtalePullback hX L0 (projectiveBundlePoint x)) ≫
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x'.base)).map
        (projectiveBundleEtaleBaseChange hX L0 a).inv ≫
      (representEtaP hX L0 M0 hM0 θ R x').inv := by
  obtain rfl : sq = (schemeEtaleZariskiRingedSquare a.base).choose :=
    (zariskiEtaleSquare_subsingleton a.base).elim sq _
  let αP := fun y : X.toSchPseudofunctor.CoGrothendieck =>
    representTestPullbackIso hX L0 M0 θ y
  let eP := fun y : X.toSchPseudofunctor.CoGrothendieck =>
    R.e y ≪≫ (αP y).symm
  let ηP := fun y : X.toSchPseudofunctor.CoGrothendieck =>
    representEtaP hX L0 M0 hM0 θ R y
  have heP : ∀ y : X.toSchPseudofunctor.CoGrothendieck, (eP y).hom =
      (Sheaf.modulePullback.{u+1} _ _
        (etaleZariskiRingedToposMorphism y.base)).map (ηP y).hom ≫
        (Sheaf.modulePullbackDirectImageAdjunction _ _
          (etaleZariskiRingedToposMorphism y.base)).counit.app
          (projectiveBundleTestEtalePullback hX L0 (projectiveBundlePoint y)) := by
    intro y
    let adj := Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism y.base)
    let L := Sheaf.modulePullback.{u+1} _ _
      (etaleZariskiRingedToposMorphism y.base)
    let R1 := Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism y.base)
    let Dm := (dmModulePullback (projectiveBundlePoint y) hX
      (schemeStack_isDeligneMumford y.base)).obj M0
    let P := projectiveBundleTestEtalePullback hX L0 (projectiveBundlePoint y)
    have hη : (ηP y).hom = (R.eta y).hom ≫ R1.map (αP y).symm.hom := by
      simp only [ηP, representEtaP, αP, R1, Iso.trans_hom, Functor.mapIso_hom]
    have hnat : L.map (R1.map (αP y).symm.hom) ≫ adj.counit.app P =
        adj.counit.app Dm ≫ (αP y).symm.hom := by
      simpa only [L, R1, Dm, P, Functor.comp_map, Functor.id_map] using
        adj.counit.naturality (αP y).symm.hom
    exact (calc
      L.map (ηP y).hom ≫ adj.counit.app P
          = L.map ((R.eta y).hom ≫ R1.map (αP y).symm.hom) ≫
              adj.counit.app P := by rw [hη]
      _ = L.map (R.eta y).hom ≫ L.map (R1.map (αP y).symm.hom) ≫
            adj.counit.app P := by
              simp only [Functor.map_comp, Category.assoc]
      _ = L.map (R.eta y).hom ≫ (adj.counit.app Dm ≫ (αP y).symm.hom) := by
              rw [hnat]
      _ = (L.map (R.eta y).hom ≫ adj.counit.app Dm) ≫ (αP y).symm.hom := by
              simp only [Category.assoc]
      _ = (R.e y).hom ≫ (αP y).symm.hom := by rw [R.he y]
      _ = (eP y).hom := by simp only [eP, Iso.trans_hom]).symm
  have hRe_iso : ∀ y : X.toSchPseudofunctor.CoGrothendieck,
      R.e y = eP y ≪≫ αP y := by
    intro y
    apply Iso.ext
    simp only [eP, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hRe_hom : ∀ y : X.toSchPseudofunctor.CoGrothendieck,
      (R.e y).hom = (eP y).hom ≫ (αP y).hom := by
    intro y
    rw [hRe_iso y]
    rfl
  have hRe_inv : ∀ y : X.toSchPseudofunctor.CoGrothendieck,
      (R.e y).inv = (αP y).inv ≫ (eP y).inv := by
    intro y
    rw [hRe_iso y]
    simp only [Iso.trans_inv]
  have hphiP : ∀ {y' y : X.toSchPseudofunctor.CoGrothendieck} (γ : y' ⟶ y),
      (normalChartEtaleModule y'.base).map (R.phi γ) =
        (normalChartEtaleModulePullbackComparison γ.base).hom.app (R.F0 y) ≫
          (Sheaf.modulePullback.{u+1} _ _
            (inducedEtaleRingedToposMorphism (schemeStackMap γ.base)
              (schemeStack_isDeligneMumford y.base)
              (schemeStack_isDeligneMumford y'.base))).map (eP y).hom ≫
          (projectiveBundleEtaleBaseChange hX L0 γ).inv ≫ (eP y').inv := by
    intro y' y γ
    let Hγ := Sheaf.modulePullback.{u+1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap γ.base)
        (schemeStack_isDeligneMumford y.base)
        (schemeStack_isDeligneMumford y'.base))
    have hconj := projectiveBundleEtaleBaseChange_inv_eq hX L0 M0 θ γ
    calc
      (normalChartEtaleModule y'.base).map (R.phi γ)
          = (normalChartEtaleModulePullbackComparison γ.base).hom.app (R.F0 y) ≫
              Hγ.map (R.e y).hom ≫
              (dmPointPullbackIso hX γ M0).hom ≫ (R.e y').inv := R.hphi γ
      _ = (normalChartEtaleModulePullbackComparison γ.base).hom.app (R.F0 y) ≫
              Hγ.map ((eP y).hom ≫ (αP y).hom) ≫
              (dmPointPullbackIso hX γ M0).hom ≫ (R.e y').inv := by
                rw [hRe_hom y]
      _ = (normalChartEtaleModulePullbackComparison γ.base).hom.app (R.F0 y) ≫
              Hγ.map (eP y).hom ≫ Hγ.map (αP y).hom ≫
              (dmPointPullbackIso hX γ M0).hom ≫ (R.e y').inv := by
                simp only [Functor.map_comp, Category.assoc]
      _ = (normalChartEtaleModulePullbackComparison γ.base).hom.app (R.F0 y) ≫
              Hγ.map (eP y).hom ≫
              (Hγ.map (αP y).hom ≫ (dmPointPullbackIso hX γ M0).hom ≫
                (αP y').inv) ≫ (eP y').inv := by
                rw [hRe_inv y']
                simp only [Category.assoc]
      _ = (normalChartEtaleModulePullbackComparison γ.base).hom.app (R.F0 y) ≫
              Hγ.map (eP y).hom ≫
              (projectiveBundleEtaleBaseChange hX L0 γ).inv ≫ (eP y').inv := by
                rw [show Hγ.map (αP y).hom ≫ (dmPointPullbackIso hX γ M0).hom ≫
                      (αP y').inv = (projectiveBundleEtaleBaseChange hX L0 γ).inv from hconj]
  let A := (nativeZariskiModuleLift x.base).obj (R.F0 x)
  let Px := projectiveBundleTestEtalePullback hX L0 (projectiveBundlePoint x)
  let Px' := projectiveBundleTestEtalePullback hX L0 (projectiveBundlePoint x')
  let D0 := (nativeZariskiModuleLift x'.base).obj
    ((Scheme.Modules.pullback a.base).obj (R.F0 x))
  let Ax' := (nativeZariskiModuleLift x'.base).obj (R.F0 x')
  let G := Sheaf.modulePullback.{u+1} _ _
    (zariskiLiftedRingedToposMorphism.{u, u+1} a.base)
  let H := Sheaf.modulePullback.{u+1} _ _
    (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
      (schemeStack_isDeligneMumford x.base)
      (schemeStack_isDeligneMumford x'.base))
  let L₁ := Sheaf.modulePullback.{u+1} _ _
    (etaleZariskiRingedToposMorphism x.base)
  let R₁ := Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base)
  let L₂ := Sheaf.modulePullback.{u+1} _ _
    (etaleZariskiRingedToposMorphism x'.base)
  let R₂ := Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x'.base)
  let adj₁ := Sheaf.modulePullbackDirectImageAdjunction _ _
    (etaleZariskiRingedToposMorphism x.base)
  let adj₂ := Sheaf.modulePullbackDirectImageAdjunction _ _
    (etaleZariskiRingedToposMorphism x'.base)
  let α := (schemeCurveIndexPullbackSquare a.base
    (schemeEtaleZariskiRingedSquare a.base).choose).hom
  let n : D0 ≅ G.obj A :=
    ((asIso (nativeZariskiLift_pullback a.base)).app (R.F0 x)).symm
  have hn : n.hom = ((asIso (nativeZariskiLift_pullback a.base)).inv.app (R.F0 x)) := by
    simp only [n, Iso.symm_hom, Iso.app_inv]
  have hcomp : (normalChartEtaleModulePullbackComparison a.base).hom.app (R.F0 x) =
      L₂.map n.hom ≫ α.app A := by
    rw [normalChartEtaleModulePullbackComparison_hom_app a.base (R.F0 x)]
    have hsq : squareComparison (schemeEtaleZariskiRingedSquare a.base).choose
          ((nativeZariskiModuleLift x.base).obj (R.F0 x)) =
        α.app A := by
      rw [squareComparison_def]
      have h := congrArg (fun e =>
        e.hom.app ((nativeZariskiModuleLift x.base).obj (R.F0 x)))
        (schemeCurveIndexPullbackSquare_eq a.base
          (schemeEtaleZariskiRingedSquare a.base).choose)
      simpa only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app] using h.symm
    rw [hsq, hn]
  have hφ : L₂.map ((nativeZariskiModuleLift x'.base).map (R.phi a)) =
      L₂.map n.hom ≫ α.app A ≫ H.map (eP x).hom ≫
        (projectiveBundleEtaleBaseChange hX L0 a).inv ≫ (eP x').inv := by
    have hLHS : L₂.map ((nativeZariskiModuleLift x'.base).map (R.phi a)) =
        (normalChartEtaleModule x'.base).map (R.phi a) := rfl
    rw [hLHS, hphiP a, hcomp]
    simp only [H, Category.assoc]
  have hmain := lifted_eq_of_chart_eq (G := G) (H := H) (L₁ := L₁) (R₁ := R₁)
    (L₂ := L₂) (R₂ := R₂) adj₁ adj₂ α
    (A := A) (B := Px) (D0 := D0) (A' := Ax') (B' := Px')
    (j := representEtaP hX L0 M0 hM0 θ R x)
    (k := representEtaP hX L0 M0 hM0 θ R x')
    (n := n)
    (c := (projectiveBundleEtaleBaseChange hX L0 a).inv)
    (f := (nativeZariskiModuleLift x'.base).map (R.phi a))
    (e := eP x) (e' := eP x')
    (he := heP x) (he' := heP x')
    (hφ := hφ)
  have hβ : (CategoryTheory.mateEquiv adj₁ adj₂ α).app Px =
      (projectiveBundleZariskiBaseChange a.base
        (schemeEtaleZariskiRingedSquare a.base).choose).app Px := by
    rw [projectiveBundleZariskiBaseChange_eq_mate]
  calc
    (nativeZariskiModuleLift x'.base).map (R.phi a)
        = n.hom ≫ G.map (representEtaP hX L0 M0 hM0 θ R x).hom ≫
            (CategoryTheory.mateEquiv adj₁ adj₂ α).app Px ≫
            R₂.map (projectiveBundleEtaleBaseChange hX L0 a).inv ≫
            (representEtaP hX L0 M0 hM0 θ R x').inv := hmain
    _ = ((asIso (nativeZariskiLift_pullback a.base)).inv.app (R.F0 x)) ≫
          G.map (representEtaP hX L0 M0 hM0 θ R x).hom ≫
          (projectiveBundleZariskiBaseChange a.base
            (schemeEtaleZariskiRingedSquare a.base).choose).app Px ≫
          R₂.map (projectiveBundleEtaleBaseChange hX L0 a).inv ≫
          (representEtaP hX L0 M0 hM0 θ R x').inv := by
            rw [← hn, ← hβ]

end HodgeAtoms.Stack
