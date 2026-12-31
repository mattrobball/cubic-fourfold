module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_etale_global_sections.implementation
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.pullback_trans
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.pullback_glob_natural
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.free_generator_transport
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.pullback_glob_pasting_core
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart.api
import TauCeti.AlgebraicGeometry.VectorBundle.Free.OpenSections
import TauCeti.CategoryTheory.ConcreteCategory.Basic
import StacksFrontier.AlgebraicGeometry.DeRham.SmoothPulledBackFormsToTarget
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.Basic
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeBaseChange.PullbackSections
import StacksFrontier.AlgebraicGeometry.Topologies.FpqcOverSiteDichotomy

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Step of `sections_from_frame`: the frame gives `ρ` compatible global sections over the chart
whose values at each scheme point of the chart form a basis of the module there, and the pullback
of `F` at each such point is trivialized of rank `ρ`. -/
@[blueprint "sections_from_frame_at_point"]
theorem sections_from_frame_at_point {Y : StackInGroupoids.{u}} (F : StackFiniteLocallyFreeModule Y)
    (ρ : ℕ)
    (U₀ : Scheme.{u}) (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    (D : Scheme.{u}) (ι : D ⟶ U₀) (hι : IsOpenImmersion ι)
    (I : Type u) (hFI : Finite I) (eEquiv : I ≃ Fin ρ)
    (e : Nonempty ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback ι).obj
      (F.pullback (schemePointObject p₀)) ≅
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free D I)) :
    ∃ s : Fin ρ → ModuleCat.sectionsSubmodule
        (etaleSectionsFunctor F.carrier (atlasOpenChart U₀ p₀ hEt₀ D ι hι)),
      ∀ (j : (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj.Elements),
        ∃ b : Module.Basis (Fin ρ)
            ((TauCeti.SheafOfModules.ringCatSheaf
              (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.obj
              (op (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j)))
            (F.carrier.val.obj
              (op (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j))),
          (∀ k, b k = (s k).1 j) ∧
            Nonempty (F.pullback (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j) ≅
              TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free
                (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j).base (ULift (Fin ρ))) := by
  classical
  haveI : Fintype I := Fintype.ofFinite I
  obtain ⟨e0⟩ := e
  obtain ⟨trans, eΓ, htrans_id, htrans_comp, heΓ⟩ :=
    stackFiniteLocallyFree_pullback_trans F
  -- The reindexing isomorphism of free sheaves along `I ≃ Fin ρ ≃ ULift (Fin ρ)`.
  let freeCongrIso : ∀ T : Scheme.{u},
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free T I ≅
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free T (ULift (Fin ρ)) :=
    fun T => ObjectProperty.isoMk _
      ((CategoryTheory.eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free_obj T I)) ≪≫
        SheafOfModules.freeCongr (eEquiv.trans Equiv.ulift.symm) ≪≫
        (CategoryTheory.eqToIso
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free_obj T
            (ULift (Fin ρ)))).symm)
  have hfreeCongrIso : ∀ T : Scheme.{u}, freeCongrIso T =
      ObjectProperty.isoMk _
        ((CategoryTheory.eqToIso
            (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free_obj T I)) ≪≫
          SheafOfModules.freeCongr (eEquiv.trans Equiv.ulift.symm) ≪≫
          (CategoryTheory.eqToIso
            (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free_obj T
              (ULift (Fin ρ)))).symm) :=
    fun T => rfl
  -- The trivialization of `F.pullback` at each chart point, from `e0` by transport.
  let triv : ∀ j : (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj.Elements,
      F.pullback (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j) ≅
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free
          (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j).base (ULift (Fin ρ)) :=
    fun j =>
      (trans (atlasOpenChartPointHom U₀ p₀ hEt₀ D ι hι j)).symm ≪≫
      (CategoryTheory.eqToIso
        (congrArg TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback
          (atlasOpenChartPointHom_base U₀ p₀ hEt₀ D ι hι j))).app _ ≪≫
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackComp
        (atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j) ι).symm.app _ ≪≫
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback
        (atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j)).mapIso e0 ≪≫
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackFreeIso _ I ≪≫
      freeCongrIso _
  have htriv : ∀ j : (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj.Elements, triv j =
      (trans (atlasOpenChartPointHom U₀ p₀ hEt₀ D ι hι j)).symm ≪≫
      (CategoryTheory.eqToIso
        (congrArg TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback
          (atlasOpenChartPointHom_base U₀ p₀ hEt₀ D ι hι j))).app _ ≪≫
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackComp
        (atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j) ι).symm.app _ ≪≫
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback
        (atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j)).mapIso e0 ≪≫
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackFreeIso _ I ≪≫
      freeCongrIso _ :=
    fun j => rfl
  -- The standard generator sections of the free sheaf of rank `ρ`.
  let gen : ∀ (T : Scheme.{u}) (i : ULift (Fin ρ)),
      ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free T
        (ULift (Fin ρ))).obj.presheaf.obj (op ⊤)) :=
    fun T i => TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeSectionsι
      (ULift (Fin ρ)) ⊤ i 1
  have hgen : ∀ (T : Scheme.{u}) (i : ULift (Fin ρ)), gen T i =
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeSectionsι
        (ULift (Fin ρ)) ⊤ i 1 :=
    fun T i => rfl
  -- The values of the `ρ` sections at a chart point: transport the generator along `triv`
  -- and identify global sections with carrier values along `eΓ`.
  let sval : Fin ρ → ∀ j : (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj.Elements,
      F.carrier.val.obj (op (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j)) :=
    fun k j => (eΓ (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j)).inv.hom
      (((triv j).inv.hom.app ⊤).hom (gen _ (ULift.up k)))
  have hsval : ∀ (k : Fin ρ) (j : (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj.Elements),
      sval k j = (eΓ (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j)).inv.hom
        (((triv j).inv.hom.app ⊤).hom (gen _ (ULift.up k))) :=
    fun k j => rfl
  -- Compatibility of the values along morphisms of chart points.
  have hcompat : ∀ {j j' : (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj.Elements}
      (g : j ⟶ j') (k : Fin ρ),
      (F.carrier.val.map (etaleElemHomToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) g).op).hom
          (sval k j) =
        sval k j' := by
    intro j j' g k
    apply (eΓ (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j')).toLinearEquiv.injective
    show (eΓ (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j')).hom.hom
        ((F.carrier.val.map (etaleElemHomToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) g).op).hom
          (sval k j)) =
      (eΓ (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j')).hom.hom (sval k j')
    rw [heΓ]
    have h1 : ∀ j : (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj.Elements,
        (eΓ (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j)).hom.hom (sval k j) =
          (((triv j).inv.hom.app ⊤).hom (gen _ (ULift.up k))) := by
      intro j
      rw [hsval]
      exact CategoryTheory.Iso.inv_hom_id_apply
        (eΓ (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j))
        (((triv j).inv.hom.app ⊤).hom (gen _ (ULift.up k)))
    rw [h1 j, h1 j']
    set τ0 : (((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback ι).obj
        (F.pullback (schemePointObject p₀))).obj.presheaf.obj (op ⊤)) :=
      (((e0.inv.hom).app ⊤).hom
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeSectionsι
          I ⊤ (eEquiv.symm k) 1)) with hτ0def
    show (((trans (etaleElemHomToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) g)).hom.hom.app ⊤).hom (((CategoryTheory.eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj (etaleElemHomToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) g).base (F.pullback (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j)))).inv.app ⊤).hom ((Stacks.AlgebraicGeometry.pullbackGlobalSections (etaleElemHomToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) g).base (F.pullback (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j)).obj).hom (((trans (atlasOpenChartPointHom U₀ p₀ hEt₀ D ι hι j)).hom.hom.app ⊤).hom ((((CategoryTheory.eqToIso (congrArg TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback (atlasOpenChartPointHom_base U₀ p₀ hEt₀ D ι hι j))).inv.app (F.pullback (schemePointObject p₀))).hom.app ⊤).hom ((((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackComp (atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j) ι).hom.app (F.pullback (schemePointObject p₀))).hom.app ⊤).hom ((((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback (atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j)).mapIso e0).inv.hom.app ⊤).hom (((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackFreeIso (atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j) I).inv.hom.app ⊤).hom (((freeCongrIso _).inv.hom.app ⊤).hom (gen _ (ULift.up k))))))))))) =
      (((trans (atlasOpenChartPointHom U₀ p₀ hEt₀ D ι hι j')).hom.hom.app ⊤).hom ((((CategoryTheory.eqToIso (congrArg TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback (atlasOpenChartPointHom_base U₀ p₀ hEt₀ D ι hι j'))).inv.app (F.pullback (schemePointObject p₀))).hom.app ⊤).hom ((((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackComp (atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j') ι).hom.app (F.pullback (schemePointObject p₀))).hom.app ⊤).hom ((((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback (atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j')).mapIso e0).inv.hom.app ⊤).hom (((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackFreeIso (atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j') I).inv.hom.app ⊤).hom (((freeCongrIso _).inv.hom.app ⊤).hom (gen _ (ULift.up k))))))))
    simp only [hgen, hfreeCongrIso, Functor.mapIso_inv]
    rw [finiteLocallyFree_free_generator_transport, finiteLocallyFree_free_generator_transport,
      show e0.inv = (e0.symm).hom from rfl,
      ← finiteLocallyFree_pullbackGlob_natural, ← finiteLocallyFree_pullbackGlob_natural]
    rw [finiteLocallyFree_pullbackGlob_natural]
    have hinsert : ∀ y : (((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback
          (etaleElemHomToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) g).base).obj
          ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback
            (atlasOpenChartPointHom U₀ p₀ hEt₀ D ι hι j).base).obj
            (F.pullback (schemePointObject p₀)))).obj.presheaf.obj (op ⊤)),
        y = ((((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackComp
              (etaleElemHomToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) g).base
              (atlasOpenChartPointHom U₀ p₀ hEt₀ D ι hι j).base).symm.app
            (F.pullback (schemePointObject p₀))).hom.hom.app ⊤).hom
          ((((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackComp
              (etaleElemHomToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) g).base
              (atlasOpenChartPointHom U₀ p₀ hEt₀ D ι hι j).base).hom.app
            (F.pullback (schemePointObject p₀))).hom.app ⊤).hom y)) := by
      intro y
      refine Eq.trans (congrArg (fun φ => ((φ.hom).app ⊤ |>.hom y))
        (Iso.inv_hom_id_app (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackComp (etaleElemHomToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) g).base (atlasOpenChartPointHom U₀ p₀ hEt₀ D ι hι j).base).symm (F.pullback (schemePointObject p₀))).symm) ?_
      rfl
    simp [
      Stacks.AlgebraicGeometry.pullbackGlobalSections_natural,
      ← Stacks.AlgebraicGeometry.pullbackGlobalSections_natural,
      Stacks.AlgebraicGeometry.pullbackGlobalSections_comp_hom,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_map_hom,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
      eqToHom_trans, atlasOpenChartPointHom_comp U₀ p₀ hEt₀ D ι hι g, atlasOpenChartPointSchemeMap_comp U₀ p₀ hEt₀ D ι hι g]
    have hRHS : (((trans (atlasOpenChartPointHom U₀ p₀ hEt₀ D ι hι j')).hom.hom.app ⊤).hom (((CategoryTheory.eqToHom (congrArg (fun f => ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback f).obj (F.pullback (schemePointObject p₀))).obj) (atlasOpenChartPointHom_base U₀ p₀ hEt₀ D ι hι j').symm)).app ⊤).hom ((((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackComp (atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j') ι).hom.app (F.pullback (schemePointObject p₀))).hom.app ⊤).hom (((CategoryTheory.eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj (atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j') ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback ι).obj (F.pullback (schemePointObject p₀)))).symm).app ⊤).hom ((Stacks.AlgebraicGeometry.pullbackGlobalSections (atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j') ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback ι).obj (F.pullback (schemePointObject p₀))).obj).hom (((e0.inv.hom).app ⊤).hom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeSectionsι I ⊤ (eEquiv.symm k) 1))))))) =
        (((trans ((etaleElemHomToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) g) ≫ (atlasOpenChartPointHom U₀ p₀ hEt₀ D ι hι j))).hom.hom.app ⊤).hom (((CategoryTheory.eqToHom (congrArg (fun f => ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback f).obj (F.pullback (schemePointObject p₀))).obj) ((atlasOpenChartPointHom_base U₀ p₀ hEt₀ D ι hι j').symm.trans (congrArg (fun a => a.base) (atlasOpenChartPointHom_comp U₀ p₀ hEt₀ D ι hι g))))).app ⊤).hom ((((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackComp (atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j') ι).hom.app (F.pullback (schemePointObject p₀))).hom.app ⊤).hom (((CategoryTheory.eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj (atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j') ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback ι).obj (F.pullback (schemePointObject p₀)))).symm).app ⊤).hom ((Stacks.AlgebraicGeometry.pullbackGlobalSections (atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j') ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback ι).obj (F.pullback (schemePointObject p₀))).obj).hom (((e0.inv.hom).app ⊤).hom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeSectionsι I ⊤ (eEquiv.symm k) 1))))))) := by
      have hcomp := atlasOpenChartPointHom_comp U₀ p₀ hEt₀ D ι hι g
      have key : ∀ (a : etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j' ⟶
            schemePointObject p₀)
          (ha : a.base = atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j' ≫ ι)
          (τ : (((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback
              (atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j' ≫ ι)).obj
              (F.pullback (schemePointObject p₀))).obj.presheaf.obj (op ⊤)))
          (_ : a = etaleElemHomToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) g ≫
              atlasOpenChartPointHom U₀ p₀ hEt₀ D ι hι j),
          ((trans a).hom.hom.app ⊤).hom
              (((CategoryTheory.eqToHom
                  (congrArg (fun f => ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback
                      f).obj (F.pullback (schemePointObject p₀))).obj) ha.symm)).app ⊤).hom τ) =
            ((trans (etaleElemHomToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) g ≫
                atlasOpenChartPointHom U₀ p₀ hEt₀ D ι hι j)).hom.hom.app ⊤).hom
              (((CategoryTheory.eqToHom
                  (congrArg (fun f => ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback
                      f).obj (F.pullback (schemePointObject p₀))).obj)
                    ((atlasOpenChartPointHom_base U₀ p₀ hEt₀ D ι hι j').symm.trans
                      (congrArg (fun a => a.base) hcomp)))).app ⊤).hom τ) := by
        intro a ha τ h2
        subst h2
        rfl
      exact key _ (atlasOpenChartPointHom_base U₀ p₀ hEt₀ D ι hι j') _ hcomp
    refine Eq.trans ?_ hRHS.symm
    rw [htrans_comp]
    have hbg : (etaleElemHomToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) g).base =
        g.1.unop := rfl
    simp [Stacks.AlgebraicGeometry.pullbackGlobalSections_comp_hom,
      Stacks.AlgebraicGeometry.pullbackGlobalSections_natural,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_map_hom,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom,
      Function.comp_apply, hbg, atlasOpenChartPointSchemeMap_comp U₀ p₀ hEt₀ D ι hι g,
      eqToHom_trans, Stacks.Sites.pullbackComp_assoc_app]
    unfold Function.comp
    simp only [Stacks.AlgebraicGeometry.pullbackGlobalSections_natural,
      ← Stacks.AlgebraicGeometry.pullbackGlobalSections_natural, eqToHom_trans, hbg,
      atlasOpenChartPointSchemeMap_comp U₀ p₀ hEt₀ D ι hι g]
    congr 1
    rw [Stacks.AlgebraicGeometry.pullbackGlobalSections_natural]
    congr 1
    congr 1
    have hψ : (etaleElemHomToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) g).base ≫
        (atlasOpenChartPointHom U₀ p₀ hEt₀ D ι hι j).base =
        atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j' ≫ ι := by
      rw [hbg, atlasOpenChartPointHom_base,
        atlasOpenChartPointSchemeMap_comp U₀ p₀ hEt₀ D ι hι g]
      exact (Category.assoc _ _ _).symm
    convert finiteLocallyFree_pullbackGlob_pasting_core
      (etaleElemHomToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) g).base
      (atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j)
      (atlasOpenChartPointSchemeMap U₀ p₀ hEt₀ D ι hι j') ι
      (atlasOpenChartPointHom U₀ p₀ hEt₀ D ι hι j).base
      (atlasOpenChartPointSchemeMap_comp U₀ p₀ hEt₀ D ι hι g)
      (atlasOpenChartPointHom_base U₀ p₀ hEt₀ D ι hι j) hψ
      (F.pullback (schemePointObject p₀))
      (CategoryTheory.ConcreteCategory.hom ((e0.inv.hom).app ⊤)
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeSectionsι
          I ⊤ (eEquiv.symm k) 1)) using 2
    all_goals (try rfl)
    rename_i e1 e2
    cases e1
    cases e2
    apply heq_of_eq
    congr 1
    have h2eq : ∀ {X : Scheme.{u}} {A B₁ B₂ C : X.Modules}
        (h1 : A = B₁) (h2 : B₁ = C) (h1' : A = B₂) (h2' : B₂ = C) (x : Γ(A, ⊤)),
        ((eqToHom h2).app ⊤).hom (((eqToHom h1).app ⊤).hom x) =
          ((eqToHom h2').app ⊤).hom (((eqToHom h1').app ⊤).hom x) := by
      rintro X A _ _ _ rfl rfl rfl _ x
      rfl
    exact h2eq _ _ _ _ _
  refine ⟨fun k => ⟨sval k, fun g => hcompat g k⟩, fun j => ?_⟩
  -- The basis at a chart point: transport the standard basis of the free sheaf.
  let modulesIso : ∀ j : (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj.Elements,
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free
          (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j).base
          (ULift (Fin ρ))).obj ≅
        (F.pullback (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j)).obj :=
    fun j => (ObjectProperty.ι _).mapIso (triv j).symm
  let linEquiv := fun j : (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj.Elements =>
    (((SheafOfModules.evaluation
        (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j).base.ringCatSheaf
        (op ⊤)).mapIso (modulesIso j)) ≪≫
      (eΓ (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j)).symm).toLinearEquiv
  letI : Module
      (↑((etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j).base.ringCatSheaf.obj.obj
        (op ⊤)))
      (F.carrier.val.obj
        (op (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j))) :=
    inferInstanceAs
      (Module
        (↑((TauCeti.SheafOfModules.ringCatSheaf
          (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.obj
          (op (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j))))
        (F.carrier.val.obj
          (op (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j))))
  letI : RingHomInvPair
      (RingHom.id
        (↑((etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j).base.ringCatSheaf.obj.obj
          (op ⊤))))
      (RingHom.id
        (↑Γ((etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j).base, ⊤))) :=
    ⟨RingHom.ext fun x => rfl, RingHom.ext fun x => rfl⟩
  letI : Module
      (↑((etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j).base.ringCatSheaf.obj.obj
        (op ⊤)))
      (↑Γ((etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j).base, ⊤)) :=
    inferInstanceAs
      (Module
        (↑Γ((etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j).base, ⊤))
        (↑Γ((etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j).base, ⊤)))
  letI : RingHomInvPair
      (RingHom.id
        (↑Γ((etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j).base, ⊤)))
      (RingHom.id
        (↑((etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j).base.ringCatSheaf.obj.obj
          (op ⊤)))) :=
    ⟨RingHom.ext fun x => rfl, RingHom.ext fun x => rfl⟩
  letI : Module
      (↑((etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j).base.ringCatSheaf.obj.obj
        (op ⊤)))
      (↑Γ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free
          (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j).base
          (ULift (Fin ρ))).obj, ⊤)) :=
    inferInstanceAs
      (Module
        (↑Γ((etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j).base, ⊤))
        (↑Γ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free
            (etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j).base
            (ULift (Fin ρ))).obj, ⊤)))
  refine ⟨(Module.Basis.ofRepr
      ((linEquiv j).symm.trans
        ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeSectionsLinearEquiv
            (ULift (Fin ρ)) ⊤).trans
          (Finsupp.linearEquivFunOnFinite _ _ (ULift (Fin ρ))).symm))).reindex
        Equiv.ulift, ?_, ⟨triv j⟩⟩
  intro k
  refine Eq.trans (Module.Basis.reindex_apply _ _ _) ?_
  refine Eq.trans (congrFun (Module.Basis.coe_ofRepr _) _) ?_
  simp only [Equiv.ulift_symm_apply]
  refine Eq.trans (DFunLike.congr_fun LinearEquiv.trans_symm _) ?_
  simp only [LinearEquiv.symm_symm, LinearEquiv.trans_apply]
  refine Eq.trans (congrArg (linEquiv j)
    (a₂ := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeSectionsι
      (ULift (Fin ρ)) ⊤ (ULift.up k) 1) ?_) ?_
  · refine Eq.trans (DFunLike.congr_fun LinearEquiv.trans_symm _) ?_
    simp only [LinearEquiv.symm_symm, LinearEquiv.trans_apply,
      Finsupp.linearEquivFunOnFinite_apply]
    have hsingle : ⇑(Finsupp.single (ULift.up k)
        (1 : ↑Γ((etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j).base, ⊤))) =
        Pi.single (ULift.up k) 1 := by
      funext i
      by_cases h : i = ULift.up k <;> simp [h, Pi.single_apply]
    refine Eq.trans (LinearEquiv.trans_apply _) ?_
    refine Eq.trans (congrArg
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeSectionsLinearEquiv
        (ULift (Fin ρ)) ⊤).symm (a₂ := Pi.single (ULift.up k) 1) ?_) ?_
    · funext i
      exact Eq.trans (Finsupp.linearEquivFunOnFinite_apply ..) (congrFun hsingle i)
    · exact TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeSectionsLinearEquiv_symm_single
        (ULift (Fin ρ)) ⊤ (ULift.up k) 1
  · rw [hsval, hgen]
    refine Eq.trans (Iso.toLinearEquiv_apply _ _) ?_
    rfl

end HodgeAtoms.Stack
