module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_zariski_model
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentSiteEquivalenceOfUniv
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_lift_slice_presheaf

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

/-- The native Zariski lift of a finite locally free scheme module is finite
locally free on the universe-lifted Zariski site (the argument of
`zariskiEtaleModule_isFiniteLocallyFree`, at the lift stage). -/
private theorem isFiniteLocallyFree_nativeZariskiModuleLift_obj (T : Scheme.{u})
    (P : T.Modules)
    (hP : SheafOfModules.isFiniteLocallyFree (ringCatSheaf T.sheaf) P) :
    SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
      ((nativeZariskiModuleLift T).obj P) := by
  classical
  obtain ⟨q, hqFree, hqFin⟩ :=
    (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType P).mp hP
  haveI := hqFree
  have hgen : ∀ i : q.I, ∃ σ : (((nativeZariskiModuleLift T).obj P).over
        (AsSmall.equiv.functor.obj (q.X i))).GeneratingSections,
      IsIso σ.π ∧ Finite σ.I := by
    intro i
    haveI : IsIso (q.generators i).π := hqFree.isIso i
    haveI : Finite (q.generators i).I := (hqFin.isFiniteType i).finite
    obtain ⟨ρ, ⟨eρ⟩⟩ := Finite.exists_equiv_fin (q.generators i).I
    obtain ⟨e⟩ := HodgeAtoms.Stack.nativeLiftSlicePresheaf_freeIso T (q.X i) ⟨P, hP⟩ ρ
      (q.generators i) ⟨eρ⟩
    haveI : Limits.HasFiniteCoproducts (SheafOfModules.{u + 1}
        ((ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).over
          (AsSmall.equiv.functor.obj (q.X i)))) :=
      Stacks.SheafOfModules.hasFiniteCoproducts _
    refine ⟨(SheafOfModules.free.generatingSections
      (R := (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).over
        (AsSmall.equiv.functor.obj (q.X i))) (ULift.{u + 1} (q.generators i).I)).equivOfIso e,
      ?_, ?_⟩
    · exact SheafOfModules.GeneratingSections.isIso_equivOfIso_π _ _
    · rw [SheafOfModules.GeneratingSections.equivOfIso_apply_I,
        SheafOfModules.free.generatingSections_I]
      exact Finite.of_equiv _ Equiv.ulift.symm
  choose σ hσπ hσfin using hgen
  have hcov1 : (AsSmall.equiv.inverse.inducedTopology
        (Opens.grothendieckTopology T)).CoversTop
      (fun i => AsSmall.equiv.functor.obj (q.X i)) :=
    Stacks.SheafOfModules.SiteTransport.coversTop_functor_obj _ q.coversTop
  have hcov : (AsSmall.equiv.inverse.inducedTopology
        (Opens.grothendieckTopology T)).CoversTop
      ((fun i => AsSmall.equiv.functor.obj (q.X i)) ∘ ULift.down) :=
    Stacks.coversTop_comp_of_surjective hcov1 (f := ULift.down) (fun a => ⟨ULift.up a, rfl⟩)
  exact (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
      ((nativeZariskiModuleLift T).obj P)).mpr
      ⟨SheafOfModules.LocalGeneratorsData.mk
        (I := ULift.{u + 1} q.I)
        (X := (fun i => AsSmall.equiv.functor.obj (q.X i)) ∘ ULift.down)
        (coversTop := hcov)
        (generators := fun j => σ j.down),
       ⟨fun j => hσπ j.down⟩, ⟨fun j => ⟨hσfin j.down⟩⟩⟩

/-- The etale realization of a scheme module is full and faithful between finite
locally free modules: a morphism between finite locally free modules is determined
by, and determines, the induced morphism between their etale realizations. -/
@[blueprint "refined_gysin_etale_module_fully_faithful"]
theorem normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree (T : Scheme.{u})
    {M N : T.Modules}
    (hM : SheafOfModules.isFiniteLocallyFree T.ringCatSheaf M)
    (hN : SheafOfModules.isFiniteLocallyFree T.ringCatSheaf N) :
    Function.Bijective
      ((normalChartEtaleModule T).map : (M ⟶ N) → ((normalChartEtaleModule T).obj M ⟶
        (normalChartEtaleModule T).obj N)) := by
  classical
  have hM' : SheafOfModules.isFiniteLocallyFree (ringCatSheaf T.sheaf) M := hM
  have hN' : SheafOfModules.isFiniteLocallyFree (ringCatSheaf T.sheaf) N := hN
  have hliftM := isFiniteLocallyFree_nativeZariskiModuleLift_obj T M hM'
  have hliftN := isFiniteLocallyFree_nativeZariskiModuleLift_obj T N hN'
  haveI : ((nativeZariskiModuleLift T).obj M).IsLocallyFree := hliftM.1
  haveI : ((nativeZariskiModuleLift T).obj M).IsFinitePresentation := hliftM.2
  have hqcM : SheafOfModules.isQuasicoherent
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
      ((nativeZariskiModuleLift T).obj M) :=
    inferInstanceAs (((nativeZariskiModuleLift T).obj M).IsQuasicoherent)
  haveI : ((nativeZariskiModuleLift T).obj N).IsLocallyFree := hliftN.1
  haveI : ((nativeZariskiModuleLift T).obj N).IsFinitePresentation := hliftN.2
  have hqcN : SheafOfModules.isQuasicoherent
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
      ((nativeZariskiModuleLift T).obj N) :=
    inferInstanceAs (((nativeZariskiModuleLift T).obj N).IsQuasicoherent)
  let adj := Sheaf.modulePullbackDirectImageAdjunction _ _
    (etaleZariskiRingedToposMorphism T)
  haveI : IsIso (adj.unit.app ((nativeZariskiModuleLift T).obj M)) :=
    etaleZariskiQcUnitIsIso T _ hqcM
  haveI : IsIso (adj.unit.app ((nativeZariskiModuleLift T).obj N)) :=
    etaleZariskiQcUnitIsIso T _ hqcN
  have hhomEquiv : ∀ φ : (nativeZariskiModuleLift T).obj M ⟶
        (nativeZariskiModuleLift T).obj N,
      adj.homEquiv _ _ ((Sheaf.modulePullback _ _
        (etaleZariskiRingedToposMorphism T)).map φ) =
        φ ≫ adj.unit.app ((nativeZariskiModuleLift T).obj N) := by
    intro φ
    rw [Adjunction.homEquiv_apply]
    exact (adj.unit.naturality φ).symm
  have hPB : Function.Bijective
      ((Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T)).map :
        ((nativeZariskiModuleLift T).obj M ⟶ (nativeZariskiModuleLift T).obj N) →
          ((Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T)).obj
            ((nativeZariskiModuleLift T).obj M) ⟶
            (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T)).obj
              ((nativeZariskiModuleLift T).obj N))) := by
    constructor
    · intro a b hab
      have h := congrArg (adj.homEquiv _ _) hab
      rw [hhomEquiv a, hhomEquiv b] at h
      have h2 := congrArg (· ≫ inv (adj.unit.app ((nativeZariskiModuleLift T).obj N))) h
      simpa [Category.assoc] using h2
    · intro g
      refine ⟨(adj.homEquiv _ _ g) ≫ inv (adj.unit.app ((nativeZariskiModuleLift T).obj N)), ?_⟩
      apply (adj.homEquiv _ _).injective
      rw [hhomEquiv, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨hfull, hfaith⟩ := nativeZariskiModuleLift_full_and_faithful T
  haveI := hfull
  haveI := hfaith
  have hliftbij : Function.Bijective ((nativeZariskiModuleLift T).map :
      (M ⟶ N) → ((nativeZariskiModuleLift T).obj M ⟶ (nativeZariskiModuleLift T).obj N)) :=
    ⟨fun {a b} (h : (nativeZariskiModuleLift T).map a = (nativeZariskiModuleLift T).map b) =>
      Functor.Faithful.map_injective h, fun g => Functor.Full.map_surjective g⟩
  exact hPB.comp hliftbij

end HodgeAtoms.Stack
