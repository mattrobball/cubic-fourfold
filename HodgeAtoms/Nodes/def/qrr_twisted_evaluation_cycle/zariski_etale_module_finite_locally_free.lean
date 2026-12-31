module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentSiteEquivalenceOfUniv
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentFinitePresentation
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_lift_slice_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

open HodgeAtoms.Stack

universe u

/-- The étale module of a finite locally free sheaf on a scheme is finite locally free. -/
@[blueprint "zariski_etale_module_finite_locally_free"]
theorem zariskiEtaleModule_isFiniteLocallyFree (X : Scheme.{u}) (V : FiniteLocallyFreeSheaf X) :
    SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))
      ((normalChartEtaleModule X).obj V.obj) := by
  classical
  have hV : SheafOfModules.isFiniteLocallyFree (ringCatSheaf X.sheaf) V.obj := V.property
  obtain ⟨q, hqFree, hqFin⟩ :=
    (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType V.obj).mp hV
  haveI := hqFree
  have hgen : ∀ i : q.I, ∃ σ : (((nativeZariskiModuleLift X).obj V.obj).over
        (AsSmall.equiv.functor.obj (q.X i))).GeneratingSections,
      IsIso σ.π ∧ Finite σ.I := by
    intro i
    haveI : IsIso (q.generators i).π := hqFree.isIso i
    haveI : Finite (q.generators i).I := (hqFin.isFiniteType i).finite
    obtain ⟨ρ, ⟨eρ⟩⟩ := Finite.exists_equiv_fin (q.generators i).I
    obtain ⟨e⟩ := HodgeAtoms.Stack.nativeLiftSlicePresheaf_freeIso X (q.X i) V ρ
      (q.generators i) ⟨eρ⟩
    haveI : Limits.HasFiniteCoproducts (SheafOfModules.{u + 1}
        ((ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).over
          (AsSmall.equiv.functor.obj (q.X i)))) :=
      Stacks.SheafOfModules.hasFiniteCoproducts _
    refine ⟨(SheafOfModules.free.generatingSections
      (R := (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).over
        (AsSmall.equiv.functor.obj (q.X i))) (ULift.{u + 1} (q.generators i).I)).equivOfIso e,
      ?_, ?_⟩
    · exact SheafOfModules.GeneratingSections.isIso_equivOfIso_π _ _
    · rw [SheafOfModules.GeneratingSections.equivOfIso_apply_I,
        SheafOfModules.free.generatingSections_I]
      exact Finite.of_equiv _ Equiv.ulift.symm
  choose σ hσπ hσfin using hgen
  have hcov1 : (AsSmall.equiv.inverse.inducedTopology
        (Opens.grothendieckTopology X)).CoversTop
      (fun i => AsSmall.equiv.functor.obj (q.X i)) :=
    Stacks.SheafOfModules.SiteTransport.coversTop_functor_obj _ q.coversTop
  have hcov : (AsSmall.equiv.inverse.inducedTopology
        (Opens.grothendieckTopology X)).CoversTop
      ((fun i => AsSmall.equiv.functor.obj (q.X i)) ∘ ULift.down) :=
    Stacks.coversTop_comp_of_surjective hcov1 (f := ULift.down) (fun a => ⟨ULift.up a, rfl⟩)
  have hlift : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
      ((nativeZariskiModuleLift X).obj V.obj) :=
    (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
      ((nativeZariskiModuleLift X).obj V.obj)).mpr
      ⟨SheafOfModules.LocalGeneratorsData.mk
        (I := ULift.{u + 1} q.I)
        (X := (fun i => AsSmall.equiv.functor.obj (q.X i)) ∘ ULift.down)
        (coversTop := hcov)
        (generators := fun j => σ j.down),
       ⟨fun j => hσπ j.down⟩, ⟨fun j => ⟨hσfin j.down⟩⟩⟩
  letI := CategoryTheory.instHasSheafifyType (AsSmall.equiv.inverse.inducedTopology
    (Opens.grothendieckTopology X))
  letI := CategoryTheory.instHasSheafifyType
    (etaleTopology (schemeStack X).toSchPseudofunctor)
  exact HodgeAtoms.Stack.modulePullback_preserves_isFiniteLocallyFree
    (etaleZariskiRingedToposMorphism X) hlift

end HodgeAtoms.SchemeEtaleZariski
