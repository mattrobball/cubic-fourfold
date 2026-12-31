module
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_slice_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etaleSchemeChartPullbackSliceIsoGeneral
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.FinitePresentationDescent

public section
namespace HodgeAtoms
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
local notation "R[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- Finite local freeness descends from a jointly surjective family of étale scheme charts. -/
theorem bigJFixed_local_bundle {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (K : DifferentialStackModules X) (ι : Type) (V : ι → Scheme.{0})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) X)
    (hv : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (hjoint : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ (i : ι) (R : SpaceRep (v i) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (hK : ∀ i, SheafOfModules.isFiniteLocallyFree (ringCatSheaf R[schemeStack (V i)])
      ((Sheaf.modulePullback R[X] R[schemeStack (V i)]
        (inducedEtaleRingedToposMorphism (v i) hX (schemeStack_isDeligneMumford (V i)))).obj K)) :
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf R[X]) K := by
  let U : ι → AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    fun i => ⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (V i), v i, hv i⟩
  have hover (i : ι) : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (R[X].over (U i)))
      (K.over (U i)) := by
    obtain ⟨e⟩ := etaleSchemeChartPullbackSliceIsoGeneral hX (v i) (hv i)
    have := normalChartSliceModules_isEquivalence_general hX (U i)
    let E := (normalChartSliceModules hX (U i)).asEquivalence
    exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (R[X].over (U i)))).prop_of_iso
      (E.inverse.mapIso (e.app K) ≪≫ (E.unitIso.app (K.over (U i))).symm)
      (normalChartSliceModules_inverse_isFiniteLocallyFree hX (U i) _ (hK i))
  let W : ULift.{1} ι → AlgebraicSpaceEtaleObject X.toSchPseudofunctor := fun i => U i.down
  have hc : (etaleTopology X.toSchPseudofunctor).CoversTop W := by
    intro Z
    refine (etaleTopology X.toSchPseudofunctor).superset_covering ?_
      (jointEtaleCharts_coversTop hX V v hv hjoint Z)
    rintro T a ⟨i, ⟨b⟩⟩
    exact ⟨ULift.up i, ⟨b⟩⟩
  have : ∀ i, (K.over (W i)).IsLocallyFree := fun i => (hover i.down).1
  have : ∀ i, (K.over (W i)).IsFinitePresentation := fun i => (hover i.down).2
  exact ⟨SheafOfModules.IsLocallyFree.of_coversTop (M := K) W hc,
    SheafOfModules.IsFinitePresentation.of_coversTop K W hc⟩

end HodgeAtoms
