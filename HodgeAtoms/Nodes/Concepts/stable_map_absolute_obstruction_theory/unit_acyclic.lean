module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.fibre
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.QuasiProjectiveRegularSurface
import StacksFrontier.Topology.Sheaves.Cohomology.Vanishing.SpectralSpaces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiPresheafLiftTensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack
open MonoidalCategory

local notation "Oet[" X "]" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)

/-- For a proper fibre of dimension at most one with vanishing first
structure-sheaf cohomology, the structure module is acyclic in positive degrees. -/
theorem stackFibreAcyclic_unit {C M : StackOver ℂₛ} (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X) :
    StackFibreAcyclic π hC hM (SheafOfModules.unit (Oet[C.X])) := by
  rw [stackFibreAcyclic_iff]
  intro k _ _ s R D d e he hd hdim h1 ι
  let N := SheafOfModules.unit D.ringCatSheaf
  have hN : Scheme.Modules.isFiniteLocallyFree D N :=
    (𝟙_ (FiniteLocallyFreeSheaf D)).property
  refine ⟨N, hN, ?_, ?_⟩
  · let L := nativeZariskiModuleLift D
    let E := Sheaf.modulePullback.{1} _ _ (etaleZariskiRingedToposMorphism D)
    let P := Sheaf.modulePullback.{1} _ _
      (inducedEtaleRingedToposMorphism ι hC (schemeStack_isDeligneMumford D))
    have : L.Monoidal := (nativeZariskiModuleLift_monoidal_exists D).choose
    have : E.Monoidal := Sheaf.modulePullbackMonoidal.{1} _ _ _
    have : P.Monoidal := Sheaf.modulePullbackMonoidal.{1} _ _ _
    exact ⟨(Functor.Monoidal.εIso (L ⋙ E)).symm ≪≫ Functor.Monoidal.εIso P⟩
  · intro i hi
    rcases hi.eq_or_lt with rfl | hlt
    · exact AddCommGrpCat.isZero_iff_subsingleton.mp h1
    have : IsNoetherian D := Stacks.AlgebraicGeometry.isNoetherian_of_finiteType d
    exact Stacks.CohomologyVanishing.subsingleton_sheafCohomology_of_noetherianSpace_of_dim_le
      (X := D) (d := 1) (by simpa using hdim) hlt ((SheafOfModules.toSheaf D.ringCatSheaf).obj N)

end HodgeAtoms.Stack
