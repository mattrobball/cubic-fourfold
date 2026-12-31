module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank.sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank.native_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank.test_model

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

/-- Read the dimension of sections on the fibre from any given field model,
without assuming the existence of a Cartesian representative on the stack. -/
theorem rank_of_etale_fibre_model
    {Z : StackInGroupoids.{0}} (hZ : IsDeligneMumford Z)
    {M : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor))}
    {K : Type} [Field K] (x : StackInGroupoids.Hom (schemeStack (Spec (.of K))) Z)
    (N : FiniteLocallyFreeSheaf (Spec (.of K)))
    (iN : (normalChartEtaleModule (Spec (.of K))).obj N.obj ≅
      (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism x hZ
        (schemeStack_isDeligneMumford (Spec (.of K))))).obj M)
    {C Y : Scheme.{0}} (π : C ⟶ Spec (.of K)) (f : C ⟶ Y)
    (A : FiniteLocallyFreeSheaf Y)
    {F : SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))}
    (e : (normalChartEtaleModule Y).obj A.obj ≅ F)
    (h : Nonempty ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism x hZ
        (schemeStack_isDeligneMumford (Spec (.of K))))).obj M ≅
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap π)
        (schemeStack_isDeligneMumford (Spec (.of K))) (schemeStack_isDeligneMumford C))).obj
        ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism (schemeStackMap f)
          (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford C))).obj F))) :
    letI : C.Over (Spec (.of K)) := ⟨π⟩
    ∀ t, N.rank t = Module.finrank K (Scheme.Modules.Cohomology ((Scheme.Modules.pullback f).obj A.obj) 0) := by
  let : C.Over (Spec (.of K)) := ⟨π⟩
  intro t
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  let N' : FiniteLocallyFreeSheaf.FixedRank (Spec (.of K)) (N.rank t) :=
    ⟨N, (FiniteLocallyFreeSheaf.isConstantRank_iff N (N.rank t)).mpr
      (fun y => congrArg (fun z => N.rank z) (Subsingleton.elim y t))⟩
  obtain ⟨bc⟩ := h
  let L : FiniteLocallyFreeSheaf C :=
    ⟨(Scheme.Modules.pullback f).obj A.obj, isFiniteLocallyFree_schemePullback f A.property⟩
  let pull := Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism (schemeStackMap f)
    (schemeStack_isDeligneMumford Y) (schemeStack_isDeligneMumford C))
  let push := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap π)
    (schemeStack_isDeligneMumford (Spec (.of K))) (schemeStack_isDeligneMumford C))
  let iL : (normalChartEtaleModule C).obj L.obj ≅ pull.obj F :=
    (normalChartEtaleModulePullbackComparison f).app A.obj ≪≫ pull.mapIso e
  obtain ⟨d⟩ := nativePushforwardIso_of_etaleDirectImageIso π L N
    (iN ≪≫ bc ≪≫ push.mapIso iL.symm)
  exact (finrank_H0_of_pushforward_fixedRank K L.obj N' d).symm

end HodgeAtoms.Stack
