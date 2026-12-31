module
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.cycle.connected_ranks
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.presentation
public import HodgeAtoms.Nodes.def.stack_layer.geometric_point
import HodgeAtoms.Nodes.def.chow.stack_points_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.realize_geometric
import HodgeAtoms.Nodes.def.chow.equivariant_chern_operations_compatible.split_modules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_alt_clopen_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.scheme_realization_comparison
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.dualModules
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.child2.sheaf_equivalence

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped CategoryTheory.Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
variable {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (A : DifferentialStackModules X)
    (ha : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) A)
include ha

/-- The fibre of a vector bundle at a geometric point has a rank. -/
theorem bigJFixed_bundle_point_rank (x : GeometricPoint X) :
    ∃ n : ℕ, EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{1} (structureSheafComparison (schemeStack (Spec
        (CommRingCat.of x.K)))).inv).obj ((dmModulePullback x.point hX (schemeStack_isDeligneMumford
        _)).obj A)) n := by
  let S := Spec (CommRingCat.of x.K)
  have : ConnectedSpace (StackPoints (schemeStack S)) := by
    have c := isHomeomorph_stackPointsOfScheme_id S
    exact c.surjective.connectedSpace c.continuous
  exact exists_etaleModuleHasRank_of_connected (schemeStack_isDeligneMumford S) _
    (dmModulePullback_isFiniteLocallyFree x.point hX _ A ha)

/-- A vector bundle whose geometric fibres all have rank zero vanishes. -/
theorem bigJFixed_bundle_detect
    (h : ∀ (x : GeometricPoint X) (n : ℕ), EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{1} (structureSheafComparison (schemeStack (Spec
        (CommRingCat.of x.K)))).inv).obj ((dmModulePullback x.point hX (schemeStack_isDeligneMumford
        _)).obj A)) n → n = 0) : IsZero A := by
  suffices ∃ E : StackFiniteLocallyFreeModule X,
      (∀ (x : X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = 0) ∧
      Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale E) ≅ A) by
    obtain ⟨E,he,⟨i⟩⟩ := this
    have hz : IsZero E.carrier := (IsZero.iff_id_eq_zero _).mpr
      (stackFiniteLocallyFree_id_eq_zero_of_rank_zero E he)
    exact (Functor.map_isZero (SheafOfModules.restrictScalars (structureSheafComparison X).hom)
      (stackFiniteLocallyFree_toEtale_isZero_of_carrier_isZero hz)).of_iso i.symm
  apply exists_stackFiniteLocallyFreeModule_etaleIso_of_geometric_rank hX A ha 0
  intro K _ _ x N e t
  let S := Spec (CommRingCat.of K)
  let y : GeometricPoint X := { K := K, point := projectiveBundlePoint (Y := X) ⟨S,x⟩ }
  obtain ⟨n,hn⟩ := bigJFixed_bundle_point_rank hX A ha y
  obtain ⟨B,hB,⟨j⟩⟩ := stackFiniteLocallyFree_ofEtale_hasRank (schemeStack_isDeligneMumford S) _ n hn
  let i := (SheafOfModules.restrictScalars (structureSheafComparison (schemeStack S)).hom).mapIso j ≪≫
    (sheafRestrictEquiv (structureSheafComparison (schemeStack S))).counitIso.app _ ≪≫ e.some.symm
  obtain ⟨k⟩ := stackFiniteLocallyFree_pullback_id_iso_of_normalChartEtaleModule S
    (schemeStack_isDeligneMumford S) B N.obj N.property i
  rw [← FiniteLocallyFreeSheaf.rank_eq_of_iso (E := B.pullback ⟨S,⟨⟨𝟙 S⟩⟩⟩) (F := N) k,
    hB, h y n hn]

end HodgeAtoms.Stack
