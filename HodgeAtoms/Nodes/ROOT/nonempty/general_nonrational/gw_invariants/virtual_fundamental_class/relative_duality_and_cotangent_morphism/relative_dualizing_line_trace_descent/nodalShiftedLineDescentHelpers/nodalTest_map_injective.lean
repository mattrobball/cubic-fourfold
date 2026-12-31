module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
import StacksFrontier.Topology.Sheaves.Cohomology.LocallyConcentratedFormality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.overBridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


/-- A single site object covering the final object detects equality of pulled back maps. -/
theorem nodalTest_map_injective_of_cover {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (A : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (hc : (etaleTopology Y.toSchPseudofunctor).CoversTop (fun _ : PUnit.{u+1} => A))
    {L M : Mod[Y]} (a b : L ⟶ M)
    (h : (P(E[A.v,hY,algebraicSpace_isDeligneMumford A.V])).map a =
      (P(E[A.v,hY,algebraicSpace_isDeligneMumford A.V])).map b) : a = b := by
  have he : a.over A = b.over A :=
    (etalePullbackHomToOverHom_map hY A a).symm.trans
      ((congrArg (etalePullbackHomToOverHom hY A (L := L) (M := M)) h).trans
        (etalePullbackHomToOverHom_map hY A b))
  exact Stacks.SheafOfModules.hom_ext_of_coversTop hc (f := a) (g := b) (fun _ => he)

/-- Pullback on modules on the algebraic-space étale site of a scheme along a surjective étale scheme map is faithful. -/
theorem nodalTest_map_injective
    {T W : Scheme.{u}} (p : W ⟶ T) (hp : Etale p) (hs : Surjective p)
    {L M : Mod[schemeStack T]} (a b : L ⟶ M)
    (h : (P(E[schemeStackMap p,DM[T],DM[W]])).map a =
      (P(E[schemeStackMap p,DM[T],DM[W]])).map b) : a = b := by
  let A : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj W, schemeStackMap p, schemeStackMap_representableEtale p⟩
  have hs' : IsRepresentableWith (HoldsViaSome @Surjective) (schemeStackMap p) := by
    rw [schemeStackMap_def]
    exact schemeMap_isRepresentableWith p (P := @Surjective) hs
  have hc : (etaleTopology (schemeStack T).toSchPseudofunctor).CoversTop
      (fun _ : PUnit.{u+1} => A) := by
    refine jointEtaleCharts_coversTop DM[T] (fun _ : PUnit.{u+1} => W)
      (fun _ => schemeStackMap p) (fun _ => A.isEtale) (fun S s x => ?_)
    obtain ⟨R, π, hπ⟩ := ((isRepresentableWith_iff _).mp hs').2.2 S s
    obtain ⟨u, hu⟩ := hπ.surj x
    refine ⟨PUnit.unit, R, Points.map π.a (schemePoint π.U u), ?_⟩
    rw [← pointsMap_comp]
    let f : π.U ⟶ S := yoneda.preimage (π.a ≫ R.toBase)
    exact (congrArg (fun k => Points.map k (schemePoint π.U u))
      (yoneda.map_preimage (π.a ≫ R.toBase)).symm).trans
        ((schemePoint_map f u).trans (congrArg (schemePoint S) hu))
  exact nodalTest_map_injective_of_cover DM[T] A hc a b h

end HodgeAtoms
