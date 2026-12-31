module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glue_iso
import StacksFrontier.Topology.Sheaves.Cohomology.LocallyConcentratedFormality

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



attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- Maps of modules on a scheme stack agree if they agree in étale neighbourhoods
of every point. Neighbourhoods may be chosen independently at the different points. -/
theorem bigJFixed_etale_ext {T : Scheme.{0}} {L M : Mod[schemeStack T]} (f g : L ⟶ M)
    (h : ∀ x : T, ∃ (W : Scheme.{0}) (v : W ⟶ T) (w : W), Etale v ∧ v w = x ∧
      (P(E[schemeStackMap v,DM[T],DM[W]])).map f =
        (P(E[schemeStackMap v,DM[T],DM[W]])).map g) : f = g := by
  classical
  choose W v w he hw hh using h
  have hv (i : T) := @schemeStackMap_representableEtale _ _ (v i) (he i)
  let V : T → AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor :=
    fun i => ⟨AlgSpace.ofScheme.obj (W i), schemeStackMap (v i), hv i⟩
  refine Stacks.SheafOfModules.hom_ext_of_coversTop (V := V) ?_ ?_
  swap
  · intro i
    change f.over (V i) = g.over (V i)
    rw [← etalePullbackHomToOverHom_map DM[T], ← etalePullbackHomToOverHom_map DM[T]]
    exact congrArg (etalePullbackHomToOverHom DM[T] (V i)) (hh i)
  apply jointEtaleCharts_coversTop DM[T] W (fun i => schemeStackMap (v i)) hv
  intro Q t z
  obtain ⟨u, ⟨e⟩⟩ := exists_schemeStackMap_iso t
  let i := u z
  let y := w i
  have hy : v i y = u z := hw i
  obtain ⟨R, _⟩ := (hv i).2.2 Q t
  obtain ⟨q, -, hq⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback y z hy
  let P := pullback (v i) u
  let l := pullback.snd (v i) u
  let k := pullback.fst (v i) u
  let η : ((schemeStackMap (v i)).app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk k)) ≅
        (t.app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk l)) :=
    eqToIso (congrArg (fun a : P ⟶ T => ULift.up (Discrete.mk a)) (show k ≫ v i = l ≫ u from pullback.condition)) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e.symm ⟨op P⟩)).app (ULift.up (Discrete.mk l))
  obtain ⟨m, -, hm⟩ := R.exists_map_of_iso k l η
  refine ⟨i, R, Points.map m (schemePoint P q), ?_⟩
  rw [← pointsMap_comp, hm, schemePoint_map]
  exact congrArg (schemePoint Q) hq
end HodgeAtoms
