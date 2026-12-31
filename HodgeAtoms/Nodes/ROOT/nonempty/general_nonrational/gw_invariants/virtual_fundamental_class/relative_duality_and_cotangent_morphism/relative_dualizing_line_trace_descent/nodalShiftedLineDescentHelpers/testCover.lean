module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.chartFactor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartImageExistence.representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale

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

private theorem schemeEtaleFamily_coversTop {T : Scheme.{u}} {ι : Type u}
    (W : ι → Scheme.{u}) (v : ∀ i, W i ⟶ T)
    (hv : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap (v i)))
    (hc : ∀ x : T, ∃ i, ∃ y, v i y = x) :
    (etaleTopology (schemeStack T).toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (W i), schemeStackMap (v i), hv i⟩) := by
  apply jointEtaleCharts_coversTop DM[T] W (fun i => schemeStackMap (v i)) hv
  intro Q t z
  obtain ⟨u, ⟨e⟩⟩ := exists_schemeStackMap_iso t
  obtain ⟨i, y, hy⟩ := hc (u z)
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

/-- Any scheme test of X lifts étale locally to the curves of affine étale nodal charts. -/
theorem nodalChartTestCover_points {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f)
    {T : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack T) X) :
    ∃ (W : T → Scheme.{u}) (v : ∀ i, W i ⟶ T)
      (hv : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap (v i))),
      (etaleTopology (schemeStack T).toSchPseudofunctor).CoversTop
        (fun i => ⟨AlgSpace.ofScheme.obj (W i), schemeStackMap (v i), hv i⟩) ∧
      (∀ (Z : Scheme.{u}) (q : Z ⟶ T),
        ∃ h : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap (pullback.snd (v i) q)),
          (etaleTopology (schemeStack Z).toSchPseudofunctor).CoversTop
            (fun i => ⟨AlgSpace.ofScheme.obj (pullback (v i) q), schemeStackMap (pullback.snd (v i) q), h i⟩)) ∧
      ∀ i, ∃ (V : NodalSchemeChart f) (k : W i ⟶ V.curve),
        IsAffine V.base ∧ IsRepresentableWith (HoldsViaSome @Etale) V.toBase ∧
        Nonempty (Cell(schemeStack (W i), X; (schemeStackMap (v i)).vcomp a,
          (schemeStackMap k).vcomp V.toCurve)) := by
  classical
  choose V W v u ha he _ hw hc e using
    exists_etale_factor_nodalChart_univ f hS hf (a.vcomp f)
  have hv (i : T) := @schemeStackMap_representableEtale _ _ (v i) (hw i)
  refine ⟨W, v, hv, schemeEtaleFamily_coversTop W v hv (fun x => ⟨x, hc x⟩), ?_, ?_⟩
  · intro Z q
    have h (i : T) : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap (pullback.snd (v i) q)) := by
      let _ := hw i
      exact schemeStackMap_representableEtale _
    refine ⟨h, schemeEtaleFamily_coversTop _ _ h ?_⟩
    intro z
    obtain ⟨y, hy⟩ := hc (q z)
    obtain ⟨w, -, hw'⟩ := Scheme.Pullback.exists_preimage_pullback y z hy
    exact ⟨q z, w, hw'⟩
  intro i
  obtain ⟨k, -, δ, -⟩ := exists_nodalChart_factor (V i) ((schemeStackMap (v i)).vcomp a)
    (u i) (Pseudofunctor.StrongTrans.associator (schemeStackMap (v i)) a f ≪≫ (e i).some)
  exact ⟨V i, k, ha i, he i, ⟨δ.symm⟩⟩

/-- Any scheme test of X lifts étale locally to the curves of affine étale nodal charts. -/
theorem nodalChartTestCover {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f)
    {T : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack T) X) :
    ∃ (W : T → Scheme.{u}) (v : ∀ i, W i ⟶ T)
      (hv : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap (v i))),
      (etaleTopology (schemeStack T).toSchPseudofunctor).CoversTop
        (fun i => ⟨AlgSpace.ofScheme.obj (W i), schemeStackMap (v i), hv i⟩) ∧
      ∀ i, ∃ (V : NodalSchemeChart f) (k : W i ⟶ V.curve),
        IsAffine V.base ∧ IsRepresentableWith (HoldsViaSome @Etale) V.toBase ∧
        Nonempty (Cell(schemeStack (W i), X; (schemeStackMap (v i)).vcomp a,
          (schemeStackMap k).vcomp V.toCurve)) := by
  obtain ⟨W, v, hv, hc, -, hf'⟩ := nodalChartTestCover_points hS hf a
  exact ⟨W, v, hv, hc, hf'⟩
end HodgeAtoms
