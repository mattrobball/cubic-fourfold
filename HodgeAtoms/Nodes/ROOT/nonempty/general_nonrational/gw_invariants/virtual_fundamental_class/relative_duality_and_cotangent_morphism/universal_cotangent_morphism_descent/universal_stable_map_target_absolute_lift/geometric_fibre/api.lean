module

public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank.lifted_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank.point_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank.slice_point_relation

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local irreducible] sliceExtension markedMapPull
set_option backward.isDefEq.respectTransparency false in
/-- Identify the geometric fibre with its stable curve on points,
compatibly with the projection and the universal target map. -/
theorem exists_pointRelation_of_geometricPoint
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : StableMapUniversalCurve Y n β)
    (K : Type) [Field K]
    (g : Spec (.of K) ⟶ Spec (.of ℂ))
    (ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj ⟨op (Over.mk g)⟩)
    (x : StackInGroupoids.Hom (schemeStack (Spec (.of K))) (stableMapDMRealization Y n β).X) :
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    ∀ (v : M₀.obj ⟨op (Over.mk g)⟩), v.obj = ξ →
      (inclFibre (F := M₀) (Spec (.of K)) g).obj v = (by with_unfolding_all exact (schemePointObject x).fiber) →
      ∃ Rel : ∀ W : Scheme.{0},
        CategoricalPullback (U.proj.app ⟨op W⟩).toFunctor (x.app ⟨op W⟩).toFunctor →
          (W ⟶ ξ.of.obj.curve.total) → Prop,
        (∀ W z, ∃ l, Rel W z l) ∧
        (∀ W z l l', Rel W z l → Rel W z l' → l = l') ∧
        (∀ W z z' l, (z ⟶ z') → Rel W z l → Rel W z' l) ∧
        (∀ W z z' l, Rel W z l → Rel W z' l → Nonempty (z ≅ z')) ∧
        (∀ (W V : Scheme.{0}) (w : V ⟶ W) z l, Rel W z l →
          Rel V ((TauCeti.Stack.twoFiberProduct.map.{1, 0} U.proj x w.op).obj z) (w ≫ l)) ∧
        (∀ W l, ∃ z, Rel W z l) ∧
        (∀ W z l, Rel W z l → l ≫ ξ.of.obj.curve.toBase = z.snd.down.as) ∧
        ∀ W z l, Rel W z l →
          l ≫ ξ.of.obj.map ≫ pullback.fst Y.structureMap (Over.mk g).hom =
            ((U.f.app ⟨op W⟩).toFunctor.obj z.fst).down.as := by
  have := degreeStableMapProperty_isClosed Y n β
  intro M₀ v hv hinc
  subst ξ
  let S : Scheme.{0} := Spec (.of ℂ)
  let T : Scheme.{0} := Spec (.of K)
  let U₀ := tautologicalCurve Y n β
  obtain ⟨_, iM, _, iU, e, _, hiM, _, hiU, he, hπ, _, ht⟩ := U.isLift
  obtain ⟨_, hX, hIso⟩ := strongTrans_of_eqRec_iso_aux_public hπ
  have hα := strongTrans_of_heq_iso_public
    (M := (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (U₀ := U₀.1) hX hIso
  have hsquare := exists_liftedProjectionSquare (M₀ := M₀) (U₀ := U₀.1)
    (M := (stableMapDMRealization Y n β).X.toSchPseudofunctor) (A := sliceExtension U₀.1)
    (U := U.curve.toSchPseudofunctor) (TauCeti.Stack.twoFiberProduct.fst U.p U.q) U₀.2 iM iU e hα
  let j := hsquare.choose
  have hj := hsquare.choose_spec.1
  let sq := Classical.choice hsquare.choose_spec.2
  have hpoint : (iM.app ⟨op (Over.mk g)⟩).toFunctor.obj v ≅
      (x.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩ :=
    by
      have hi := Exists.choose hiM (Over.mk g)
      with_unfolding_all
        have hv' := Functor.congr_obj hi v
        have hh := hv'.trans hinc
        exact eqToIso hh
  have hl := exists_tautologicalCurve_pointMap_eval Y n β T g v
  let lam := hl.choose
  have laws := hl.choose_spec
  have hbase := laws.1
  have hres := laws.2.1
  have hinj := laws.2.2.1
  have hhom := laws.2.2.2.1
  have hthin := laws.2.2.2.2.1
  have hsurj := laws.2.2.2.2.2.1
  have heval := laws.2.2.2.2.2.2
  have hMg : ∀ b, IsGroupoid ((sliceExtension M₀).obj b) :=
    fun b => (stableMapDMRealization Y n β).X.isGroupoid b.as.unop
  have core := exists_pointRelation_of_sliceProjection S M₀ U.curve hMg U.proj
  have geom := core
    iM hiM j U₀.1 U₀.2 iU hiU e he hj sq
  have atPoint := geom (fun d => hthin d.left d.hom) T x g v hpoint
  have atCurve := atPoint
    v.obj.of.obj.curve.total v.obj.of.obj.curve.toBase Y.scheme
    (v.obj.of.obj.map ≫ pullback.fst Y.structureMap (Over.mk g).hom) U.f
  refine atCurve ?_
  refine Exists.intro lam ?_
  refine And.intro hbase ?_
  refine And.intro ?_ (And.intro hinj (And.intro hhom (And.intro hsurj ?_)))
  · intro W a l ha z ψ V w ha'
    have h := hres W a l ha z ψ V w ha'
    refine Eq.trans ?_ h
    apply congrArg
    apply Iso.ext
    exact Category.id_comp _
  · intro W a l ha z ψ
    have heq := onComparison_point_eq Y n β U.p U.q iU e U.f ht ⟨op (Over.mk a)⟩ z
    have hh := heval W a l ha z ψ
    rw [hh, universalTargetCodomainPoint_of_ulift] at heq
    exact heq.symm

end HodgeAtoms.Stack
