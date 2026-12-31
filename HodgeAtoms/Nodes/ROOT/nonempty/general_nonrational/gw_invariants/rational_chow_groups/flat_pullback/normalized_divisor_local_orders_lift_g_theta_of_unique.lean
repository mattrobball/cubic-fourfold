module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks

import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_isom_glue_etale_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.Tactic.CategoryTheory.BicategoryCoherence
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.UniversallyInjective
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_coarse_common_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_g_theta_of_unique_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_g_theta_of_unique_aux1c
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_g_theta_of_unique_aux2

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The cover context of a descent datum `(T, a, b, e)`: étale pullback of the
presentation along the classifying morphism of `e`, the transported `ηR0` fibre as a
local isomorphism, and the classifying square.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
private noncomputable def aux_cover_mk {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {T : Scheme.{u}}
    {a b : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op T))}
    (e : (U.A.map.app (.mk (op T))).toFunctor.obj a ≅
      (U.A.map.app (.mk (op T))).toFunctor.obj b) :
    AuxCoverCtx U := by
    let fib : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map)).obj (.mk (op T)) :=
      ⟨a, b, e⟩
    -- Transport `fib` to a point of `U.R.space` via the bicategorical equivalence.
    let pR : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} U.R.space).obj (.mk (op T)) :=
      (U.R.bicategoricalEquivalence.inv.app (.mk (op T))).toFunctor.obj fib
    -- The corresponding morphism `yoneda.obj T ⟶ U.R.space`.
    let g : yoneda.obj T ⟶ U.R.space :=
      CategoryTheory.yonedaEquiv.symm pR.down.as
    -- Etale-surjective pullback of the presentation along `g`.
    let hr := U.π.isEtaleAtlas.relativelyRepresentable
    let Q : Scheme.{u} := hr.pullback g
    let φQ : Q ⟶ U.π.U := hr.fst' g
    let πQ : Q ⟶ T := hr.snd g
    haveI : Etale πQ := U.π.isEtaleAtlas.etale_snd g
    haveI : Surjective πQ := U.π.isEtaleAtlas.surjective_snd g
    -- Local iso over `Q`: fibre of `U.ηR0` at the `φQ`-point, transported to the
    -- pullbacks of `a` and `b` along `πQ` (explicit objects; no unfolding).
    let Fν : StackInGroupoids.{u} := (U.ν.sourceWhole.W.toStackOver U.ν.source).X
    let xT : Fν.toSchPseudofunctor.obj (.mk (op T)) :=
      (U.ψ.app (.mk (op T))).toFunctor.obj a
    let yT : Fν.toSchPseudofunctor.obj (.mk (op T)) :=
      (U.ψ.app (.mk (op T))).toFunctor.obj b
    let xQ : Fν.toSchPseudofunctor.obj (.mk (op Q)) :=
      (Fν.toSchPseudofunctor.map πQ.op.toLoc).toFunctor.obj xT
    let yQ : Fν.toSchPseudofunctor.obj (.mk (op Q)) :=
      (Fν.toSchPseudofunctor.map πQ.op.toLoc).toFunctor.obj yT
    let ptR0 : (schemeStack U.π.U).toSchPseudofunctor.obj (.mk (op Q)) :=
      ((HodgeAtoms.schemeStackMap φQ).app (.mk (op Q))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Q) (op Q)).symm (𝟙 Q))
    -- Fibre of `U.ηR0` at `ptR0`, then transport to `xQ ≅ yQ`.
    -- Correspondence: U.e1 identifies m≫fst with schemeStackMap U.ρ2 (fst ↔ a),
    -- U.e2 identifies m≫snd with schemeStackMap U.ρ1 (snd ↔ b), so U.ηR0 : U.ρ1≫ψ ≅ U.ρ2≫ψ
    -- runs b-side → a-side; use ηfib.symm to go a-side → b-side for xQ ≅ yQ.
    let ηfib :=
      (Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app ptR0
    let isoE1 :=
      (Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp U.e1 (.mk (op Q)))).app ptR0
    let isoE2 :=
      (Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp U.e2 (.mk (op Q)))).app ptR0
    let aQ : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q)) :=
      ((schemeStack U.A.U).toSchPseudofunctor.map πQ.op.toLoc).toFunctor.obj a
    let bQ : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q)) :=
      ((schemeStack U.A.U).toSchPseudofunctor.map πQ.op.toLoc).toFunctor.obj b
    let fA : T ⟶ U.A.U :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op T)) a
    let fB : T ⟶ U.A.U :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op T)) b
    have hwQ : yoneda.map φQ ≫ U.π.a = yoneda.map πQ ≫ g := by
      change yoneda.map (hr.fst' g) ≫ U.π.a = yoneda.map (hr.snd g) ≫ g
      rw [hr.map_fst' g]
      exact hr.w g
    have hφρ2 : φQ ≫ U.ρ2 = πQ ≫ fA := by
      apply yoneda.map_injective
      calc
        yoneda.map (φQ ≫ U.ρ2)
            = yoneda.map φQ ≫ yoneda.map U.ρ2 := by rw [Functor.map_comp]
        _ = yoneda.map φQ ≫ (U.π.a ≫ U.R.toSource) := by rw [U.hρ2map]
        _ = (yoneda.map φQ ≫ U.π.a) ≫ U.R.toSource := by rw [Category.assoc]
        _ = (yoneda.map πQ ≫ g) ≫ U.R.toSource := by rw [hwQ]
        _ = yoneda.map πQ ≫ (g ≫ U.R.toSource) := by rw [Category.assoc]
        _ = yoneda.map πQ ≫ yoneda.map fA := by
              -- g ≫ U.R.toSource = yoneda.map fA via toSource_app at pR
              congr 1
              apply yonedaEquiv.injective
              rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
              have hg : yonedaEquiv g = pR.down.as := Equiv.apply_symm_apply _ _
              rw [hg, SpaceRep.toSource_app]
              -- goal: objEquiv ((U.R.equiv _).obj ⟨⟨pR.down.as⟩⟩).fst = fA = objEquiv a
              change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op T)
                  ((U.R.equiv (op T)).obj (ULift.up (Discrete.mk pR.down.as))).fst =
                Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op T) a
              refine congrArg _ ?_
              -- pR = inv(fib); counit recovers fib; fst of that iso equals a
              haveI : (U.R.equiv (op T)).IsEquivalence := U.R.isEquivalence (op T)
              let E := (U.R.equiv (op T)).asEquivalence
              have hpR : E.inverse.obj fib = pR := rfl
              have hcounit : E.functor.obj pR ≅ fib :=
                (E.functor.mapIso (eqToIso hpR.symm)) ≪≫
                  (eqToIso (by rfl : E.functor.obj (E.inverse.obj fib) =
                    (E.inverse ⋙ E.functor).obj fib)) ≪≫
                  E.counitIso.app fib ≪≫
                  (eqToIso (Functor.id_obj fib))
              have hfst :
                  (E.functor.obj pR).fst ≅ a :=
                (CategoryTheory.Limits.CategoricalPullback.π₁
                    (U.A.map.app (.mk (op T))).toFunctor
                    (U.A.map.app (.mk (op T))).toFunctor).mapIso hcounit ≪≫
                  (eqToIso (show
                    (CategoryTheory.Limits.CategoricalPullback.π₁
                      (U.A.map.app (.mk (op T))).toFunctor
                      (U.A.map.app (.mk (op T))).toFunctor).obj fib = a from rfl))
              have hpR' : ULift.up (Discrete.mk pR.down.as) = pR := by
                cases pR with | up d => cases d with | mk x => rfl
              -- E.functor = U.R.equiv; scheme-stack fibres are discrete (ofSheaf)
              rw [hpR']
              change (E.functor.obj pR).fst = a
              haveI : CategoryTheory.IsDiscrete
                  ((schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op T))) := by
                rw [schemeStack]
                infer_instance
              exact IsDiscrete.eq_of_hom hfst.hom
        _ = yoneda.map (πQ ≫ fA) := by rw [Functor.map_comp]
    have hφρ1 : φQ ≫ U.ρ1 = πQ ≫ fB := by
      apply yoneda.map_injective
      calc
        yoneda.map (φQ ≫ U.ρ1)
            = yoneda.map φQ ≫ yoneda.map U.ρ1 := by rw [Functor.map_comp]
        _ = yoneda.map φQ ≫ (U.π.a ≫ U.R.toBase) := by rw [U.hρ1map]
        _ = (yoneda.map φQ ≫ U.π.a) ≫ U.R.toBase := by rw [Category.assoc]
        _ = (yoneda.map πQ ≫ g) ≫ U.R.toBase := by rw [hwQ]
        _ = yoneda.map πQ ≫ (g ≫ U.R.toBase) := by rw [Category.assoc]
        _ = yoneda.map πQ ≫ yoneda.map fB := by
              congr 1
              apply yonedaEquiv.injective
              rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
              have hg : yonedaEquiv g = pR.down.as := Equiv.apply_symm_apply _ _
              rw [hg, SpaceRep.toBase_app, SpaceRep.objOf_eq]
              change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op T)
                  ((U.R.equiv (op T)).obj (ULift.up (Discrete.mk pR.down.as))).snd =
                Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op T) b
              refine congrArg _ ?_
              haveI : (U.R.equiv (op T)).IsEquivalence := U.R.isEquivalence (op T)
              let E := (U.R.equiv (op T)).asEquivalence
              have hpR : E.inverse.obj fib = pR := rfl
              have hcounit : E.functor.obj pR ≅ fib :=
                (E.functor.mapIso (eqToIso hpR.symm)) ≪≫
                  (eqToIso (by rfl : E.functor.obj (E.inverse.obj fib) =
                    (E.inverse ⋙ E.functor).obj fib)) ≪≫
                  E.counitIso.app fib ≪≫
                  (eqToIso (Functor.id_obj fib))
              have hsnd :
                  (E.functor.obj pR).snd ≅ b :=
                (CategoryTheory.Limits.CategoricalPullback.π₂
                    (U.A.map.app (.mk (op T))).toFunctor
                    (U.A.map.app (.mk (op T))).toFunctor).mapIso hcounit ≪≫
                  (eqToIso (show
                    (CategoryTheory.Limits.CategoricalPullback.π₂
                      (U.A.map.app (.mk (op T))).toFunctor
                      (U.A.map.app (.mk (op T))).toFunctor).obj fib = b from rfl))
              have hpR' : ULift.up (Discrete.mk pR.down.as) = pR := by
                cases pR with | up d => cases d with | mk x => rfl
              rw [hpR']
              change (E.functor.obj pR).snd = b
              haveI : CategoryTheory.IsDiscrete
                  ((schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op T))) := by
                rw [schemeStack]
                infer_instance
              exact IsDiscrete.eq_of_hom hsnd.hom
        _ = yoneda.map (πQ ≫ fB) := by rw [Functor.map_comp]
    -- Classifying square: (schemeStackMap U.ρ2)(ptR0) ≅ aQ (fst↔U.ρ2↔a)
    -- and (schemeStackMap U.ρ1)(ptR0) ≅ bQ (snd↔U.ρ1↔b), via
    -- yoneda.map φQ ≫ U.π.a = yoneda.map πQ ≫ g and the fibre projections of fib.
    let rho2_to_aQ :
        ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj ptR0 ≅ aQ := by
      -- ptR0 = point of φQ
      have hpt :
          ptR0 =
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.π.U) (op Q)).symm φQ := by
        simpa using
          (schemeStackMap_app_obj_point φQ (ψ := 𝟙 Q) (b := op Q)).trans
            (by rw [Category.id_comp])
      -- LHS = point of φQ ≫ U.ρ2
      have hLHS :
          ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj ptR0 =
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op Q)).symm
              (φQ ≫ U.ρ2) := by
        rw [hpt, schemeStackMap_app_obj_point]
      -- aQ = point of πQ ≫ fA
      have hRHS :
          aQ =
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op Q)).symm
              (πQ ≫ fA) := by
        -- eq_symm_apply: objEquiv aQ = πQ ≫ fA → aQ = symm (πQ ≫ fA)
        refine (Equiv.eq_symm_apply
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op Q))).mpr ?_
        -- rewrite schemeStack to ofPresheaf so objEquiv_map applies
        have hSS := schemeStack_toSchPseudofunctor U.A.U
        simp only [aQ, fA, hSS]
        exact Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
          (P := yoneda.obj U.A.U) πQ.op.toLoc a
      -- Goal reduces to φQ ≫ U.ρ2 = πQ ≫ fA
      rw [hLHS, hRHS]
      exact eqToIso (congrArg _ hφρ2)
    let rho1_to_bQ :
        ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj ptR0 ≅ bQ := by
      -- Mirror of rho2_to_aQ: toBase / U.ρ1 / b / snd
      have hpt :
          ptR0 =
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.π.U) (op Q)).symm φQ := by
        simpa using
          (schemeStackMap_app_obj_point φQ (ψ := 𝟙 Q) (b := op Q)).trans
            (by rw [Category.id_comp])
      have hLHS :
          ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj ptR0 =
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op Q)).symm
              (φQ ≫ U.ρ1) := by
        rw [hpt, schemeStackMap_app_obj_point]
      have hRHS :
          bQ =
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op Q)).symm
              (πQ ≫ fB) := by
        refine (Equiv.eq_symm_apply
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op Q))).mpr ?_
        have hSS := schemeStack_toSchPseudofunctor U.A.U
        simp only [bQ, fB, hSS]
        exact Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
          (P := yoneda.obj U.A.U) πQ.op.toLoc b
      rw [hLHS, hRHS]
      exact eqToIso (congrArg _ hφρ1)
    -- Then (m≫fst)(ptR0) ≅ aQ via U.e1, and (m≫snd)(ptR0) ≅ bQ via U.e2.
    let clsA :
        ((U.m ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} U.A.map U.A.map)).app
            (.mk (op Q))).toFunctor.obj ptR0 ≅ aQ :=
      isoE1 ≪≫ rho2_to_aQ
    let clsB :
        ((U.m ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} U.A.map U.A.map)).app
            (.mk (op Q))).toFunctor.obj ptR0 ≅ bQ :=
      isoE2 ≪≫ rho1_to_bQ
    -- Naturality of ψ: ψ(aQ) ≅ xQ and ψ(bQ) ≅ yQ
    -- ((map πQ ≫ U.ψ.app Q).obj a = ψ(aQ) and (U.ψ.app T ≫ Fν.map πQ).obj a = xQ).
    let natA :
        (U.ψ.app (.mk (op Q))).toFunctor.obj aQ ≅ xQ :=
      (Cat.Hom.toNatIso (U.ψ.naturality πQ.op.toLoc)).app a
    let natB :
        (U.ψ.app (.mk (op Q))).toFunctor.obj bQ ≅ yQ :=
      (Cat.Hom.toNatIso (U.ψ.naturality πQ.op.toLoc)).app b
    -- (U.ρ2≫ψ)(ptR0) ≅ xQ via U.e1, classifying, naturality
    -- (starts at ψ((schemeStackMap U.ρ2)(ptR0)), defeq to (U.ρ2≫ψ)(ptR0)).
    let transXθ :=
      ((U.ψ.app (.mk (op Q))).toFunctor.mapIso isoE1.symm) ≪≫
        ((U.ψ.app (.mk (op Q))).toFunctor.mapIso clsA) ≪≫ natA
    -- (U.ρ1≫ψ)(ptR0) ≅ yQ via U.e2, classifying, naturality.
    let transYθ :=
      ((U.ψ.app (.mk (op Q))).toFunctor.mapIso isoE2.symm) ≪≫
        ((U.ψ.app (.mk (op Q))).toFunctor.mapIso clsB) ≪≫ natB
    let eQθ : xQ ≅ yQ := transXθ.symm ≪≫ ηfib.symm ≪≫ transYθ

    let transX : (U.ψ.app (.mk (op Q))).toFunctor.obj
        (((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj ptR0) ≅
      ((Fν.toSchPseudofunctor.map πQ.op.toLoc).toFunctor.obj
        ((U.ψ.app (.mk (op T))).toFunctor.obj a)) :=
      ((U.ψ.app (.mk (op Q))).toFunctor.mapIso rho2_to_aQ) ≪≫ natA
    let transY : (U.ψ.app (.mk (op Q))).toFunctor.obj
        (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj ptR0) ≅
      ((Fν.toSchPseudofunctor.map πQ.op.toLoc).toFunctor.obj
        ((U.ψ.app (.mk (op T))).toFunctor.obj b)) :=
      ((U.ψ.app (.mk (op Q))).toFunctor.mapIso rho1_to_bQ) ≪≫ natB
    have htransX : transX =
        ((U.ψ.app (.mk (op Q))).toFunctor.mapIso isoE1.symm) ≪≫
          ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (isoE1 ≪≫ rho2_to_aQ)) ≪≫ natA := by
      show ((U.ψ.app (.mk (op Q))).toFunctor.mapIso rho2_to_aQ) ≪≫ natA = _
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
        CategoryTheory.Functor.map_comp]
      simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    have htransY : transY =
        ((U.ψ.app (.mk (op Q))).toFunctor.mapIso isoE2.symm) ≪≫
          ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (isoE2 ≪≫ rho1_to_bQ)) ≪≫ natB := by
      show ((U.ψ.app (.mk (op Q))).toFunctor.mapIso rho1_to_bQ) ≪≫ natB = _
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
        CategoryTheory.Functor.map_comp]
      simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    have heQproof : eQθ = transX.symm ≪≫ ηfib.symm ≪≫ transY := by
      rw [htransX, htransY]
    have hcond : Limits.pullback.fst πQ πQ ≫ πQ = Limits.pullback.snd πQ πQ ≫ πQ :=
      Limits.pullback.condition
    exact ⟨T, a, b, e, Q, φQ, hr.snd g, U.π.isEtaleAtlas.etale_snd g,
      U.π.isEtaleAtlas.surjective_snd g, ptR0, rfl, isoE1, isoE2,
      rho2_to_aQ, rho1_to_bQ, fA, fB, hφρ2, hφρ1, pR, rfl, hwQ,
      transX, transY, htransX, htransY, eQθ, heQproof, hcond⟩

/-- The descent identification `θ`: the unique glued isomorphism over the étale cover
of its cover context.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
private noncomputable def aux_theta {K : Type u} [Field K] (U : AuxUniverseCtx K)
    (huniq : ∀ {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
      [IsLocallyNoetherian B] {X : StackOver B} {W : IntegralClosedSubstack X}
      (ν : normalizationDatum X W)
      (S : Scheme.{u}) [IsNormalScheme S] [IsLocallyNoetherian S]
      (qM : (schemeStack S).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      (hgen : ∀ η : genericPoints S,
        StackPoints.ofScheme qM η.val ∈
          Set.range (Classical.choose (points_map_continuous (Y := W.W.toStack)
            ν.birationalOpenMap.left)))
      (Φ₁ Φ₂ : (schemeStack S).toSchPseudofunctor ⟶
        (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor)
      (α₁ : (Φ₁ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
          ν.nu.left ≅ qM)
      (α₂ : (Φ₂ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
          ν.nu.left ≅ qM),
      ∃! η : Φ₁ ≅ Φ₂,
        Bicategory.whiskerRightIso (Bicategory.whiskerRightIso η
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ν.nu.left ≪≫
          α₂ = α₁) :
    ∀ {T : Scheme.{u}}
      {a b : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((U.A.map.app (.mk (op T))).toFunctor.obj a ≅
        (U.A.map.app (.mk (op T))).toFunctor.obj b) →
      ((U.ψ.app (.mk (op T))).toFunctor.obj a ≅
        (U.ψ.app (.mk (op T))).toFunctor.obj b) :=
  fun {T} {a b} e => by
    let C := aux_cover_mk U e
    haveI : Etale C.πQ := C.etπQ
    haveI : Surjective C.πQ := C.surjπQ
    exact Classical.choose
      (stack_isom_glue_etale_surjective (U.ν.sourceWhole.W.toStackOver U.ν.source).X
        C.πQ _ _ C.eQ _ _ (IsPullback.of_hasPullback C.πQ C.πQ)
        (aux_cover_hcompat_aux U huniq C)).exists

/-- Characterization of `θ`: its pullback along the cover of its cover context is the
local isomorphism `eQ` (the transported `ηR0` fibre).
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
private theorem aux_theta_char {K : Type u} [Field K] (U : AuxUniverseCtx K)
    (huniq : ∀ {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
      [IsLocallyNoetherian B] {X : StackOver B} {W : IntegralClosedSubstack X}
      (ν : normalizationDatum X W)
      (S : Scheme.{u}) [IsNormalScheme S] [IsLocallyNoetherian S]
      (qM : (schemeStack S).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      (hgen : ∀ η : genericPoints S,
        StackPoints.ofScheme qM η.val ∈
          Set.range (Classical.choose (points_map_continuous (Y := W.W.toStack)
            ν.birationalOpenMap.left)))
      (Φ₁ Φ₂ : (schemeStack S).toSchPseudofunctor ⟶
        (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor)
      (α₁ : (Φ₁ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
          ν.nu.left ≅ qM)
      (α₂ : (Φ₂ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
          ν.nu.left ≅ qM),
      ∃! η : Φ₁ ≅ Φ₂,
        Bicategory.whiskerRightIso (Bicategory.whiskerRightIso η
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ν.nu.left ≪≫
          α₂ = α₁)
    {T : Scheme.{u}}
    {a b : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op T))}
    (e : (U.A.map.app (.mk (op T))).toFunctor.obj a ≅
      (U.A.map.app (.mk (op T))).toFunctor.obj b) :
    (((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map
        (aux_cover_mk U e).πQ.op.toLoc).toFunctor.mapIso (aux_theta U huniq e)) =
      (aux_cover_mk U e).eQ := by
  let C := aux_cover_mk U e
  haveI : Etale C.πQ := C.etπQ
  haveI : Surjective C.πQ := C.surjπQ
  exact Classical.choose_spec
    (stack_isom_glue_etale_surjective (U.ν.sourceWhole.W.toStackOver U.ν.source).X
      C.πQ _ _ C.eQ _ _ (IsPullback.of_hasPullback C.πQ C.πQ)
      (aux_cover_hcompat_aux U huniq C)).exists

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back `aux_theta U huniq e` along any morphism `h : Q' ⟶ T` equipped with a
classifying lift `φ' : Q' ⟶ U.π.U` over `U.R.space` yields the transported `ηR0` fibre
at `φ'` conjugated by the `ψ`-naturality isomorphisms along `h`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
private theorem aux_theta_pullback_any_cover {K : Type u} [Field K] (U : AuxUniverseCtx K)
    (huniq : ∀ {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
      [IsLocallyNoetherian B] {X : StackOver B} {W : IntegralClosedSubstack X}
      (ν : normalizationDatum X W)
      (S : Scheme.{u}) [IsNormalScheme S] [IsLocallyNoetherian S]
      (qM : (schemeStack S).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      (hgen : ∀ η : genericPoints S,
        StackPoints.ofScheme qM η.val ∈
          Set.range (Classical.choose (points_map_continuous (Y := W.W.toStack)
            ν.birationalOpenMap.left)))
      (Φ₁ Φ₂ : (schemeStack S).toSchPseudofunctor ⟶
        (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor)
      (α₁ : (Φ₁ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
          ν.nu.left ≅ qM)
      (α₂ : (Φ₂ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
          ν.nu.left ≅ qM),
      ∃! η : Φ₁ ≅ Φ₂,
        Bicategory.whiskerRightIso (Bicategory.whiskerRightIso η
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ν.nu.left ≪≫
          α₂ = α₁)
    {T Q' : Scheme.{u}}
    {a b : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op T))}
    (e : (U.A.map.app (.mk (op T))).toFunctor.obj a ≅
      (U.A.map.app (.mk (op T))).toFunctor.obj b)
    (h : Q' ⟶ T) (φ' : Q' ⟶ U.π.U)
    (hφ' : yoneda.map φ' ≫ U.π.a =
      yoneda.map h ≫ CategoryTheory.yonedaEquiv.symm
        (((U.R.bicategoricalEquivalence.inv.app (.mk (op T))).toFunctor.obj ⟨a, b, e⟩).down.as))
    (clsA' : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q'))).toFunctor.obj (aux_ptφ φ') ≅
      ((schemeStack U.A.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj a)
    (clsB' : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q'))).toFunctor.obj (aux_ptφ φ') ≅
      ((schemeStack U.A.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj b) :
    (((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map
        h.op.toLoc).toFunctor.mapIso (aux_theta U huniq e)) =
      ((Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).app a).symm ≪≫
        aux_eta_tr U φ' clsA' clsB' ≪≫
        (Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).app b := by
  classical
  let F := (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor
  let FA := (schemeStack U.A.U).toSchPseudofunctor
  let C := aux_cover_mk U e
  haveI : Etale C.πQ := C.etπQ
  haveI : Surjective C.πQ := C.surjπQ
  let P := Limits.pullback h C.πQ
  let p₁ : P ⟶ Q' := Limits.pullback.fst h C.πQ
  let p₂ : P ⟶ C.Q := Limits.pullback.snd h C.πQ
  let q : P ⟶ T := p₁ ≫ h
  have hq2 : p₂ ≫ C.πQ = q := Limits.pullback.condition.symm
  have hcomp1 : h.op.toLoc ≫ p₁.op.toLoc = q.op.toLoc := by
    rw [← Quiver.Hom.comp_toLoc, ← op_comp]
  have hcomp2 : C.πQ.op.toLoc ≫ p₂.op.toLoc = q.op.toLoc := by
    rw [← Quiver.Hom.comp_toLoc, ← op_comp, hq2]
  refine aux_iso_faithful_etale_surj (F := (U.ν.sourceWhole.W.toStackOver U.ν.source).X) p₁ _ _ ?_
  let mc1F : ∀ y : F.obj (.mk (op T)),
      (F.map q.op.toLoc).toFunctor.obj y ≅
        (F.map p₁.op.toLoc).toFunctor.obj ((F.map h.op.toLoc).toFunctor.obj y) :=
    fun y => (Cat.Hom.toNatIso (F.mapComp' h.op.toLoc p₁.op.toLoc q.op.toLoc hcomp1)).app y
  let mc2F : ∀ y : F.obj (.mk (op T)),
      (F.map q.op.toLoc).toFunctor.obj y ≅
        (F.map p₂.op.toLoc).toFunctor.obj ((F.map C.πQ.op.toLoc).toFunctor.obj y) :=
    fun y => (Cat.Hom.toNatIso (F.mapComp' C.πQ.op.toLoc p₂.op.toLoc q.op.toLoc hcomp2)).app y
  let mc1A : ∀ x : FA.obj (.mk (op T)),
      (FA.map q.op.toLoc).toFunctor.obj x ≅
        (FA.map p₁.op.toLoc).toFunctor.obj ((FA.map h.op.toLoc).toFunctor.obj x) :=
    fun x => (Cat.Hom.toNatIso (FA.mapComp' h.op.toLoc p₁.op.toLoc q.op.toLoc hcomp1)).app x
  -- Conjugate both sides by `mc1F` to compare over `q`.
  suffices hconj :
      mc1F ((U.ψ.app (.mk (op T))).toFunctor.obj a) ≪≫
        ((F.map p₁.op.toLoc).toFunctor.mapIso
          ((F.map h.op.toLoc).toFunctor.mapIso (aux_theta U huniq e))) ≪≫
        (mc1F ((U.ψ.app (.mk (op T))).toFunctor.obj b)).symm =
      mc1F ((U.ψ.app (.mk (op T))).toFunctor.obj a) ≪≫
        ((F.map p₁.op.toLoc).toFunctor.mapIso
          (((Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).app a).symm ≪≫
            aux_eta_tr U φ' clsA' clsB' ≪≫
            (Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).app b)) ≪≫
        (mc1F ((U.ψ.app (.mk (op T))).toFunctor.obj b)).symm by
    have h' := congrArg (fun k =>
      (mc1F ((U.ψ.app (.mk (op T))).toFunctor.obj a)).symm ≪≫ k ≪≫
        mc1F ((U.ψ.app (.mk (op T))).toFunctor.obj b)) hconj
    apply Iso.ext
    have h'' := congrArg Iso.hom h'
    simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id_assoc, Iso.inv_hom_id, Iso.hom_inv_id, Category.comp_id, Category.id_comp] using h''
  -- LHS reduces through `F(q)(θ e)` and `aux_theta_char` to `aux_cover_eQ_pullback`.
  have hLHS1 :
      mc1F ((U.ψ.app (.mk (op T))).toFunctor.obj a) ≪≫
        ((F.map p₁.op.toLoc).toFunctor.mapIso
          ((F.map h.op.toLoc).toFunctor.mapIso (aux_theta U huniq e))) ≪≫
        (mc1F ((U.ψ.app (.mk (op T))).toFunctor.obj b)).symm =
      (F.map q.op.toLoc).toFunctor.mapIso (aux_theta U huniq e) := by
    apply Iso.ext
    have hnat := (F.mapComp' h.op.toLoc p₁.op.toLoc q.op.toLoc hcomp1).hom.toNatTrans.naturality
      (aux_theta U huniq e).hom
    simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map,
      CategoryTheory.Functor.comp_obj] at hnat
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
      CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv,
      Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, mc1F]
    rw [← Category.assoc, ← hnat, Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app,
      Category.comp_id]
  have hLHS2 :
      (F.map q.op.toLoc).toFunctor.mapIso (aux_theta U huniq e) =
      mc2F ((U.ψ.app (.mk (op T))).toFunctor.obj a) ≪≫
        ((F.map p₂.op.toLoc).toFunctor.mapIso C.eQ) ≪≫
        (mc2F ((U.ψ.app (.mk (op T))).toFunctor.obj b)).symm := by
    rw [← aux_theta_char U huniq e]
    apply Iso.ext
    have hnat := (F.mapComp' C.πQ.op.toLoc p₂.op.toLoc q.op.toLoc hcomp2).hom.toNatTrans.naturality
      (aux_theta U huniq e).hom
    simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map,
      CategoryTheory.Functor.comp_obj] at hnat
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
      CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv,
      Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, mc2F]
    rw [← Category.assoc, ← hnat, Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app,
      Category.comp_id]
  obtain ⟨clsA2, clsB2, hLHS3⟩ := aux_cover_eQ_pullback U C p₂ q hq2
  -- RHS reduces via `aux_eta_pullback` and `U.ψ.naturality_comp'`.
  obtain ⟨clsA1, clsB1, hpb⟩ := aux_eta_pullback U p₁ φ' clsA' clsB'
  have hRHS :
      mc1F ((U.ψ.app (.mk (op T))).toFunctor.obj a) ≪≫
        ((F.map p₁.op.toLoc).toFunctor.mapIso
          (((Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).app a).symm ≪≫
            aux_eta_tr U φ' clsA' clsB' ≪≫
            (Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).app b)) ≪≫
        (mc1F ((U.ψ.app (.mk (op T))).toFunctor.obj b)).symm =
      ((Cat.Hom.toNatIso (U.ψ.naturality q.op.toLoc)).app a).symm ≪≫
        aux_eta_tr U (p₁ ≫ φ') (clsA1 ≪≫ (mc1A a).symm) (clsB1 ≪≫ (mc1A b).symm) ≪≫
        (Cat.Hom.toNatIso (U.ψ.naturality q.op.toLoc)).app b := by
    have hcomp_L : ∀ x : FA.obj (.mk (op T)),
        (mc1F ((U.ψ.app (.mk (op T))).toFunctor.obj x)).hom ≫
            (F.map p₁.op.toLoc).toFunctor.map
              (((Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).app x).inv) =
          (((Cat.Hom.toNatIso (U.ψ.naturality q.op.toLoc)).app x).inv) ≫
            (U.ψ.app (.mk (op P))).toFunctor.map (mc1A x).hom ≫
            (((Cat.Hom.toNatIso (U.ψ.naturality p₁.op.toLoc)).app
              ((FA.map h.op.toLoc).toFunctor.obj x)).hom) := by
      intro x
      have hinv := Pseudofunctor.StrongTrans.naturality_comp'_inv_app U.ψ
        h.op.toLoc p₁.op.toLoc q.op.toLoc hcomp1 x
      simp only [CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv,
        Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, mc1A, mc1F, FA, F]
      rw [hinv]
      simp only [Category.assoc]
      rw [← CategoryTheory.Functor.map_comp_assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
      simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_obj,
        CategoryTheory.Functor.map_id, Category.id_comp, Cat.Hom.inv_hom_id_toNatTrans_app,
        Category.comp_id]
    have hcomp_R : ∀ x : FA.obj (.mk (op T)),
        (F.map p₁.op.toLoc).toFunctor.map
              (((Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).app x).hom) ≫
            (mc1F ((U.ψ.app (.mk (op T))).toFunctor.obj x)).inv =
          (((Cat.Hom.toNatIso (U.ψ.naturality p₁.op.toLoc)).app
              ((FA.map h.op.toLoc).toFunctor.obj x)).inv) ≫
            (U.ψ.app (.mk (op P))).toFunctor.map (mc1A x).inv ≫
            (((Cat.Hom.toNatIso (U.ψ.naturality q.op.toLoc)).app x).hom) := by
      intro x
      have hhom := Pseudofunctor.StrongTrans.naturality_comp'_hom_app U.ψ
        h.op.toLoc p₁.op.toLoc q.op.toLoc hcomp1 x
      simp only [CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv,
        Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, mc1A, mc1F, FA, F]
      rw [hhom, ← CategoryTheory.Functor.map_comp_assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
      simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_obj,
        CategoryTheory.Functor.map_id, Category.id_comp, Cat.Hom.inv_hom_id_toNatTrans_app_assoc]
    have hpb_hom := congrArg Iso.hom hpb
    simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom] at hpb_hom
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
      CategoryTheory.Functor.map_comp, Category.assoc]
    rw [reassoc_of% (hcomp_L a), reassoc_of% hpb_hom, hcomp_R b]
    simp only [aux_eta_tr_def, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
      CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv,
      CategoryTheory.Functor.map_comp, Category.assoc, FA, Iso.hom_inv_id_assoc]
  rw [hLHS1, hLHS2, hRHS]
  have hLHS3' :
      mc2F ((U.ψ.app (.mk (op T))).toFunctor.obj a) ≪≫
        ((F.map p₂.op.toLoc).toFunctor.mapIso C.eQ) ≪≫
        (mc2F ((U.ψ.app (.mk (op T))).toFunctor.obj b)).symm =
      ((Cat.Hom.toNatIso (U.ψ.naturality q.op.toLoc)).app a).symm ≪≫
        aux_eta_tr U (p₂ ≫ C.φQ) clsA2 clsB2 ≪≫
        (Cat.Hom.toNatIso (U.ψ.naturality q.op.toLoc)).app b := hLHS3
  rw [hLHS3']
  have hπa : yoneda.map (p₂ ≫ C.φQ) ≫ U.π.a = yoneda.map (p₁ ≫ φ') ≫ U.π.a := by
    have hpR : C.pR = (U.R.bicategoricalEquivalence.inv.app (.mk (op T))).toFunctor.obj ⟨a, b, e⟩ :=
      C.hpR.symm
    simp only [yoneda.map_comp, Category.assoc, C.hwa, hφ', hpR]
    rw [← Category.assoc, ← yoneda.map_comp, hq2, yoneda.map_comp, Category.assoc]
    rfl
  rw [aux_eta_indep U huniq (p₂ ≫ C.φQ) (p₁ ≫ φ') hπa clsA2 clsB2
    (clsA1 ≪≫ (mc1A a).symm) (clsB1 ≪≫ (mc1A b).symm)]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `aux_theta U huniq` with respect to test-scheme morphisms `g : T' ⟶ T`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
private theorem aux_theta_natural {K : Type u} [Field K] (U : AuxUniverseCtx K)
    (huniq : ∀ {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
      [IsLocallyNoetherian B] {X : StackOver B} {W : IntegralClosedSubstack X}
      (ν : normalizationDatum X W)
      (S : Scheme.{u}) [IsNormalScheme S] [IsLocallyNoetherian S]
      (qM : (schemeStack S).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      (hgen : ∀ η : genericPoints S,
        StackPoints.ofScheme qM η.val ∈
          Set.range (Classical.choose (points_map_continuous (Y := W.W.toStack)
            ν.birationalOpenMap.left)))
      (Φ₁ Φ₂ : (schemeStack S).toSchPseudofunctor ⟶
        (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor)
      (α₁ : (Φ₁ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
          ν.nu.left ≅ qM)
      (α₂ : (Φ₂ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
          ν.nu.left ≅ qM),
      ∃! η : Φ₁ ≅ Φ₂,
        Bicategory.whiskerRightIso (Bicategory.whiskerRightIso η
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ν.nu.left ≪≫
          α₂ = α₁)
    {T' T : Scheme.{u}} (g : T' ⟶ T)
    {a b : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op T))}
    (e : (U.A.map.app (.mk (op T))).toFunctor.obj a ≅
      (U.A.map.app (.mk (op T))).toFunctor.obj b) :
    ((Cat.Hom.toNatIso (U.ψ.naturality g.op.toLoc)).app a).hom ≫
      (((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map
        g.op.toLoc).toFunctor.map (aux_theta U huniq e).hom) =
    (aux_theta U huniq ((Cat.Hom.toNatIso (U.A.map.naturality g.op.toLoc)).app a ≪≫
      ((U.N.source.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso e) ≪≫
      ((Cat.Hom.toNatIso (U.A.map.naturality g.op.toLoc)).app b).symm)).hom ≫
      ((Cat.Hom.toNatIso (U.ψ.naturality g.op.toLoc)).app b).hom := by
  classical
  let F := (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor
  let FA := (schemeStack U.A.U).toSchPseudofunctor
  let a' := (FA.map g.op.toLoc).toFunctor.obj a
  let b' := (FA.map g.op.toLoc).toFunctor.obj b
  let e' : (U.A.map.app (.mk (op T'))).toFunctor.obj a' ≅
      (U.A.map.app (.mk (op T'))).toFunctor.obj b' :=
    (Cat.Hom.toNatIso (U.A.map.naturality g.op.toLoc)).app a ≪≫
      ((U.N.source.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso e) ≪≫
      ((Cat.Hom.toNatIso (U.A.map.naturality g.op.toLoc)).app b).symm
  let C' := aux_cover_mk U e'
  haveI : Etale C'.πQ := C'.etπQ
  haveI : Surjective C'.πQ := C'.surjπQ
  -- Prove the equality at the `Iso` level by faithfulness along `C'.πQ`.
  suffices hiso :
      ((Cat.Hom.toNatIso (U.ψ.naturality g.op.toLoc)).app a) ≪≫
        ((F.map g.op.toLoc).toFunctor.mapIso (aux_theta U huniq e)) =
      (aux_theta U huniq e') ≪≫
        ((Cat.Hom.toNatIso (U.ψ.naturality g.op.toLoc)).app b) from
    congrArg Iso.hom hiso
  refine aux_iso_faithful_etale_surj (F := (U.ν.sourceWhole.W.toStackOver U.ν.source).X)
    C'.πQ _ _ ?_
  let q : C'.Q ⟶ T := C'.πQ ≫ g
  have hcomp : g.op.toLoc ≫ C'.πQ.op.toLoc = q.op.toLoc := by
    rw [← Quiver.Hom.comp_toLoc, ← op_comp]
  -- Show `C'.pR` is the pullback of `pR` along `g` in `U.R.space`.
  let pR : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} U.R.space).obj (.mk (op T)) :=
    (U.R.bicategoricalEquivalence.inv.app (.mk (op T))).toFunctor.obj ⟨a, b, e⟩
  have hpR_pull :
      CategoryTheory.yonedaEquiv.symm C'.pR.down.as =
        yoneda.map g ≫ CategoryTheory.yonedaEquiv.symm pR.down.as := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    have hnat0 := (CategoryTheory.yonedaEquiv.symm pR.down.as).naturality g.op
    have hnat := CategoryTheory.ConcreteCategory.congr_hom hnat0
      (CategoryTheory.yonedaEquiv (yoneda.map (𝟙 T)))
    simp only [CategoryTheory.types_comp_apply, ← yonedaEquiv_comp,
      CategoryTheory.yoneda.map_id] at hnat
    change (CategoryTheory.yonedaEquiv.symm pR.down.as).app (op T') (g ≫ 𝟙 T) =
      (U.R.space.map g.op) (CategoryTheory.yonedaEquiv
        (CategoryTheory.yonedaEquiv.symm pR.down.as)) at hnat
    rw [Category.comp_id, Equiv.apply_symm_apply] at hnat
    erw [hnat]
    -- Compare the two points of `U.R.space.obj (op T')` via `U.R.equiv (op T')`.
    haveI : (U.R.equiv (op T')).IsEquivalence := U.R.isEquivalence (op T')
    let E := (U.R.equiv (op T')).asEquivalence
    have hobjL : E.functor.obj (ULift.up (Discrete.mk C'.pR.down.as)) ≅
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).map g.op.toLoc).toFunctor.obj
          ⟨a, b, e⟩ := by
      have hp' : ULift.up (Discrete.mk C'.pR.down.as) =
          (U.R.bicategoricalEquivalence.inv.app (.mk (op T'))).toFunctor.obj ⟨a', b', e'⟩ := by
        have h : C'.pR =
            (U.R.bicategoricalEquivalence.inv.app (.mk (op T'))).toFunctor.obj ⟨a', b', e'⟩ :=
          C'.hpR.symm
        rw [← h]
        cases C'.pR with | up d => cases d with | mk x => rfl
      rw [hp']
      have hfib_eq :
          (⟨a', b', e'⟩ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).obj
            (.mk (op T'))) =
          ((TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).map g.op.toLoc).toFunctor.obj
            ⟨a, b, e⟩ := rfl
      rw [← hfib_eq]
      exact (eqToIso (SpaceRep.bicategoricalEquivalence_hom_app_obj U.R (op T') _).symm) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          U.R.bicategoricalEquivalence.counit (.mk (op T')))).app ⟨a', b', e'⟩ ≪≫
        eqToIso (Functor.id_obj _)
    have hobjR : E.functor.obj (ULift.up (Discrete.mk ((U.R.space.map g.op) pR.down.as))) ≅
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).map g.op.toLoc).toFunctor.obj
          ⟨a, b, e⟩ := by
      have hp : ULift.up (Discrete.mk pR.down.as) = pR := by
        cases pR with | up d => cases d with | mk x => rfl
      have hpt : ULift.up (Discrete.mk ((U.R.space.map g.op) pR.down.as)) =
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} U.R.space).map g.op.toLoc).toFunctor.obj
            pR := by
        rw [← hp]; rfl
      rw [hpt]
      have hcounitT : (U.R.bicategoricalEquivalence.hom.app (.mk (op T))).toFunctor.obj pR ≅
          ⟨a, b, e⟩ :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          U.R.bicategoricalEquivalence.counit (.mk (op T)))).app ⟨a, b, e⟩ ≪≫
          eqToIso (Functor.id_obj _)
      exact (eqToIso (SpaceRep.bicategoricalEquivalence_hom_app_obj U.R (op T') _).symm) ≪≫
        (Cat.Hom.toNatIso (U.R.bicategoricalEquivalence.hom.naturality g.op.toLoc)).app pR ≪≫
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).map g.op.toLoc).toFunctor.mapIso
          hcounitT
    have hpre := E.functor.preimage (hobjL ≪≫ hobjR.symm).hom
    exact Discrete.eq_of_hom (show Discrete.mk C'.pR.down.as ⟶
      Discrete.mk ((U.R.space.map g.op) pR.down.as) from hpre)
  have hφ' : yoneda.map C'.φQ ≫ U.π.a =
      yoneda.map q ≫ CategoryTheory.yonedaEquiv.symm pR.down.as := by
    rw [C'.hwa, hpR_pull, ← Category.assoc, ← yoneda.map_comp]
  let mcA : ∀ x : FA.obj (.mk (op T)),
      (FA.map q.op.toLoc).toFunctor.obj x ≅
        (FA.map C'.πQ.op.toLoc).toFunctor.obj ((FA.map g.op.toLoc).toFunctor.obj x) :=
    fun x => (Cat.Hom.toNatIso (FA.mapComp' g.op.toLoc C'.πQ.op.toLoc q.op.toLoc hcomp)).app x
  let mcF : ∀ y : F.obj (.mk (op T)),
      (F.map q.op.toLoc).toFunctor.obj y ≅
        (F.map C'.πQ.op.toLoc).toFunctor.obj ((F.map g.op.toLoc).toFunctor.obj y) :=
    fun y => (Cat.Hom.toNatIso (F.mapComp' g.op.toLoc C'.πQ.op.toLoc q.op.toLoc hcomp)).app y
  let clsA0 : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op C'.Q))).toFunctor.obj
        (aux_ptφ C'.φQ) ≅ (FA.map C'.πQ.op.toLoc).toFunctor.obj a' :=
    eqToIso (congrArg (fun p => ((HodgeAtoms.schemeStackMap U.ρ2).app
        (.mk (op C'.Q))).toFunctor.obj p)
      ((aux_ptφ_def C'.φQ).trans C'.hptR0.symm)) ≪≫ C'.rho2_to_aQ
  let clsB0 : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op C'.Q))).toFunctor.obj
        (aux_ptφ C'.φQ) ≅ (FA.map C'.πQ.op.toLoc).toFunctor.obj b' :=
    eqToIso (congrArg (fun p => ((HodgeAtoms.schemeStackMap U.ρ1).app
        (.mk (op C'.Q))).toFunctor.obj p)
      ((aux_ptφ_def C'.φQ).trans C'.hptR0.symm)) ≪≫ C'.rho1_to_bQ
  have hθq := aux_theta_pullback_any_cover U huniq e q C'.φQ hφ'
    (clsA0 ≪≫ (mcA a).symm) (clsB0 ≪≫ (mcA b).symm)
  have hθ' : (F.map C'.πQ.op.toLoc).toFunctor.mapIso (aux_theta U huniq e') =
      ((Cat.Hom.toNatIso (U.ψ.naturality C'.πQ.op.toLoc)).app a').symm ≪≫
        aux_eta_tr U C'.φQ clsA0 clsB0 ≪≫
        (Cat.Hom.toNatIso (U.ψ.naturality C'.πQ.op.toLoc)).app b' := by
    rw [aux_theta_char U huniq e', aux_cover_eQ_eta_tr U C']
    rfl
  have hnatθ :
      (mcF ((U.ψ.app (.mk (op T))).toFunctor.obj a)).inv ≫
        (F.map q.op.toLoc).toFunctor.map (aux_theta U huniq e).hom =
      (F.map C'.πQ.op.toLoc).toFunctor.map ((F.map g.op.toLoc).toFunctor.map (aux_theta U huniq e).hom) ≫
        (mcF ((U.ψ.app (.mk (op T))).toFunctor.obj b)).inv := by
    have hnat := (F.mapComp' g.op.toLoc C'.πQ.op.toLoc q.op.toLoc hcomp).inv.toNatTrans.naturality
      (aux_theta U huniq e).hom
    simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map,
      CategoryTheory.Functor.comp_obj] at hnat
    exact hnat.symm
  have hψhom : ∀ x : FA.obj (.mk (op T)),
      (F.map C'.πQ.op.toLoc).toFunctor.map
          (((Cat.Hom.toNatIso (U.ψ.naturality g.op.toLoc)).app x).hom) ≫
        (mcF ((U.ψ.app (.mk (op T))).toFunctor.obj x)).inv =
      (((Cat.Hom.toNatIso (U.ψ.naturality C'.πQ.op.toLoc)).app
          ((FA.map g.op.toLoc).toFunctor.obj x)).inv) ≫
        (U.ψ.app (.mk (op C'.Q))).toFunctor.map (mcA x).inv ≫
        (((Cat.Hom.toNatIso (U.ψ.naturality q.op.toLoc)).app x).hom) := by
    intro x
    have hhom := Pseudofunctor.StrongTrans.naturality_comp'_hom_app U.ψ
      g.op.toLoc C'.πQ.op.toLoc q.op.toLoc hcomp x
    simp only [CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv,
      Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, mcA, mcF, FA, F]
    rw [hhom, ← CategoryTheory.Functor.map_comp_assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
    simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_obj,
      CategoryTheory.Functor.map_id, Category.id_comp, Cat.Hom.inv_hom_id_toNatTrans_app_assoc]
  apply Iso.ext
  have hθq_hom := congrArg Iso.hom hθq
  have hθ'_hom := congrArg Iso.hom hθ'
  simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom] at hθq_hom hθ'_hom ⊢
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  rw [← cancel_mono (mcF ((U.ψ.app (.mk (op T))).toFunctor.obj b)).inv]
  simp only [Category.assoc]
  rw [← hnatθ, reassoc_of% (hψhom a), hθq_hom, hθ'_hom, hψhom b]
  simp only [aux_eta_tr_def, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv,
    CategoryTheory.Functor.map_comp, Category.assoc, a', b',
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  simp only [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Cocycle condition for `aux_theta U huniq` on composable pairs of isomorphisms.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
private theorem aux_theta_cocycle {K : Type u} [Field K] (U : AuxUniverseCtx K)
    (huniq : ∀ {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
      [IsLocallyNoetherian B] {X : StackOver B} {W : IntegralClosedSubstack X}
      (ν : normalizationDatum X W)
      (S : Scheme.{u}) [IsNormalScheme S] [IsLocallyNoetherian S]
      (qM : (schemeStack S).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      (hgen : ∀ η : genericPoints S,
        StackPoints.ofScheme qM η.val ∈
          Set.range (Classical.choose (points_map_continuous (Y := W.W.toStack)
            ν.birationalOpenMap.left)))
      (Φ₁ Φ₂ : (schemeStack S).toSchPseudofunctor ⟶
        (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor)
      (α₁ : (Φ₁ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
          ν.nu.left ≅ qM)
      (α₂ : (Φ₂ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
          ν.nu.left ≅ qM),
      ∃! η : Φ₁ ≅ Φ₂,
        Bicategory.whiskerRightIso (Bicategory.whiskerRightIso η
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ν.nu.left ≪≫
          α₂ = α₁)
    {T : Scheme.{u}}
    {a b c : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op T))}
    (e₁ : (U.A.map.app (.mk (op T))).toFunctor.obj a ≅
      (U.A.map.app (.mk (op T))).toFunctor.obj b)
    (e₂ : (U.A.map.app (.mk (op T))).toFunctor.obj b ≅
      (U.A.map.app (.mk (op T))).toFunctor.obj c) :
    aux_theta U huniq (e₁ ≪≫ e₂) = aux_theta U huniq e₁ ≪≫ aux_theta U huniq e₂ := by
  classical
  let F := (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor
  let C₁ := aux_cover_mk U e₁
  let C₂ := aux_cover_mk U e₂
  let C₁₂ := aux_cover_mk U (e₁ ≪≫ e₂)
  haveI : Etale C₁.πQ := C₁.etπQ
  haveI : Surjective C₁.πQ := C₁.surjπQ
  haveI : Etale C₂.πQ := C₂.etπQ
  haveI : Surjective C₂.πQ := C₂.surjπQ
  haveI : Etale C₁₂.πQ := C₁₂.etπQ
  haveI : Surjective C₁₂.πQ := C₁₂.surjπQ
  let P12 := Limits.pullback C₁.πQ C₂.πQ
  let p₁ : P12 ⟶ C₁.Q := Limits.pullback.fst C₁.πQ C₂.πQ
  let p₂ : P12 ⟶ C₂.Q := Limits.pullback.snd C₁.πQ C₂.πQ
  let q12 : P12 ⟶ T := p₁ ≫ C₁.πQ
  haveI : Etale q12 := inferInstance
  haveI : Surjective q12 := (AlgebraicGeometry.Surjective.comp_iff p₁ C₁.πQ).mpr inferInstance
  let W := Limits.pullback q12 C₁₂.πQ
  let r₁ : W ⟶ P12 := Limits.pullback.fst q12 C₁₂.πQ
  let r₂ : W ⟶ C₁₂.Q := Limits.pullback.snd q12 C₁₂.πQ
  let q : W ⟶ T := r₁ ≫ q12
  haveI : Etale q := inferInstance
  haveI : Surjective q := (AlgebraicGeometry.Surjective.comp_iff r₁ q12).mpr inferInstance
  let w₁ : W ⟶ C₁.Q := r₁ ≫ p₁
  let w₂ : W ⟶ C₂.Q := r₁ ≫ p₂
  let w₁₂ : W ⟶ C₁₂.Q := r₂
  have hq1 : w₁ ≫ C₁.πQ = q := by simp only [w₁, q, q12, Category.assoc]
  have hq2 : w₂ ≫ C₂.πQ = q := by
    simp only [w₂, q, q12, p₁, p₂, Category.assoc, Limits.pullback.condition]
  have hq12 : w₁₂ ≫ C₁₂.πQ = q := Limits.pullback.condition.symm
  refine aux_iso_faithful_etale_surj (F := (U.ν.sourceWhole.W.toStackOver U.ν.source).X) q _ _ ?_
  -- Reduce each `F(q)(θ eᵢ)` via `aux_theta_char` and `aux_cover_eQ_pullback`.
  have hpull_theta : ∀ {x y : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (U.A.map.app (.mk (op T))).toFunctor.obj x ≅
        (U.A.map.app (.mk (op T))).toFunctor.obj y)
      (w : W ⟶ (aux_cover_mk U e).Q) (hw : w ≫ (aux_cover_mk U e).πQ = q),
      ∃ (clsX : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op W))).toFunctor.obj
            (aux_ptφ (w ≫ (aux_cover_mk U e).φQ)) ≅
            ((schemeStack U.A.U).toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
        (clsY : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op W))).toFunctor.obj
            (aux_ptφ (w ≫ (aux_cover_mk U e).φQ)) ≅
            ((schemeStack U.A.U).toSchPseudofunctor.map q.op.toLoc).toFunctor.obj y),
        (F.map q.op.toLoc).toFunctor.mapIso (aux_theta U huniq e) =
          ((Cat.Hom.toNatIso (U.ψ.naturality q.op.toLoc)).app x).symm ≪≫
            aux_eta_tr U (w ≫ (aux_cover_mk U e).φQ) clsX clsY ≪≫
            (Cat.Hom.toNatIso (U.ψ.naturality q.op.toLoc)).app y := by
    intro x y e w hw
    obtain ⟨clsX, clsY, hcov⟩ := aux_cover_eQ_pullback U (aux_cover_mk U e) w q hw
    refine ⟨clsX, clsY, ?_⟩
    have hcomp : (aux_cover_mk U e).πQ.op.toLoc ≫ w.op.toLoc = q.op.toLoc := by
      rw [← Quiver.Hom.comp_toLoc, ← op_comp, hw]
    have hcov' :
        ((Cat.Hom.toNatIso (F.mapComp' (aux_cover_mk U e).πQ.op.toLoc w.op.toLoc q.op.toLoc hcomp)).app
            ((U.ψ.app (.mk (op T))).toFunctor.obj x)) ≪≫
          ((F.map w.op.toLoc).toFunctor.mapIso (aux_cover_mk U e).eQ) ≪≫
          ((Cat.Hom.toNatIso (F.mapComp' (aux_cover_mk U e).πQ.op.toLoc w.op.toLoc q.op.toLoc hcomp)).app
            ((U.ψ.app (.mk (op T))).toFunctor.obj y)).symm =
        ((Cat.Hom.toNatIso (U.ψ.naturality q.op.toLoc)).app x).symm ≪≫
          aux_eta_tr U (w ≫ (aux_cover_mk U e).φQ) clsX clsY ≪≫
          (Cat.Hom.toNatIso (U.ψ.naturality q.op.toLoc)).app y := hcov
    rw [← hcov', ← aux_theta_char U huniq e]
    apply Iso.ext
    have hnat := (F.mapComp' (aux_cover_mk U e).πQ.op.toLoc w.op.toLoc q.op.toLoc hcomp).hom.toNatTrans.naturality
      (aux_theta U huniq e).hom
    simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map,
      CategoryTheory.Functor.comp_obj] at hnat
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
      CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv,
      Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv]
    rw [← Category.assoc, ← hnat, Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app,
      Category.comp_id]
  obtain ⟨clsA1, clsB1, h1⟩ := hpull_theta e₁ w₁ hq1
  obtain ⟨clsA2, clsB2, h2⟩ := hpull_theta e₂ w₂ hq2
  obtain ⟨clsA12, clsB12, h12⟩ := hpull_theta (e₁ ≪≫ e₂) w₁₂ hq12
  let φ₁ : W ⟶ U.π.U := w₁ ≫ C₁.φQ
  let φ₂ : W ⟶ U.π.U := w₂ ≫ C₂.φQ
  let φ₁₂ : W ⟶ U.π.U := w₁₂ ≫ C₁₂.φQ
  have hb : φ₁ ≫ U.ρ1 = φ₂ ≫ U.ρ2 := by
    calc φ₁ ≫ U.ρ1 = w₁ ≫ (C₁.φQ ≫ U.ρ1) := by rw [Category.assoc]
      _ = w₁ ≫ (C₁.πQ ≫ C₁.fB) := by rw [C₁.hφρ1]
      _ = q ≫ C₁.fB := by rw [← Category.assoc, hq1]
      _ = q ≫ C₂.fA := rfl
      _ = w₂ ≫ (C₂.πQ ≫ C₂.fA) := by rw [← Category.assoc, hq2]
      _ = w₂ ≫ (C₂.φQ ≫ U.ρ2) := by rw [C₂.hφρ2]
      _ = φ₂ ≫ U.ρ2 := by rw [← Category.assoc]
  have ha : φ₁₂ ≫ U.ρ2 = φ₁ ≫ U.ρ2 := by
    calc φ₁₂ ≫ U.ρ2 = w₁₂ ≫ (C₁₂.φQ ≫ U.ρ2) := by rw [Category.assoc]
      _ = w₁₂ ≫ (C₁₂.πQ ≫ C₁₂.fA) := by rw [C₁₂.hφρ2]
      _ = q ≫ C₁₂.fA := by rw [← Category.assoc, hq12]
      _ = q ≫ C₁.fA := rfl
      _ = w₁ ≫ (C₁.πQ ≫ C₁.fA) := by rw [← Category.assoc, hq1]
      _ = w₁ ≫ (C₁.φQ ≫ U.ρ2) := by rw [C₁.hφρ2]
      _ = φ₁ ≫ U.ρ2 := by rw [← Category.assoc]
  have hc : φ₁₂ ≫ U.ρ1 = φ₂ ≫ U.ρ1 := by
    calc φ₁₂ ≫ U.ρ1 = w₁₂ ≫ (C₁₂.φQ ≫ U.ρ1) := by rw [Category.assoc]
      _ = w₁₂ ≫ (C₁₂.πQ ≫ C₁₂.fB) := by rw [C₁₂.hφρ1]
      _ = q ≫ C₁₂.fB := by rw [← Category.assoc, hq12]
      _ = q ≫ C₂.fB := rfl
      _ = w₂ ≫ (C₂.πQ ≫ C₂.fB) := by rw [← Category.assoc, hq2]
      _ = w₂ ≫ (C₂.φQ ≫ U.ρ1) := by rw [C₂.hφρ1]
      _ = φ₂ ≫ U.ρ1 := by rw [← Category.assoc]
  -- Check the classifying-map composition equation `hiso` via `U.R.equiv (op W)`.
  have hiso : yoneda.map φ₁₂ ≫ U.π.a =
      yoneda.map (Limits.pullback.lift φ₁ φ₂ hb) ≫ aux_gC U := by
    let P := Limits.pullback U.ρ1 U.ρ2
    let ξ : W ⟶ P := Limits.pullback.lift φ₁ φ₂ hb
    let π1pt : U.R.space.obj (op P) :=
      CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a)
    let π2pt : U.R.space.obj (op P) :=
      CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a)
    have hobj1 : (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op P))
          (U.R.objOf π1pt).snd =
        Limits.pullback.fst U.ρ1 U.ρ2 ≫ U.ρ1 := by
      rw [← SpaceRep.toBase_app]
      calc (U.R.toBase.app (op P)) π1pt
          = CategoryTheory.yonedaEquiv
              (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a ≫ U.R.toBase) := by
            show (U.R.toBase.app (op P))
                (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a)) =
              (U.R.toBase.app (op P))
                ((U.π.a.app (op P))
                  (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2))))
            simp only [← yonedaEquiv_comp]
        _ = CategoryTheory.yonedaEquiv
              (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2 ≫ U.ρ1)) := by
            rw [← U.hρ1map, ← yoneda.map_comp]
        _ = Limits.pullback.fst U.ρ1 U.ρ2 ≫ U.ρ1 := by rw [yonedaEquiv_yoneda_map]
    have hobj2 : (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op P))
          (U.R.objOf π2pt).fst =
        Limits.pullback.snd U.ρ1 U.ρ2 ≫ U.ρ2 := by
      erw [← SpaceRep.toSource_app]
      calc (U.R.toSource.app (op P)) π2pt
          = CategoryTheory.yonedaEquiv
              (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a ≫ U.R.toSource) := by
            show (U.R.toSource.app (op P))
                (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a)) =
              (U.R.toSource.app (op P))
                ((U.π.a.app (op P))
                  (CategoryTheory.yonedaEquiv (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2))))
            simp only [← yonedaEquiv_comp]
        _ = CategoryTheory.yonedaEquiv
              (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2 ≫ U.ρ2)) := by
            rw [← U.hρ2map, ← yoneda.map_comp]
        _ = Limits.pullback.snd U.ρ1 U.ρ2 ≫ U.ρ2 := by rw [yonedaEquiv_yoneda_map]
    have hobjEq : (U.R.objOf π1pt).snd = (U.R.objOf π2pt).fst :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op P)).injective
        (by rw [hobj1, hobj2, Limits.pullback.condition])
    set fibC : (TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).obj (.mk (op P)) :=
      ⟨(U.R.objOf π1pt).fst, (U.R.objOf π2pt).snd,
        (U.R.objOf π1pt).iso ≪≫
          (U.A.map.app (.mk (op P))).toFunctor.mapIso (eqToIso hobjEq) ≪≫
            (U.R.objOf π2pt).iso⟩
    have hgCpt : CategoryTheory.yonedaEquiv (aux_gC U) =
        (((U.R.bicategoricalEquivalence.inv.app (.mk (op P))).toFunctor.obj fibC).down.as) :=
      aux_gC_yonedaEquiv U hobjEq
    have hpull_map : ∀ {S : Scheme.{u}} (u : W ⟶ S) (f : yoneda.obj S ⟶ U.R.space),
        CategoryTheory.yonedaEquiv (yoneda.map u ≫ f) =
          (U.R.space.map u.op) (CategoryTheory.yonedaEquiv f) := by
      intro S u f
      rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
      have hnat0 := f.naturality u.op
      have hnat := CategoryTheory.ConcreteCategory.congr_hom hnat0
        (CategoryTheory.yonedaEquiv (yoneda.map (𝟙 S)))
      simp only [CategoryTheory.types_comp_apply, ← yonedaEquiv_comp,
        CategoryTheory.yoneda.map_id] at hnat
      change f.app (op W) (u ≫ 𝟙 S) = _ at hnat
      rw [Category.comp_id] at hnat
      exact hnat
    apply yonedaEquiv.injective
    haveI : (U.R.equiv (op W)).IsEquivalence := U.R.isEquivalence (op W)
    let E := (U.R.equiv (op W)).asEquivalence
    let mξ := ((TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).map ξ.op.toLoc).toFunctor
    let mq := ((TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).map q.op.toLoc).toFunctor
    -- Build isomorphisms relating `E.functor` of the points to `mq` and `mξ`.
    have hnat_u : ∀ {S : Scheme.{u}} (u : W ⟶ S) (f : yoneda.obj S ⟶ U.R.space)
        (x : U.R.space.obj (op W)) (hx : x = CategoryTheory.yonedaEquiv (yoneda.map u ≫ f)),
        E.functor.obj (ULift.up (Discrete.mk x)) ≅
          ((TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).map u.op.toLoc).toFunctor.obj
            ((U.R.bicategoricalEquivalence.hom.app (.mk (op S))).toFunctor.obj
              (ULift.up (Discrete.mk (CategoryTheory.yonedaEquiv f)))) := by
      intro S u f x hx
      have hpt : ULift.up (Discrete.mk x) =
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} U.R.space).map u.op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk (CategoryTheory.yonedaEquiv f))) := by
        rw [hx, hpull_map u f]; rfl
      rw [hpt]
      exact (eqToIso (SpaceRep.bicategoricalEquivalence_hom_app_obj U.R (op W) _).symm) ≪≫
        (Cat.Hom.toNatIso (U.R.bicategoricalEquivalence.hom.naturality u.op.toLoc)).app
          (ULift.up (Discrete.mk (CategoryTheory.yonedaEquiv f)))
    have hcov_iso : ∀ {x y : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op T))}
        (e : (U.A.map.app (.mk (op T))).toFunctor.obj x ≅
          (U.A.map.app (.mk (op T))).toFunctor.obj y)
        (w : W ⟶ (aux_cover_mk U e).Q) (hw : w ≫ (aux_cover_mk U e).πQ = q),
        E.functor.obj (ULift.up (Discrete.mk
          (CategoryTheory.yonedaEquiv (yoneda.map (w ≫ (aux_cover_mk U e).φQ) ≫ U.π.a)))) ≅
          mq.obj ⟨x, y, e⟩ := by
      intro x y e w hw
      let C := aux_cover_mk U e
      have hmap : yoneda.map (w ≫ C.φQ) ≫ U.π.a =
          yoneda.map q ≫ CategoryTheory.yonedaEquiv.symm C.pR.down.as := by
        rw [yoneda.map_comp, Category.assoc, C.hwa, ← Category.assoc, ← yoneda.map_comp, hw]
        rfl
      have hc : (U.R.bicategoricalEquivalence.hom.app (.mk (op T))).toFunctor.obj
            (ULift.up (Discrete.mk (CategoryTheory.yonedaEquiv
              (CategoryTheory.yonedaEquiv.symm C.pR.down.as)))) ≅ ⟨x, y, e⟩ := by
        rw [Equiv.apply_symm_apply]
        have hp' : ULift.up (Discrete.mk C.pR.down.as) =
            (U.R.bicategoricalEquivalence.inv.app (.mk (op T))).toFunctor.obj ⟨x, y, e⟩ := by
          have h : C.pR =
              (U.R.bicategoricalEquivalence.inv.app (.mk (op T))).toFunctor.obj ⟨x, y, e⟩ :=
            C.hpR.symm
          rw [← h]
          cases C.pR with | up d => cases d with | mk v => rfl
        rw [hp']
        exact (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          U.R.bicategoricalEquivalence.counit (.mk (op T)))).app ⟨x, y, e⟩ ≪≫
          eqToIso (Functor.id_obj _)
      exact hnat_u q (CategoryTheory.yonedaEquiv.symm C.pR.down.as) _ (by rw [hmap]) ≪≫
        mq.mapIso hc
    -- Relate `mξ.obj (R.objOf π1pt)` to `mq.obj ⟨a, b, e₁⟩`, and `mξ.obj (R.objOf π2pt)` to `mq.obj ⟨b, c, e₂⟩`.
    have hz1_obj : (U.R.bicategoricalEquivalence.hom.app (.mk (op P))).toFunctor.obj
          (ULift.up (Discrete.mk π1pt)) = U.R.objOf π1pt := by
      rw [SpaceRep.bicategoricalEquivalence_hom_app_obj, SpaceRep.objOf_eq]
    have hz2_obj : (U.R.bicategoricalEquivalence.hom.app (.mk (op P))).toFunctor.obj
          (ULift.up (Discrete.mk π2pt)) = U.R.objOf π2pt := by
      rw [SpaceRep.bicategoricalEquivalence_hom_app_obj, SpaceRep.objOf_eq]
    have hξ1 : yoneda.map φ₁ ≫ U.π.a =
        yoneda.map ξ ≫ (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a) := by
      rw [← Category.assoc, ← yoneda.map_comp, Limits.pullback.lift_fst]
    have hξ2 : yoneda.map φ₂ ≫ U.π.a =
        yoneda.map ξ ≫ (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a) := by
      rw [← Category.assoc, ← yoneda.map_comp, Limits.pullback.lift_snd]
    let e_z1 : mξ.obj (U.R.objOf π1pt) ≅ mq.obj ⟨a, b, e₁⟩ :=
      (hnat_u ξ (yoneda.map (Limits.pullback.fst U.ρ1 U.ρ2) ≫ U.π.a) _ (by rw [hξ1]) ≪≫
        mξ.mapIso (eqToIso hz1_obj)).symm ≪≫ hcov_iso e₁ w₁ hq1
    let e_z2 : mξ.obj (U.R.objOf π2pt) ≅ mq.obj ⟨b, c, e₂⟩ :=
      (hnat_u ξ (yoneda.map (Limits.pullback.snd U.ρ1 U.ρ2) ≫ U.π.a) _ (by rw [hξ2]) ≪≫
        mξ.mapIso (eqToIso hz2_obj)).symm ≪≫ hcov_iso e₂ w₂ hq2
    -- Build an explicit isomorphism `mξ.obj fibC ≅ mq.obj ⟨a, c, e₁ ≪≫ e₂⟩`.
    have hfibC_iso : (mξ.obj fibC).iso.hom =
        (mξ.obj (U.R.objOf π1pt)).iso.hom ≫
          (U.A.map.app (.mk (op W))).toFunctor.map
            (((schemeStack U.A.U).toSchPseudofunctor.map ξ.op.toLoc).toFunctor.map (eqToHom hobjEq)) ≫
          (mξ.obj (U.R.objOf π2pt)).iso.hom := by
      have hnatA := (U.A.map.naturality ξ.op.toLoc).hom.toNatTrans.naturality (eqToHom hobjEq)
      simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map,
        CategoryTheory.Functor.comp_obj] at hnatA
      have hnatA' :
          (U.A.map.naturality ξ.op.toLoc).inv.toNatTrans.app (U.R.objOf π1pt).snd ≫
            (U.A.map.app (.mk (op W))).toFunctor.map
              (((schemeStack U.A.U).toSchPseudofunctor.map ξ.op.toLoc).toFunctor.map (eqToHom hobjEq)) ≫
            (U.A.map.naturality ξ.op.toLoc).hom.toNatTrans.app (U.R.objOf π2pt).fst =
          (U.N.source.X.toSchPseudofunctor.map ξ.op.toLoc).toFunctor.map
            ((U.A.map.app (.mk (op P))).toFunctor.map (eqToHom hobjEq)) := by
        rw [hnatA]
        simp only [← Category.assoc]
        rw [Cat.Hom.inv_hom_id_toNatTrans_app, Category.id_comp]
      change (TauCeti.Stack.twoFiberProduct.mapIso U.A.map U.A.map ξ.op fibC).hom =
        (TauCeti.Stack.twoFiberProduct.mapIso U.A.map U.A.map ξ.op (U.R.objOf π1pt)).hom ≫
          (U.A.map.app (.mk (op W))).toFunctor.map
            (((schemeStack U.A.U).toSchPseudofunctor.map ξ.op.toLoc).toFunctor.map (eqToHom hobjEq)) ≫
          (TauCeti.Stack.twoFiberProduct.mapIso U.A.map U.A.map ξ.op (U.R.objOf π2pt)).hom
      simp only [TauCeti.Stack.twoFiberProduct.mapIso_hom, fibC, Iso.trans_hom,
        CategoryTheory.Functor.mapIso_hom, eqToIso.hom, CategoryTheory.Functor.map_comp, Category.assoc]
      rw [← hnatA']
      simp only [Category.assoc]
    have hmq12_iso : (mq.obj ⟨a, c, e₁ ≪≫ e₂⟩).iso.hom =
        (mq.obj ⟨a, b, e₁⟩).iso.hom ≫ (mq.obj ⟨b, c, e₂⟩).iso.hom := by
      change (TauCeti.Stack.twoFiberProduct.mapIso U.A.map U.A.map q.op ⟨a, c, e₁ ≪≫ e₂⟩).hom =
        (TauCeti.Stack.twoFiberProduct.mapIso U.A.map U.A.map q.op ⟨a, b, e₁⟩).hom ≫
          (TauCeti.Stack.twoFiberProduct.mapIso U.A.map U.A.map q.op ⟨b, c, e₂⟩).hom
      simp only [TauCeti.Stack.twoFiberProduct.mapIso_hom, Iso.trans_hom,
        CategoryTheory.Functor.map_comp, Category.assoc]
      rw [Cat.Hom.inv_hom_id_toNatTrans_app_assoc]
    have : CategoryTheory.IsDiscrete
        ((schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op W))) := by
      rw [schemeStack]
      infer_instance
    let hfib_to_mq : mξ.obj fibC ⟶ mq.obj ⟨a, c, e₁ ≪≫ e₂⟩ :=
      { fst := e_z1.hom.fst
        snd := e_z2.hom.snd
        w := by
          rw [hmq12_iso, hfibC_iso]
          have hw1 := e_z1.hom.w
          have hw2 := e_z2.hom.w
          have hmid :
              (U.A.map.app (.mk (op W))).toFunctor.map e_z1.hom.snd =
                (U.A.map.app (.mk (op W))).toFunctor.map
                  (((schemeStack U.A.U).toSchPseudofunctor.map ξ.op.toLoc).toFunctor.map
                    (eqToHom hobjEq)) ≫
                (U.A.map.app (.mk (op W))).toFunctor.map e_z2.hom.fst := by
            rw [← CategoryTheory.Functor.map_comp]
            exact congrArg ((U.A.map.app (.mk (op W))).toFunctor.map) (Subsingleton.elim _ _)
          have hcalc : (U.A.map.app (.mk (op W))).toFunctor.map e_z1.hom.fst ≫
                (mq.obj ⟨a, b, e₁⟩).iso.hom ≫ (mq.obj ⟨b, c, e₂⟩).iso.hom =
              (mξ.obj (U.R.objOf π1pt)).iso.hom ≫
                (U.A.map.app (.mk (op W))).toFunctor.map
                  (((schemeStack U.A.U).toSchPseudofunctor.map ξ.op.toLoc).toFunctor.map
                    (eqToHom hobjEq)) ≫
                (mξ.obj (U.R.objOf π2pt)).iso.hom ≫
                (U.A.map.app (.mk (op W))).toFunctor.map e_z2.hom.snd := by
            calc (U.A.map.app (.mk (op W))).toFunctor.map e_z1.hom.fst ≫
                  (mq.obj ⟨a, b, e₁⟩).iso.hom ≫ (mq.obj ⟨b, c, e₂⟩).iso.hom
                = ((U.A.map.app (.mk (op W))).toFunctor.map e_z1.hom.fst ≫
                    (mq.obj ⟨a, b, e₁⟩).iso.hom) ≫ (mq.obj ⟨b, c, e₂⟩).iso.hom := by
                  rw [Category.assoc]
              _ = ((mξ.obj (U.R.objOf π1pt)).iso.hom ≫
                    (U.A.map.app (.mk (op W))).toFunctor.map e_z1.hom.snd) ≫
                    (mq.obj ⟨b, c, e₂⟩).iso.hom := by
                  rw [hw1]
              _ = (mξ.obj (U.R.objOf π1pt)).iso.hom ≫
                    (U.A.map.app (.mk (op W))).toFunctor.map
                      (((schemeStack U.A.U).toSchPseudofunctor.map ξ.op.toLoc).toFunctor.map
                        (eqToHom hobjEq)) ≫
                    ((U.A.map.app (.mk (op W))).toFunctor.map e_z2.hom.fst ≫
                      (mq.obj ⟨b, c, e₂⟩).iso.hom) := by
                  rw [hmid]; simp only [Category.assoc]
              _ = (mξ.obj (U.R.objOf π1pt)).iso.hom ≫
                    (U.A.map.app (.mk (op W))).toFunctor.map
                      (((schemeStack U.A.U).toSchPseudofunctor.map ξ.op.toLoc).toFunctor.map
                        (eqToHom hobjEq)) ≫
                    (mξ.obj (U.R.objOf π2pt)).iso.hom ≫
                    (U.A.map.app (.mk (op W))).toFunctor.map e_z2.hom.snd := by
                  rw [hw2]
          exact hcalc.trans (by simp only [Category.assoc]) }
    have hcounitP : (U.R.bicategoricalEquivalence.hom.app (.mk (op P))).toFunctor.obj
          (ULift.up (Discrete.mk (CategoryTheory.yonedaEquiv (aux_gC U)))) ≅ fibC := by
      rw [hgCpt]
      have hpP' : ULift.up (Discrete.mk
          (((U.R.bicategoricalEquivalence.inv.app (.mk (op P))).toFunctor.obj fibC).down.as)) =
          ((U.R.bicategoricalEquivalence.inv.app (.mk (op P))).toFunctor.obj fibC) := by
        cases ((U.R.bicategoricalEquivalence.inv.app (.mk (op P))).toFunctor.obj fibC) with
        | up d => cases d with | mk x => rfl
      rw [hpP']
      exact (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        U.R.bicategoricalEquivalence.counit (.mk (op P)))).app fibC ≪≫
        eqToIso (Functor.id_obj fibC)
    let hL_to_mq := hcov_iso (e₁ ≪≫ e₂) w₁₂ hq12
    let hR_to_fib := hnat_u ξ (aux_gC U) _ rfl ≪≫ mξ.mapIso hcounitP
    have hpre := E.functor.preimage (hR_to_fib.hom ≫ hfib_to_mq ≫ hL_to_mq.inv)
    exact (Discrete.eq_of_hom (show Discrete.mk (CategoryTheory.yonedaEquiv (yoneda.map ξ ≫ aux_gC U)) ⟶
      Discrete.mk (CategoryTheory.yonedaEquiv (yoneda.map (w₁₂ ≫ (aux_cover_mk U (e₁ ≪≫ e₂)).φQ) ≫ U.π.a))
      from hpre)).symm
  have hmult := aux_eta_tr_multiplicative_aux U huniq φ₁ φ₂ φ₁₂ hb ha hc hiso
    clsA1 clsB1 clsA2 clsB2 clsA12 clsB12
  rw [CategoryTheory.Functor.mapIso_trans, h1, h2, h12, hmult]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On an auxiliary cover context `C`, the transported universal `β` fibre at `aux_ptφ C.φQ`
equals the pullback of `C.e` along `C.πQ` conjugated by the naturality of `U.A.map`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
private theorem aux_cover_beta_pull {K : Type u} [Field K] (U : AuxUniverseCtx K)
    (C : AuxCoverCtx U) :
    (((U.A.map.app (.mk (op C.Q))).toFunctor.mapIso
          (eqToIso (congrArg (fun p => ((HodgeAtoms.schemeStackMap U.ρ2).app
              (.mk (op C.Q))).toFunctor.obj p)
            ((aux_ptφ_def C.φQ).trans C.hptR0.symm)) ≪≫ C.rho2_to_aQ)).symm ≪≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.β (.mk (op C.Q)))).app
          (aux_ptφ C.φQ)) ≪≫
        ((U.A.map.app (.mk (op C.Q))).toFunctor.mapIso
          (eqToIso (congrArg (fun p => ((HodgeAtoms.schemeStackMap U.ρ1).app
              (.mk (op C.Q))).toFunctor.obj p)
            ((aux_ptφ_def C.φQ).trans C.hptR0.symm)) ≪≫ C.rho1_to_bQ))) =
      ((Cat.Hom.toNatIso (U.A.map.naturality C.πQ.op.toLoc)).app C.a) ≪≫
        ((U.N.source.X.toSchPseudofunctor.map C.πQ.op.toLoc).toFunctor.mapIso C.e) ≪≫
        ((Cat.Hom.toNatIso (U.A.map.naturality C.πQ.op.toLoc)).app C.b).symm := by
  classical
  let FA := (schemeStack U.A.U).toSchPseudofunctor
  let aQ := (FA.map C.πQ.op.toLoc).toFunctor.obj C.a
  let bQ := (FA.map C.πQ.op.toLoc).toFunctor.obj C.b
  let clsA : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op C.Q))).toFunctor.obj
        (aux_ptφ C.φQ) ≅ aQ :=
    eqToIso (congrArg (fun p => ((HodgeAtoms.schemeStackMap U.ρ2).app
        (.mk (op C.Q))).toFunctor.obj p)
      ((aux_ptφ_def C.φQ).trans C.hptR0.symm)) ≪≫ C.rho2_to_aQ
  let clsB : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op C.Q))).toFunctor.obj
        (aux_ptφ C.φQ) ≅ bQ :=
    eqToIso (congrArg (fun p => ((HodgeAtoms.schemeStackMap U.ρ1).app
        (.mk (op C.Q))).toFunctor.obj p)
      ((aux_ptφ_def C.φQ).trans C.hptR0.symm)) ≪≫ C.rho1_to_bQ
  have hm_eval : (U.m.app (.mk (op C.Q))).toFunctor.obj (aux_ptφ C.φQ) =
      (U.R.bicategoricalEquivalence.hom.app (.mk (op C.Q))).toFunctor.obj
        (ULift.up (Discrete.mk (CategoryTheory.yonedaEquiv (yoneda.map C.φQ ≫ U.π.a)))) := by
    have hpt : aux_ptφ C.φQ =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.π.U) (op C.Q)).symm C.φQ := by
      simp only [aux_ptφ_def]
      simpa using (schemeStackMap_app_obj_point C.φQ (ψ := 𝟙 C.Q) (b := op C.Q)).trans
        (by rw [Category.id_comp])
    have hspace :
        ((HodgeAtoms.Stack.ofPresheafHom U.π.a).app (.mk (op C.Q))).toFunctor.obj
          (aux_ptφ C.φQ) =
          (Pseudofunctor.ofPresheaf.objEquiv (P := U.R.space) (op C.Q)).symm
            (CategoryTheory.yonedaEquiv (yoneda.map C.φQ ≫ U.π.a)) := by
      refine (Equiv.eq_symm_apply _).mpr ?_
      rw [hpt, Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj,
        Equiv.apply_symm_apply, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    rw [U.hm]
    exact congrArg _ hspace
  have hpull_pR : CategoryTheory.yonedaEquiv (yoneda.map C.φQ ≫ U.π.a) =
      (U.R.space.map C.πQ.op) C.pR.down.as := by
    rw [C.hwa, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    have hnat0 := (CategoryTheory.yonedaEquiv.symm C.pR.down.as).naturality C.πQ.op
    have hnat := CategoryTheory.ConcreteCategory.congr_hom hnat0
      (CategoryTheory.yonedaEquiv (yoneda.map (𝟙 C.T)))
    simp only [CategoryTheory.types_comp_apply, CategoryTheory.yoneda.map_id] at hnat
    change (CategoryTheory.yonedaEquiv.symm C.pR.down.as).app (op C.Q) (C.πQ ≫ 𝟙 C.T) =
      (U.R.space.map C.πQ.op) (CategoryTheory.yonedaEquiv
        (CategoryTheory.yonedaEquiv.symm C.pR.down.as)) at hnat
    rw [Category.comp_id, Equiv.apply_symm_apply] at hnat
    exact hnat
  have heqPt : ULift.up (Discrete.mk (CategoryTheory.yonedaEquiv (yoneda.map C.φQ ≫ U.π.a))) =
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} U.R.space).map C.πQ.op.toLoc).toFunctor.obj
        C.pR := by
    rw [hpull_pR]
    cases C.pR with | up d => cases d with | mk x => rfl
  have hcounit : (U.R.bicategoricalEquivalence.hom.app (.mk (op C.T))).toFunctor.obj C.pR ≅
      ⟨C.a, C.b, C.e⟩ := by
    rw [← C.hpR]
    exact (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      U.R.bicategoricalEquivalence.counit (.mk (op C.T)))).app ⟨C.a, C.b, C.e⟩ ≪≫
      eqToIso (Functor.id_obj _)
  let hiso : (U.m.app (.mk (op C.Q))).toFunctor.obj (aux_ptφ C.φQ) ≅
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).map C.πQ.op.toLoc).toFunctor.obj
        ⟨C.a, C.b, C.e⟩ :=
    eqToIso (hm_eval.trans (congrArg
      ((U.R.bicategoricalEquivalence.hom.app (.mk (op C.Q))).toFunctor.obj) heqPt)) ≪≫
      (Cat.Hom.toNatIso (U.R.bicategoricalEquivalence.hom.naturality C.πQ.op.toLoc)).app C.pR ≪≫
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).map C.πQ.op.toLoc).toFunctor.mapIso
        hcounit
  have hcomp_snd : hiso.hom.snd ≫ hiso.inv.snd = 𝟙 _ :=
    congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd hiso.hom_inv_id
  have hm_iso : ((U.m.app (.mk (op C.Q))).toFunctor.obj (aux_ptφ C.φQ)).iso.hom =
      (U.A.map.app (.mk (op C.Q))).toFunctor.map hiso.hom.fst ≫
        (((TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map).map C.πQ.op.toLoc).toFunctor.obj
          ⟨C.a, C.b, C.e⟩).iso.hom ≫
        (U.A.map.app (.mk (op C.Q))).toFunctor.map hiso.inv.snd := by
    calc ((U.m.app (.mk (op C.Q))).toFunctor.obj (aux_ptφ C.φQ)).iso.hom
        = _ ≫ (U.A.map.app (.mk (op C.Q))).toFunctor.map (𝟙 _) := by
          rw [CategoryTheory.Functor.map_id, Category.comp_id]
      _ = _ ≫ (U.A.map.app (.mk (op C.Q))).toFunctor.map (hiso.hom.snd ≫ hiso.inv.snd) := by
          rw [hcomp_snd]
      _ = (_ ≫ (U.A.map.app (.mk (op C.Q))).toFunctor.map hiso.hom.snd) ≫
            (U.A.map.app (.mk (op C.Q))).toFunctor.map hiso.inv.snd := by
          rw [CategoryTheory.Functor.map_comp, Category.assoc]
      _ = ((U.A.map.app (.mk (op C.Q))).toFunctor.map hiso.hom.fst ≫ _) ≫
            (U.A.map.app (.mk (op C.Q))).toFunctor.map hiso.inv.snd := by
          rw [← hiso.hom.w]
      _ = _ := by rw [Category.assoc]
  have hβ_simp : ((U.β.hom.as.app (.mk (op C.Q))).toNatTrans.app (aux_ptφ C.φQ)) =
      (U.A.map.app (.mk (op C.Q))).toFunctor.map
          ((U.e1.inv.as.app (.mk (op C.Q))).toNatTrans.app (aux_ptφ C.φQ)) ≫
        ((U.m.app (.mk (op C.Q))).toFunctor.obj (aux_ptφ C.φQ)).iso.hom ≫
        (U.A.map.app (.mk (op C.Q))).toFunctor.map
          ((U.e2.hom.as.app (.mk (op C.Q))).toNatTrans.app (aux_ptφ C.φQ)) := by
    rw [aux_beta_fibre_hom U C.φQ]
    erw [show eqToHom (aux_fstObj_comp_eq U C.φQ) = 𝟙 _ from rfl, Category.id_comp]
    erw [show eqToHom (Eq.refl _ : (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} U.A.map U.A.map) ≫ U.A.map).app (.mk (op C.Q))).toFunctor.obj ((U.m.app (.mk (op C.Q))).toFunctor.obj (aux_ptφ C.φQ)) = _) = 𝟙 _ from rfl, Category.id_comp]
    rfl
  have : CategoryTheory.IsDiscrete
      ((schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op C.Q))) := by
    rw [schemeStack_toSchPseudofunctor]
    infer_instance
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
    CategoryTheory.Functor.mapIso_inv, CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv,
    Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom]
  rw [hβ_simp, hm_iso]
  have hL : (U.A.map.app (.mk (op C.Q))).toFunctor.map clsA.inv ≫
        (U.A.map.app (.mk (op C.Q))).toFunctor.map
          ((U.e1.inv.as.app (.mk (op C.Q))).toNatTrans.app (aux_ptφ C.φQ)) ≫
        (U.A.map.app (.mk (op C.Q))).toFunctor.map hiso.hom.fst = 𝟙 _ := by
    simp only [← CategoryTheory.Functor.map_comp]
    exact (congrArg ((U.A.map.app (.mk (op C.Q))).toFunctor.map)
      (Subsingleton.elim _ (𝟙 aQ))).trans (CategoryTheory.Functor.map_id _ _)
  have hR : (U.A.map.app (.mk (op C.Q))).toFunctor.map hiso.inv.snd ≫
        (U.A.map.app (.mk (op C.Q))).toFunctor.map
          ((U.e2.hom.as.app (.mk (op C.Q))).toNatTrans.app (aux_ptφ C.φQ)) ≫
        (U.A.map.app (.mk (op C.Q))).toFunctor.map clsB.hom = 𝟙 _ := by
    simp only [← CategoryTheory.Functor.map_comp]
    exact (congrArg ((U.A.map.app (.mk (op C.Q))).toFunctor.map)
      (Subsingleton.elim _ (𝟙 bQ))).trans (CategoryTheory.Functor.map_id _ _)
  dsimp only [clsA] at hL
  simp only [clsB, Iso.trans_hom] at hR
  simp only [Category.assoc]
  rw [reassoc_of% hL, hR, Category.comp_id]
  exact TauCeti.Stack.twoFiberProduct.mapIso_hom U.A.map U.A.map C.πQ.op ⟨C.a, C.b, C.e⟩

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of `aux_theta U huniq` with `κ` and `e` after applying `ν` and the
closed substack inclusions.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
private theorem aux_theta_kappa {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {κ : (((U.ψ ≫ (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left) ≫
        U.ν.nu.left) ≫ (ClosedSubstack.inclusionOver U.Y U.W.W).left :
        (schemeStack U.A.U).toSchPseudofunctor ⟶ U.Y.X.toSchPseudofunctor) ≅
      (U.A.map ≫ U.N.nu.left ≫ (ClosedSubstack.inclusionOver U.X U.Z.W).left ≫ U.f.left)}
    {hfZiso : ((U.fZ.left ≫ (ClosedSubstack.inclusionOver U.Y U.W.W).left) :
        (U.Z.W.toStackOver U.X).X.toSchPseudofunctor ⟶ U.Y.X.toSchPseudofunctor) ≅
      ((ClosedSubstack.inclusionOver U.X U.Z.W).left ≫ U.f.left)}
    (hαUκ : ∀ {T : Scheme.{u}}
      (a : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op T))),
      (((U.αU.hom ▷ (ClosedSubstack.inclusionOver U.Y U.W.W).left).as.app
          (.mk (op T))).toNatTrans.app a) =
        (((κ.hom.as.app (.mk (op T))).toNatTrans.app a) ≫
          ((hfZiso.inv.as.app (.mk (op T))).toNatTrans.app
            ((U.N.nu.left.app (.mk (op T))).toFunctor.obj
              ((U.A.map.app (.mk (op T))).toFunctor.obj a)))) ≫
        𝟙 (((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op T))).toFunctor.obj
          ((U.fZ.left.app (.mk (op T))).toFunctor.obj
            ((U.N.nu.left.app (.mk (op T))).toFunctor.obj
              ((U.A.map.app (.mk (op T))).toFunctor.obj a)))))
    (huniq : ∀ {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
      [IsLocallyNoetherian B] {X : StackOver B} {W : IntegralClosedSubstack X}
      (ν : normalizationDatum X W)
      (S : Scheme.{u}) [IsNormalScheme S] [IsLocallyNoetherian S]
      (qM : (schemeStack S).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      (hgen : ∀ η : genericPoints S,
        StackPoints.ofScheme qM η.val ∈
          Set.range (Classical.choose (points_map_continuous (Y := W.W.toStack)
            ν.birationalOpenMap.left)))
      (Φ₁ Φ₂ : (schemeStack S).toSchPseudofunctor ⟶
        (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor)
      (α₁ : (Φ₁ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
          ν.nu.left ≅ qM)
      (α₂ : (Φ₂ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
          ν.nu.left ≅ qM),
      ∃! η : Φ₁ ≅ Φ₂,
        Bicategory.whiskerRightIso (Bicategory.whiskerRightIso η
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ν.nu.left ≪≫
          α₂ = α₁)
    {T : Scheme.{u}}
    {a b : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op T))}
    (e : (U.A.map.app (.mk (op T))).toFunctor.obj a ≅
      (U.A.map.app (.mk (op T))).toFunctor.obj b) :
    ((((ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left ≫ U.ν.nu.left ≫
        (ClosedSubstack.inclusionOver U.Y U.W.W).left).app (.mk (op T))).toFunctor.mapIso
        (aux_theta U huniq e)).hom ≫ (κ.hom.as.app (.mk (op T))).toNatTrans.app b =
      (κ.hom.as.app (.mk (op T))).toNatTrans.app a ≫
        (((U.N.nu.left ≫ (ClosedSubstack.inclusionOver U.X U.Z.W).left ≫
          U.f.left).app (.mk (op T))).toFunctor.mapIso e).hom := by
  classical
  let inc1 : (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor ⟶
      U.ν.source.X.toSchPseudofunctor :=
    (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left
  let nuW : U.ν.source.X.toSchPseudofunctor ⟶ U.W.W.toStack.toSchPseudofunctor :=
    U.ν.nu.left
  let incW : U.W.W.toStack.toSchPseudofunctor ⟶ U.Y.X.toSchPseudofunctor :=
    (ClosedSubstack.inclusionOver U.Y U.W.W).left
  let L : (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor ⟶
      U.Y.X.toSchPseudofunctor :=
    inc1 ≫ nuW ≫ incW
  let R : U.N.source.X.toSchPseudofunctor ⟶ U.Y.X.toSchPseudofunctor :=
    U.N.nu.left ≫ (ClosedSubstack.inclusionOver U.X U.Z.W).left ≫ U.f.left
  suffices key : ∀ (C : AuxCoverCtx U)
      (θ : (U.ψ.app (.mk (op C.T))).toFunctor.obj C.a ≅
        (U.ψ.app (.mk (op C.T))).toFunctor.obj C.b)
      (η : (U.ψ.app (.mk (op C.Q))).toFunctor.obj
          (((schemeStack U.A.U).toSchPseudofunctor.map C.πQ.op.toLoc).toFunctor.obj C.a) ≅
        (U.ψ.app (.mk (op C.Q))).toFunctor.obj
          (((schemeStack U.A.U).toSchPseudofunctor.map C.πQ.op.toLoc).toFunctor.obj C.b)),
      (((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map
          C.πQ.op.toLoc).toFunctor.mapIso θ =
        ((Cat.Hom.toNatIso (U.ψ.naturality C.πQ.op.toLoc)).app C.a).symm ≪≫
          η ≪≫
          (Cat.Hom.toNatIso (U.ψ.naturality C.πQ.op.toLoc)).app C.b) →
      ((L.app (.mk (op C.Q))).toFunctor.map η.hom ≫
          (κ.hom.as.app (.mk (op C.Q))).toNatTrans.app
            (((schemeStack U.A.U).toSchPseudofunctor.map C.πQ.op.toLoc).toFunctor.obj C.b) =
        (κ.hom.as.app (.mk (op C.Q))).toNatTrans.app
            (((schemeStack U.A.U).toSchPseudofunctor.map C.πQ.op.toLoc).toFunctor.obj C.a) ≫
          (R.app (.mk (op C.Q))).toFunctor.map
            (((Cat.Hom.toNatIso (U.A.map.naturality C.πQ.op.toLoc)).app C.a).hom ≫
              (U.N.source.X.toSchPseudofunctor.map C.πQ.op.toLoc).toFunctor.map C.e.hom ≫
              ((Cat.Hom.toNatIso (U.A.map.naturality C.πQ.op.toLoc)).app C.b).inv)) →
      ((L.app (.mk (op C.T))).toFunctor.mapIso θ).hom ≫
          (κ.hom.as.app (.mk (op C.T))).toNatTrans.app C.b =
        (κ.hom.as.app (.mk (op C.T))).toNatTrans.app C.a ≫
          ((R.app (.mk (op C.T))).toFunctor.mapIso C.e).hom by
    let C := aux_cover_mk U e
    let clsA : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op C.Q))).toFunctor.obj
          (aux_ptφ C.φQ) ≅
        ((schemeStack U.A.U).toSchPseudofunctor.map C.πQ.op.toLoc).toFunctor.obj C.a :=
      eqToIso (congrArg (fun p => ((HodgeAtoms.schemeStackMap U.ρ2).app
          (.mk (op C.Q))).toFunctor.obj p)
        ((aux_ptφ_def C.φQ).trans C.hptR0.symm)) ≪≫ C.rho2_to_aQ
    let clsB : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op C.Q))).toFunctor.obj
          (aux_ptφ C.φQ) ≅
        ((schemeStack U.A.U).toSchPseudofunctor.map C.πQ.op.toLoc).toFunctor.obj C.b :=
      eqToIso (congrArg (fun p => ((HodgeAtoms.schemeStackMap U.ρ1).app
          (.mk (op C.Q))).toFunctor.obj p)
        ((aux_ptφ_def C.φQ).trans C.hptR0.symm)) ≪≫ C.rho1_to_bQ
    have hηκ := aux_eta_kappa U hαUκ C.φQ clsA clsB
    rw [aux_cover_beta_pull U C] at hηκ
    exact key C (aux_theta U huniq e) (aux_eta_tr U C.φQ clsA clsB)
      ((aux_theta_char U huniq e).trans (aux_cover_eQ_eta_tr U C)) hηκ
  intro C θ η hθQ hηκ
  have : Etale C.πQ := C.etπQ
  have : Surjective C.πQ := C.surjπQ
  let aQ := ((schemeStack U.A.U).toSchPseudofunctor.map C.πQ.op.toLoc).toFunctor.obj C.a
  let bQ := ((schemeStack U.A.U).toSchPseudofunctor.map C.πQ.op.toLoc).toFunctor.obj C.b
  let isoLHS :
      ((L.app (.mk (op C.T))).toFunctor.obj ((U.ψ.app (.mk (op C.T))).toFunctor.obj C.a)) ≅
      ((R.app (.mk (op C.T))).toFunctor.obj ((U.A.map.app (.mk (op C.T))).toFunctor.obj C.b)) :=
    ((L.app (.mk (op C.T))).toFunctor.mapIso θ) ≪≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp κ (.mk (op C.T)))).app C.b)
  let isoRHS :
      ((L.app (.mk (op C.T))).toFunctor.obj ((U.ψ.app (.mk (op C.T))).toFunctor.obj C.a)) ≅
      ((R.app (.mk (op C.T))).toFunctor.obj ((U.A.map.app (.mk (op C.T))).toFunctor.obj C.b)) :=
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp κ (.mk (op C.T)))).app C.a) ≪≫
      ((R.app (.mk (op C.T))).toFunctor.mapIso C.e)
  suffices hiso : isoLHS = isoRHS by
    have h := congrArg Iso.hom hiso
    simp only [isoLHS, isoRHS, Iso.trans_hom, CategoryTheory.Iso.app_hom,
      Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom] at h
    exact h
  refine aux_iso_faithful_etale_surj (F := U.Y.X) C.πQ isoLHS isoRHS ?_
  have hκnat_a := aux_fibre_nat κ.hom C.πQ C.a
  have hκnat_b := aux_fibre_nat κ.hom C.πQ C.b
  have hLnat : ∀ x : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op C.T)),
      ((((U.ψ ≫ inc1) ≫ nuW) ≫ incW).naturality C.πQ.op.toLoc).hom.toNatTrans.app x =
      (L.app (.mk (op C.Q))).toFunctor.map
        ((U.ψ.naturality C.πQ.op.toLoc).hom.toNatTrans.app x) ≫
      (L.naturality C.πQ.op.toLoc).hom.toNatTrans.app ((U.ψ.app (.mk (op C.T))).toFunctor.obj x) := by
    intro x
    dsimp only [L]
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app ((U.ψ ≫ inc1) ≫ nuW) incW C.πQ.op.toLoc x,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app (U.ψ ≫ inc1) nuW C.πQ.op.toLoc x,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app U.ψ inc1 C.πQ.op.toLoc x,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app inc1 (nuW ≫ incW) C.πQ.op.toLoc
        ((U.ψ.app (.mk (op C.T))).toFunctor.obj x),
      Pseudofunctor.StrongTrans.comp_naturality_hom_app nuW incW C.πQ.op.toLoc _]
    simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
      CategoryTheory.Functor.comp_map, CategoryTheory.Functor.comp_obj,
      CategoryTheory.Functor.map_comp, Category.assoc]
  have hRnat : ∀ x : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op C.T)),
      ((U.A.map ≫ R).naturality C.πQ.op.toLoc).hom.toNatTrans.app x =
      (R.app (.mk (op C.Q))).toFunctor.map
        ((U.A.map.naturality C.πQ.op.toLoc).hom.toNatTrans.app x) ≫
      (R.naturality C.πQ.op.toLoc).hom.toNatTrans.app ((U.A.map.app (.mk (op C.T))).toFunctor.obj x) :=
    fun x => Pseudofunctor.StrongTrans.comp_naturality_hom_app U.A.map R C.πQ.op.toLoc x
  have hLnat_θ := (L.naturality C.πQ.op.toLoc).hom.toNatTrans.naturality θ.hom
  simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map,
    CategoryTheory.Functor.comp_obj] at hLnat_θ
  have hRnat_e := (R.naturality C.πQ.op.toLoc).hom.toNatTrans.naturality C.e.hom
  simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map,
    CategoryTheory.Functor.comp_obj] at hRnat_e
  have hcancel :
      (U.ψ.naturality C.πQ.op.toLoc).hom.toNatTrans.app C.a ≫
        ((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map
          C.πQ.op.toLoc).toFunctor.map θ.hom =
      η.hom ≫ (U.ψ.naturality C.πQ.op.toLoc).hom.toNatTrans.app C.b := by
    have hθQ_hom := congrArg Iso.hom hθQ
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
      CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv,
      Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv] at hθQ_hom
    rw [hθQ_hom, Cat.Hom.hom_inv_id_toNatTrans_app_assoc]
  have hRnat_b_inv :
      (R.naturality C.πQ.op.toLoc).hom.toNatTrans.app
          ((U.A.map.app (.mk (op C.T))).toFunctor.obj C.b) =
      (R.app (.mk (op C.Q))).toFunctor.map
          ((U.A.map.naturality C.πQ.op.toLoc).inv.toNatTrans.app C.b) ≫
        ((U.A.map ≫ R).naturality C.πQ.op.toLoc).hom.toNatTrans.app C.b := by
    rw [hRnat C.b, ← CategoryTheory.Functor.map_comp_assoc,
      Cat.Hom.inv_hom_id_toNatTrans_app, CategoryTheory.Functor.map_id, Category.id_comp]
  apply Iso.ext
  simp only [isoLHS, isoRHS, CategoryTheory.Functor.mapIso_hom, Iso.trans_hom,
    CategoryTheory.Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
    CategoryTheory.Functor.map_comp]
  rw [← cancel_epi (((Cat.Hom.toNatIso ((((U.ψ ≫ inc1) ≫ nuW) ≫ incW).naturality C.πQ.op.toLoc)).app C.a).hom)]
  simp only [CategoryTheory.Iso.app_hom, Cat.Hom.toNatIso_hom]
  rw [← reassoc_of% hκnat_a, hRnat C.a, Category.assoc, ← hRnat_e, hRnat_b_inv,
    ← CategoryTheory.Functor.map_comp_assoc ((R.app (.mk (op C.Q))).toFunctor)
      ((U.N.source.X.toSchPseudofunctor.map C.πQ.op.toLoc).toFunctor.map C.e.hom),
    ← CategoryTheory.Functor.map_comp_assoc ((R.app (.mk (op C.Q))).toFunctor)
      ((U.A.map.naturality C.πQ.op.toLoc).hom.toNatTrans.app C.a)]
  rw [hLnat C.a, Category.assoc, ← reassoc_of% hLnat_θ,
    ← CategoryTheory.Functor.map_comp_assoc, hcancel,
    CategoryTheory.Functor.map_comp, Category.assoc, ← reassoc_of% (hLnat C.b), ← hκnat_b]
  simp only [← Category.assoc]
  simp only [CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv,
    Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, ← Category.assoc] at hηκ
  exact congrArg (· ≫ ((U.A.map ≫ R).naturality C.πQ.op.toLoc).hom.toNatTrans.app C.b) hηκ



/-- The descent identification for the scheme lift over an atlas, assuming uniqueness of
lifts: two lifts of the same map to `W` from an integral normal scheme to the
normalization source of `ν` agree, because they agree on the dense open pullback of the
birational open of `ν` (where `ν` is an isomorphism) and the source of `ν` is separated
over `W`. This gives `θ`, natural in the test scheme, with its cocycle condition, and
compatible with the map to `W` through `fZ`. The uniqueness hypothesis is
`flat_pullback_normalized_divisor_local_orders_lift_g_theta_unique`. -/
@[blueprint "flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique"]
theorem flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack Y)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X)
    (N : normalizationDatum X Z)
    (f : StackOver.Hom X Y)
    (fZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (hfZmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
      ((ClosedSubstack.inclusionOver X Z.W).left.vcomp f.left)))
    (A : SmoothAtlas N.source.X.toSchPseudofunctor)
    (hUnormal : IsNormalScheme A.U) (hUloc : IsLocallyNoetherian A.U)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans
      (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor)
    (hψW : Nonempty (((ψ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
        ν.nu.left : (schemeStack A.U).toSchPseudofunctor ⟶
          (W.W.toStackOver Y).X.toSchPseudofunctor) ≅
      (A.map ≫ N.nu.left ≫ fZ.left)))
    (hgen : ∀ η : genericPoints A.U,
      StackPoints.ofScheme (A.map ≫ N.nu.left ≫ fZ.left) η.val ∈
        Set.range (Classical.choose (points_map_continuous (Y := W.W.toStack)
          ν.birationalOpenMap.left)))
    (κ : (((ψ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫ ν.nu.left) ≫
        (ClosedSubstack.inclusionOver Y W.W).left :
        (schemeStack A.U).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      (A.map ≫ N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left))
    (huniq : ∀ {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
      [IsLocallyNoetherian B] {X : StackOver B} {W : IntegralClosedSubstack X}
      (ν : normalizationDatum X W)
      (S : Scheme.{u}) [IsNormalScheme S] [IsLocallyNoetherian S]
      (qM : (schemeStack S).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
      (hgen : ∀ η : genericPoints S,
        StackPoints.ofScheme qM η.val ∈
          Set.range (Classical.choose (points_map_continuous (Y := W.W.toStack)
            ν.birationalOpenMap.left)))
      (Φ₁ Φ₂ : (schemeStack S).toSchPseudofunctor ⟶
        (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor)
      (α₁ : (Φ₁ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
          ν.nu.left ≅ qM)
      (α₂ : (Φ₂ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
          ν.nu.left ≅ qM),
      ∃! η : Φ₁ ≅ Φ₂,
        Bicategory.whiskerRightIso (Bicategory.whiskerRightIso η
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ν.nu.left ≪≫
          α₂ = α₁) :
    ∃ θ : ∀ {T : Scheme.{u}}
        {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
        ((A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b) →
        ((ψ.app (.mk (op T))).toFunctor.obj a ≅
          (ψ.app (.mk (op T))).toFunctor.obj b),
      (∀ {T' T : Scheme.{u}} (g : T' ⟶ T)
        {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
        (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b),
        ((Cat.Hom.toNatIso (ψ.naturality g.op.toLoc)).app a).hom ≫
          (((ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor.map
            g.op.toLoc).toFunctor.map (θ e).hom) =
        (θ ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app a ≪≫
          ((N.source.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso e) ≪≫
          ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app b).symm)).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality g.op.toLoc)).app b).hom) ∧
      (∀ {T : Scheme.{u}}
        {a b c : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
        (e₁ : (A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b)
        (e₂ : (A.map.app (.mk (op T))).toFunctor.obj b ≅
          (A.map.app (.mk (op T))).toFunctor.obj c),
        θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂) ∧
      (∀ {T : Scheme.{u}}
        {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
        (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b),
        ((((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫ ν.nu.left ≫
            (ClosedSubstack.inclusionOver Y W.W).left).app (.mk (op T))).toFunctor.mapIso
            (θ e)).hom ≫ (κ.hom.as.app (.mk (op T))).toNatTrans.app b =
          (κ.hom.as.app (.mk (op T))).toNatTrans.app a ≫
            (((N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫
              f.left).app (.mk (op T))).toFunctor.mapIso e).hom) := by
  classical
  obtain ⟨hfZ⟩ := hfZmod
  obtain ⟨hfZiso⟩ := isoOfStrongTransModification (G := Y.X.toSchPseudofunctor)
    (fun s => inferInstance) hfZ
  obtain ⟨αU, hαUwhisk⟩ := aux_alphaU_of_kappa (κ := κ) hfZiso
  -- The universal case: an étale presentation scheme `R0` of the iso-comma space of the
  -- atlas with itself, with smooth first projection `ρ1 : R0 ⟶ A.U`.
  obtain ⟨R, π, hρ1sm, _hρ1surj⟩ :=
    SmoothAtlas.atlasPullback_smooth_surj_etale_presentation N.source.X A A.map
  let R0 : Scheme.{u} := π.U
  let ρ1 : R0 ⟶ A.U := yoneda.preimage (π.a ≫ R.toBase)
  let ρ2 : R0 ⟶ A.U := yoneda.preimage (π.a ≫ R.toSource)
  have hρ1map : yoneda.map ρ1 = π.a ≫ R.toBase := yoneda.map_preimage _
  have hρ2map : yoneda.map ρ2 = π.a ≫ R.toSource := yoneda.map_preimage _
  haveI : Smooth ρ1 := hρ1sm
  have hnormR0 : IsNormalScheme R0 := by
    haveI : IsNormalScheme A.U := hUnormal
    haveI : Stacks.AlgebraicGeometry.IsNormal A.U :=
      ⟨fun y => inferInstance, fun y => inferInstance⟩
    have hX : Stacks.AlgebraicGeometry.IsNormal R0 := Stacks.AlgebraicGeometry.isNormal_of_smooth ρ1
    exact ⟨fun x => hX.stalk_isDomain x, fun x => hX.stalk_normal x⟩
  have hlocR0 : IsLocallyNoetherian R0 := by
    haveI : IsLocallyNoetherian A.U := hUloc
    exact LocallyOfFiniteType.isLocallyNoetherian ρ1
  haveI : IsNormalScheme R0 := hnormR0
  haveI : IsLocallyNoetherian R0 := hlocR0
  -- The universal isomorphism in `N.source` over `R0`: the first-projection analogue of
  -- `SpaceRep.bicategoricalEquivalenceToBase`, then whiskering `twoFiberProduct.iso`.
  have hfstiso : R.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.map A.map ≅
      HodgeAtoms.Stack.ofPresheafHom R.toSource := by
    have thin (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x y : (schemeStack A.U).toSchPseudofunctor.obj b) (k l : x ⟶ y) : k = l := by
      let x' : ULift.{u + 1} (Discrete ((yoneda.obj A.U).obj b.as)) := x
      let y' : ULift.{u + 1} (Discrete ((yoneda.obj A.U).obj b.as)) := y
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
    let v := R.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.map A.map
    let w := HodgeAtoms.Stack.ofPresheafHom R.toSource
    have component (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj b) :
        (v.app b).toFunctor.obj x = (w.app b).toFunctor.obj x := rfl
    exact Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso (component b x))
        (by intros; exact thin b _ _ _ _)))
      (by intros; ext x; exact thin _ _ _ _ _)
  let m : (schemeStack R0).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} A.map A.map :=
    HodgeAtoms.Stack.ofPresheafHom π.a ≫ R.bicategoricalEquivalence.hom
  have e1 : m ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.map A.map ≅
      HodgeAtoms.schemeStackMap ρ2 :=
    (α_ (HodgeAtoms.Stack.ofPresheafHom π.a) R.bicategoricalEquivalence.hom
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.map A.map)) ≪≫
      Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom π.a) hfstiso ≪≫
      (CategoryTheory.Pseudofunctor.ofPresheafMapComp π.a R.toSource).symm ≪≫
      eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap hρ2map.symm) ≪≫
      eqToIso (HodgeAtoms.schemeStackMap_def ρ2).symm
  have e2 : m ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.map A.map ≅
      HodgeAtoms.schemeStackMap ρ1 :=
    (α_ (HodgeAtoms.Stack.ofPresheafHom π.a) R.bicategoricalEquivalence.hom
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.map A.map)) ≪≫
      Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom π.a)
        R.bicategoricalEquivalenceToBase ≪≫
      (CategoryTheory.Pseudofunctor.ofPresheafMapComp π.a R.toBase).symm ≪≫
      eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap hρ1map.symm) ≪≫
      eqToIso (HodgeAtoms.schemeStackMap_def ρ1).symm
  have hgenR0 : ∀ η : genericPoints R0,
      StackPoints.ofScheme (HodgeAtoms.schemeStackMap ρ1 ≫ A.map ≫ N.nu.left ≫ fZ.left)
        η.val ∈
        Set.range (Classical.choose (points_map_continuous (Y := W.W.toStack)
          ν.birationalOpenMap.left)) := by
    intro η
    let t := A.map ≫ N.nu.left ≫ fZ.left
    have hcomp :
        HodgeAtoms.schemeStackMap ρ1 ≫ t =
          (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map ρ1)).vcomp t := by
      rw [HodgeAtoms.schemeStackMap_def ρ1]; rfl
    have hpt :
        StackPoints.ofScheme (HodgeAtoms.schemeStackMap ρ1 ≫ t) η.val =
          StackPoints.ofScheme t (ρ1 η.val) := by
      rw [hcomp]
      exact StackPoints.ofScheme_precomp t ρ1 η.val
    have hgenρ : ρ1 η.val ∈ genericPoints A.U :=
      Stacks.AlgebraicGeometry.genericPoints_map_of_generalizingMap (⇑ρ1)
        (AlgebraicGeometry.Flat.generalizingMap ρ1) η.property
    rw [hpt]
    exact hgen ⟨ρ1 η.val, hgenρ⟩
  -- The two lifts over `R0` and their lift isomorphisms to `W`.
  let ιν : (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor ⟶
      ν.source.X.toSchPseudofunctor :=
    (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left
  let β := aux_beta e1 e2
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} A.map A.map)
  let hα1 := aux_alpha2 (schemeStack R0).toSchPseudofunctor
    (schemeStack A.U).toSchPseudofunctor
    (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor
    ν.source.X.toSchPseudofunctor (W.W.toStackOver Y).X.toSchPseudofunctor
    N.source.X.toSchPseudofunctor
    (HodgeAtoms.schemeStackMap ρ1) (HodgeAtoms.schemeStackMap ρ1) ψ ιν ν.nu.left A.map
    (N.nu.left ≫ fZ.left) αU (Iso.refl _)
  let hα2 := aux_alpha2 (schemeStack R0).toSchPseudofunctor
    (schemeStack A.U).toSchPseudofunctor
    (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor
    ν.source.X.toSchPseudofunctor (W.W.toStackOver Y).X.toSchPseudofunctor
    N.source.X.toSchPseudofunctor
    (HodgeAtoms.schemeStackMap ρ1) (HodgeAtoms.schemeStackMap ρ2) ψ ιν ν.nu.left A.map
    (N.nu.left ≫ fZ.left) αU β
  obtain ⟨ηR0, hηR0eq, _hηR0uniq⟩ :=
    huniq ν R0 (HodgeAtoms.schemeStackMap ρ1 ≫ A.map ≫ N.nu.left ≫ fZ.left) hgenR0
      (HodgeAtoms.schemeStackMap ρ1 ≫ ψ) (HodgeAtoms.schemeStackMap ρ2 ≫ ψ) hα1 hα2
  -- From `(a,b,e)` build a `T`-point of the atlas iso-comma, lift etale-locally along `π` to
  -- `R0`, pull back the fibre component of `ηR0`, and glue by the Isom-sheaf property of the
  -- target stack (`isom_isSheaf_glue_lift`). Uniqueness of the glue gives the three properties.
  let U : AuxUniverseCtx K :=
    { X := X, Y := Y, W := W, ν := ν, Z := Z, N := N, f := f, fZ := fZ, A := A, ψ := ψ,
      αU := αU, R := R, π := π, ρ1 := ρ1, ρ2 := ρ2, m := m, hm := rfl, e1 := e1,
      e2 := e2, β := β, hβdef := rfl, ηR0 := ηR0, hηR0eq := hηR0eq, hgen := hgen,
      hρ1sm := hρ1sm, hR0norm := hnormR0, hR0loc := hlocR0, hρ1map := hρ1map,
      hρ2map := hρ2map }
  refine ⟨aux_theta U huniq, ?_, ?_, ?_⟩
  · intro T' T g a b e
    exact aux_theta_natural U huniq g e
  · intro T a b c e₁ e₂
    exact aux_theta_cocycle U huniq e₁ e₂
  · intro T a b e
    exact aux_theta_kappa U hαUwhisk huniq e


end HodgeAtoms.Stack
