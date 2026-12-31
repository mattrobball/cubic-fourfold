module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

/-!
# Surjectivity on point spaces from a surjective representable atlas

Step of `finite_inertia_slice_quotient_algebraic` (Stacks Project, Tags 04XE and 04XF):
a morphism from the stack of a scheme that is representable by algebraic spaces and
surjective on some etale presentation induces a surjective map on point spaces.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Let `a0 : h_U' ⟶ W0` be representable by algebraic spaces and surjective on some etale
presentation. Then the induced map on point spaces from `a0` is surjective (Stacks Project,
Tags 04XE and 04XF). -/
@[blueprint "finite_inertia_slice_quotient_algebraic_points"]
theorem finiteInertia_sliceQuotientAlgebraic_points (U' : Scheme.{u})
    (W0 : StackInGroupoids.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (ha0surj : IsRepresentableWith (HoldsViaSome @Surjective) a0) :
    ∀ y : dmFiniteTypeProperStacks.points W0,
      y ∈ Set.range (Classical.choose (stackPoints_map_continuous a0)) := by
  intro y
  induction y using Quot.ind with
  | _ a =>
    rcases a with ⟨S, hS, x⟩
    have hFspec := (Classical.choose_spec (stackPoints_map_continuous a0)).2
    let t : (schemeStack S).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor :=
      pointTrans W0.toSchPseudofunctor S x
    obtain ⟨R, π, hsurj⟩ := ha0surj.2.2 S t
    let g : π.U ⟶ S := yoneda.preimage (π.a ≫ R.toBase)
    have hg : Surjective g := hsurj
    have hS_ne : Nonempty S := by
      rcases hS with ⟨K, hK, ⟨e⟩⟩
      let _ : Field K := hK.toField
      exact ⟨e.inv ⟨⊥, Ideal.isPrime_bot⟩⟩
    obtain ⟨s₀⟩ := hS_ne
    obtain ⟨w, _⟩ := hg.surj s₀
    let fU : π.U ⟶ U' := yoneda.preimage (π.a ≫ R.toSource)
    let L : Scheme.{u} := Spec (π.U.residueField w)
    have hL : IsSpecOfField L := ⟨π.U.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let cw : L ⟶ π.U := π.U.fromSpecResidueField w
    let j : L ⟶ S := cw ≫ g
    refine ⟨(Quot.mk _ ⟨L, hL, ⟨⟨cw ≫ fU⟩⟩⟩ : StackPoints (schemeStack U')), ?_⟩
    have hb := hFspec ⟨L, hL, ⟨⟨cw ≫ fU⟩⟩⟩
    refine hb.trans (Quot.sound ⟨L, hL, 𝟙 L, j, ⟨?_⟩⟩)
    let z : R.space.obj (op L) := (π.a.app (op L)) cw
    let P := (R.equiv (op L)).obj
      (show ULift.{u + 1} (Discrete (R.space.obj (op L))) from ⟨⟨z⟩⟩)
    have hPfst_pt : pt (yoneda.obj U') P.fst = cw ≫ fU := by
      change (R.toSource.app (op L)) ((π.a.app (op L)) cw) = cw ≫ fU
      have hcomp : ((π.a ≫ R.toSource).app (op L)) cw = ((yoneda.map fU).app (op L)) cw := by
        rw [yoneda.map_preimage]
      simpa using hcomp
    have hPfst : P.fst =
        (show ULift.{u + 1} (Discrete (L ⟶ U')) from ⟨⟨cw ≫ fU⟩⟩) := by
      cases hP : P.fst with
      | up d =>
        cases d with
        | mk m =>
          have hm : m = cw ≫ fU := by
            rw [hP] at hPfst_pt
            exact hPfst_pt
          rw [hm]
    have hPsnd : pt (yoneda.obj S) P.snd = j := by
      change (R.toBase.app (op L)) ((π.a.app (op L)) cw) = cw ≫ g
      have hcomp : ((π.a ≫ R.toBase).app (op L)) cw = ((yoneda.map g).app (op L)) cw := by
        rw [yoneda.map_preimage]
      simpa using hcomp
    have eId : ((W0.toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.obj
          ((a0.app ⟨op L⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (L ⟶ U')) from ⟨⟨cw ≫ fU⟩⟩)) ≅
        (a0.app ⟨op L⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (L ⟶ U')) from ⟨⟨cw ≫ fU⟩⟩)) :=
      (Cat.Hom.toNatIso (W0.toSchPseudofunctor.mapId (.mk (op L)))).app _
    have e1 : (a0.app ⟨op L⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (L ⟶ U')) from ⟨⟨cw ≫ fU⟩⟩) ≅
        (a0.app ⟨op L⟩).toFunctor.obj P.fst :=
      eqToIso (congrArg (a0.app ⟨op L⟩).toFunctor.obj hPfst.symm)
    have e2 : (t.app ⟨op L⟩).toFunctor.obj P.snd ≅
        (W0.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj x :=
      eqToIso (congrArg (fun k : L ⟶ S =>
        (W0.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj x) hPsnd)
    exact eId ≪≫ e1 ≪≫ P.iso ≪≫ e2

end HodgeAtoms.Stack
