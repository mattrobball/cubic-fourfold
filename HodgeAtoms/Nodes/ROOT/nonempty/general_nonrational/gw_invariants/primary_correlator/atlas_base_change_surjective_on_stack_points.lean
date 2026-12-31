module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Base-changing a smooth atlas along a scheme test over the target of a stack morphism
gives a surjection on points, compatible with the two projections to the test scheme. -/
@[blueprint "atlas_base_change_surjective_on_stack_points"]
theorem atlas_base_change_surjective_on_stack_points {X Y : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Y) (A : SmoothAtlas X.toSchPseudofunctor)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) Y) :
    let a : StackInGroupoids.Hom (schemeStack A.U) X := A.map
    let pT := Classical.choose (points_map_continuous (X := twoFibreProductStack p t)
      (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t))
    let aT := Classical.choose (points_map_continuous (X := twoFibreProductStack (a.vcomp p) t)
      (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp p) t))
    ∃ q : dmFiniteTypeProperStacks.points (twoFibreProductStack (a.vcomp p) t) →
        dmFiniteTypeProperStacks.points (twoFibreProductStack p t),
      @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology _)
        (dmFiniteTypeProperStacks.pointsTopology _) q ∧
      Function.Surjective q ∧ ∀ z, pT (q z) = aT z := by
  dsimp only
  let a : StackInGroupoids.Hom (schemeStack A.U) X := A.map
  let c := twoFibreProductCompMap (W := schemeStack T) a p t
  let pT : StackInGroupoids.Hom (twoFibreProductStack p t) (schemeStack T) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t
  let aT : StackInGroupoids.Hom (twoFibreProductStack (a.vcomp p) t) (schemeStack T) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp p) t
  refine ⟨Classical.choose (points_map_continuous c),
    (Classical.choose_spec (points_map_continuous c)).1, ?_, ?_⟩
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with ⟨S, hS, z⟩
      let x : StackPoints X := Quot.mk _ ⟨S, hS, z.fst⟩
      obtain ⟨s, hs⟩ := (points_atlas_and_space_agreement.2 A).2.2 x
      let k : Scheme.{u} := Spec (A.U.residueField s)
      let g : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op k)) :=
        ⟨⟨A.U.fromSpecResidueField s⟩⟩
      let hk : IsSpecOfField k := ⟨A.U.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let one : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op A.U)) := ⟨⟨𝟙 _⟩⟩
      let r := A.U.fromSpecResidueField s
      let eU : g ≅ ((schemeStack A.U).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj one :=
        eqToIso (pt_injective (by
          change r = r ≫ 𝟙 _
          exact (Category.comp_id r).symm))
      have hs' : (Quot.mk _ ⟨k, hk, (a.app (.mk (op k))).toFunctor.obj g⟩ :
          StackPoints X) = x := by
        rw [← hs]
        refine Quot.sound ⟨k, hk, 𝟙 k, 𝟙 k, ⟨?_⟩⟩
        exact (X.toSchPseudofunctor.map (𝟙 k).op.toLoc).toFunctor.mapIso
          ((a.app (.mk (op k))).toFunctor.mapIso eU ≪≫
            (Cat.Hom.toNatIso (a.naturality r.op.toLoc)).app one)
      obtain ⟨L, hL, i, j, ⟨e⟩⟩ := stackPoints_exact.mp hs'
      let gL := ((schemeStack A.U).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj g
      let zL := ((twoFibreProductStack p t).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj z
      let eA : (a.app (.mk (op L))).toFunctor.obj gL ≅ zL.fst :=
        (Cat.Hom.toNatIso (a.naturality i.op.toLoc)).app g ≪≫ e
      let w : (twoFibreProductStack (a.vcomp p) t).toSchPseudofunctor.obj (.mk (op L)) :=
        ⟨gL, zL.snd, (p.app (.mk (op L))).toFunctor.mapIso eA ≪≫ zL.iso⟩
      refine ⟨(Quot.mk _ ⟨L, hL, w⟩ : StackPoints _), (pointsMap_mk c L hL w).trans ?_⟩
      refine Quot.sound ⟨L, hL, 𝟙 L, j, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso
        ((twoFibreProductStack p t).toSchPseudofunctor.mapId (.mk (op L)))).app _ ≪≫
        CategoricalPullback.mkIso eA (Iso.refl _) (by
          change w.iso.hom = w.iso.hom ≫ (t.app (.mk (op L))).toFunctor.map (𝟙 zL.snd)
          rw [CategoryTheory.Functor.map_id, Category.comp_id])
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with ⟨S, hS, z⟩
      change Classical.choose (points_map_continuous pT)
          (Classical.choose (points_map_continuous c) (Quot.mk _ ⟨S, hS, z⟩)) =
        Classical.choose (points_map_continuous aT) (Quot.mk _ ⟨S, hS, z⟩)
      rw [pointsMap_mk c S hS z, pointsMap_mk pT S hS, pointsMap_mk aT S hS z]
      rfl

end HodgeAtoms.Stack
