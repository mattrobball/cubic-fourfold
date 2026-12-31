module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

@[blueprint "coarse_square_proper.universally_closed"]
theorem coarseSquare_proper_universallyClosed {K : Type u} [Field K]
    {X Z : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (M' M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM' : IsDeligneMumford (StackOver.ofAlgSpace M').X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M') ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M'))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (π' : StackOver.Hom X (StackOver.ofAlgSpace M'))
    (hCoarse' : coarseModuliSpaceDMStack X hX.1 hX.2.1 hX.2.2 M'.left π'.left)
    (q : StackOver.Hom X Z) (hq : IsProperMorphismDMStacks hX hZ q)
    (π : StackOver.Hom Z (StackOver.ofAlgSpace M))
    (hπ : IsProperMorphismDMStacks hZ hM π)
    (g : StackOver.Hom (StackOver.ofAlgSpace M') (StackOver.ofAlgSpace M))
    (_hcomm : (show X.X.toSchPseudofunctor ⟶
        (StackOver.ofAlgSpace M').X.toSchPseudofunctor from π'.left) ≫ g.left =
      (show X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from q.left) ≫ π.left) :
    let pT : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom
        (schemeStack T) (StackOver.ofAlgSpace M).X),
        dmFiniteTypeProperStacks.points
            (twoFibreProductStack g.left t) →
          dmFiniteTypeProperStacks.points (schemeStack T) := fun T t =>
      Classical.choose (points_map_continuous (X := twoFibreProductStack g.left t)
        (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t))
    (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom
        (schemeStack T) (StackOver.ofAlgSpace M).X),
      @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
        (dmFiniteTypeProperStacks.pointsTopology _) (pT T t)) := by
  classical
  let _ := hM'
  have hqπ_uc : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofAlgSpace M).X),
      @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
        (dmFiniteTypeProperStacks.pointsTopology _)
        (Classical.choose (points_map_continuous
          (X := twoFibreProductStack (q.left.vcomp π.left) t)
          (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (q.left.vcomp π.left) t))) :=
    dmStackProperComposition_uc hZ.1.isAlgebraicStack hM.1.isAlgebraicStack
      q.left π.left hq.2.2.2 hπ.2.2.2
  have hπ'g_uc : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofAlgSpace M).X),
      @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
        (dmFiniteTypeProperStacks.pointsTopology _)
        (Classical.choose (points_map_continuous
          (X := twoFibreProductStack (π'.left.vcomp g.left) t)
          (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (π'.left.vcomp g.left) t))) := by
    have hcomm' : π'.left.vcomp g.left = q.left.vcomp π.left := _hcomm
    rw [hcomm']
    exact hqπ_uc
  intro pT T t
  let _ : ∀ A : StackInGroupoids.{u}, TopologicalSpace (dmFiniteTypeProperStacks.points A) :=
    dmFiniteTypeProperStacks.pointsTopology
  let fMap : StackInGroupoids.Hom
      (twoFibreProductStack (π'.left.vcomp g.left) t)
      (twoFibreProductStack g.left t) :=
    twoFibreProductCompMap π'.left g.left t
  let fPts := Classical.choose (points_map_continuous fMap)
  have hfCont : Continuous fPts := (Classical.choose_spec (points_map_continuous fMap)).1
  let rPts := Classical.choose (points_map_continuous
    (X := twoFibreProductStack (π'.left.vcomp g.left) t)
    (Y := schemeStack T)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (π'.left.vcomp g.left) t))
  have hrClosed : IsClosedMap rPts := hπ'g_uc T t
  have hcomp : rPts = pT T t ∘ fPts := by
    funext x
    induction x using Quot.ind with
    | _ x =>
      rcases x with ⟨S, hS, x⟩
      refine (pointsMap_mk (A := twoFibreProductStack (π'.left.vcomp g.left) t)
        (C := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (π'.left.vcomp g.left) t) S hS x).trans ?_
      dsimp only [Function.comp, fPts, pT]
      rw [pointsMap_mk fMap S hS x]
      exact (pointsMap_mk (A := twoFibreProductStack g.left t) (C := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t) S hS
        ((fMap.app (.mk (op S))).toFunctor.obj x)).symm
  have hfSurj : Function.Surjective fPts := by
    intro y
    induction y using Quot.ind with
    | _ y =>
      rcases y with ⟨S, hS, y⟩
      obtain ⟨R, hR, ⟨eS⟩⟩ := hS
      let _ : Field R := hR.toField
      let L_ring : Type u := AlgebraicClosure R
      let L : Scheme.{u} := Spec (CommRingCat.of L_ring)
      have hL : IsSpecOfField L := ⟨CommRingCat.of L_ring, Field.toIsField L_ring, ⟨Iso.refl _⟩⟩
      let j : L ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap R L_ring)) ≫ eS.inv
      let yL := ((twoFibreProductStack g.left t).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj y
      obtain ⟨x_obj, hπ'x_pt⟩ := hCoarse'.2.exists_obj L_ring (pt M'.left.obj yL.fst)
      have hπ'x : (π'.left.app (.mk (op L))).toFunctor.obj x_obj = yL.fst :=
        pt_injective (P := M'.left.obj) hπ'x_pt
      let xL : (twoFibreProductStack (π'.left.vcomp g.left) t).toSchPseudofunctor.obj
          (.mk (op L)) :=
        { fst := x_obj
          snd := yL.snd
          iso := eqToIso (congrArg (g.left.app (.mk (op L))).toFunctor.obj hπ'x) ≪≫ yL.iso }
      refine ⟨Quot.mk _ ⟨L, hL, xL⟩, ?_⟩
      dsimp only [fPts]
      rw [pointsMap_mk fMap L hL xL]
      refine Quot.sound ⟨L, hL, 𝟙 L, j, ⟨?_⟩⟩
      refine (Cat.Hom.toNatIso
        ((twoFibreProductStack g.left t).toSchPseudofunctor.mapId (.mk (op L)))).app _ ≪≫ ?_
      exact Limits.CategoricalPullback.mkIso (eqToIso hπ'x) (Iso.refl _) (by
        simp [fMap, twoFibreProductCompMap, xL, eqToHom_map]; rfl)
  intro C hC
  have himg : pT T t '' C = rPts '' (fPts ⁻¹' C) := by
    rw [hcomp, Set.image_comp, Set.image_preimage_eq C hfSurj]
  rw [himg]
  exact hrClosed _ (hC.preimage hfCont)

end HodgeAtoms.Stack
