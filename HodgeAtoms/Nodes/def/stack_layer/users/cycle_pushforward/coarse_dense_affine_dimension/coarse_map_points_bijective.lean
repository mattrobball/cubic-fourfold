module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The coarse moduli map induces a bijection on the point spaces of a Deligne-Mumford stack and its coarse space. -/
@[blueprint "coarse_map_points_bijective_over_base"]
theorem coarseMap_pointsBijective_overBase {B : Scheme.{u}} (Y : StackOver B)
    (hDM : IsDeligneMumford Y.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Y)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (M : AlgSpace.{u}) (π : StackInGroupoids.Hom Y.X (ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack Y hDM hSep hFT M π) :
    Function.Bijective (Classical.choose (stackPoints_map_continuous π)) := by
  have hGeom : IsGeometricPointBijection Y.X M π := hCoarse.2
  have hSurj : Function.Surjective (Classical.choose (stackPoints_map_continuous π)) := by
    classical
    intro q
    refine StackPoints.ind ?_ q
    intro a
    obtain ⟨K, hK, ⟨e⟩⟩ := (IsSpecOfField.iff a.S).mp a.isSpecOfField
    let k := (K : Type u)
    letI : Field k := hK.toField
    let L := AlgebraicClosure k
    letI : Field L := inferInstance
    letI : IsAlgClosed L := AlgebraicClosure.isAlgClosed k
    let SL := Spec (CommRingCat.of L)
    let i : SL ⟶ Spec K := Spec.map (CommRingCat.ofHom (algebraMap k L))
    let j : SL ⟶ a.S := i ≫ e.inv
    let hSL : IsSpecOfField SL := IsSpecOfField.ofSpec (CommRingCat.of L) (Field.toIsField L)
    let xL := ((ofAlgSpace M).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj a.x
    obtain ⟨zObj, hc⟩ := hGeom.exists_obj L (pt M.obj xL)
    let xM := (π.app (.mk (op SL))).toFunctor.obj zObj
    have hx : pt M.obj xM = pt M.obj xL := by
      simpa [xM] using hc
    let xM' := ((ofAlgSpace M).toSchPseudofunctor.map (𝟙 SL).op.toLoc).toFunctor.obj xM
    have hx' : pt M.obj xM' = pt M.obj xL := by
      change pt M.obj
        (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} M.obj).map (𝟙 SL).op.toLoc).toFunctor.obj xM) = _
      rw [pt_map (F := M.obj) (g := 𝟙 SL) (M := xM)]
      simpa using hx
    have subM : ∀ {A B : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} M.obj).obj (.mk (op SL))}
        (f g : A ⟶ B), f = g := fun f g => Subsingleton.elim f g
    have hIso : xM' ≅ xL := by
      exact ⟨homOfEq M.obj hx', homOfEq M.obj hx'.symm, subM _ _, subM _ _⟩
    let m : StackFieldPoint (ofAlgSpace M).toSchPseudofunctor := ⟨SL, hSL, xM⟩
    have hEq : StackPoints.mk m = StackPoints.mk a := by
      exact StackPoints.mk_eq_of_pullback_iso hSL a.isSpecOfField hSL (𝟙 SL) j hIso
    let z : StackFieldPoint Y.X.toSchPseudofunctor := ⟨SL, hSL, zObj⟩
    have hmap := (Classical.choose_spec (stackPoints_map_continuous π)).2 z
    have hEq' : (Quot.mk _ m : StackPoints (ofAlgSpace M)) = StackPoints.mk a :=
      (StackPoints.mk_eq_quot_mk m).symm.trans hEq
    refine ⟨Quot.mk _ z, ?_⟩
    have hmap' : Classical.choose (stackPoints_map_continuous π) (Quot.mk _ z) =
        Quot.mk _ m := by
      simpa [z, m, xM] using hmap
    exact hmap'.trans hEq'
  have hInj : Function.Injective (Classical.choose (stackPoints_map_continuous π)) := by
    classical
    intro p q hpq
    obtain ⟨a, ha⟩ := StackPoints.exists_rep p
    obtain ⟨b, hb⟩ := StackPoints.exists_rep q
    rw [← ha, ← hb] at hpq
    rw [StackPoints.mk_eq_quot_mk a, StackPoints.mk_eq_quot_mk b] at hpq
    let aM : StackFieldPoint (ofAlgSpace M).toSchPseudofunctor :=
      ⟨a.S, a.isSpecOfField, (π.app ⟨op a.S⟩).toFunctor.obj a.x⟩
    let bM : StackFieldPoint (ofAlgSpace M).toSchPseudofunctor :=
      ⟨b.S, b.isSpecOfField, (π.app ⟨op b.S⟩).toFunctor.obj b.x⟩
    have hfa := (Classical.choose_spec (stackPoints_map_continuous π)).2 a
    have hfb := (Classical.choose_spec (stackPoints_map_continuous π)).2 b
    have hTargets : (Quot.mk _ aM : StackPoints (ofAlgSpace M)) = Quot.mk _ bM := by
      exact hfa.symm.trans (hpq.trans hfb)
    let pa : FieldPoint M.obj := ⟨a.S, a.isSpecOfField, pt M.obj aM.x⟩
    let pb : FieldPoint M.obj := ⟨b.S, b.isSpecOfField, pt M.obj bM.x⟩
    let toPts : StackPoints (ofAlgSpace M) → Points M.obj :=
      Quot.lift (fun c => Points.mk
        (⟨c.S, c.isSpecOfField, pt M.obj c.x⟩ : FieldPoint M.obj)) (by
          rintro c d ⟨L, hL, i, j, ⟨e⟩⟩
          exact Points.sound ⟨L, hL, i, j, hom_eq M.obj e.hom⟩)
    have hPts : Points.mk pa = Points.mk pb := by
      have h := congrArg toPts hTargets
      simpa [toPts, pa, pb, aM, bM] using h
    obtain ⟨L₀, hL₀, i₀, j₀, hval⟩ := points_mk_eq_iff.mp hPts
    obtain ⟨K, hK, ⟨eL⟩⟩ := (IsSpecOfField.iff L₀).mp hL₀
    let k := (K : Type u)
    letI : Field k := hK.toField
    let L := AlgebraicClosure k
    letI : Field L := inferInstance
    letI : IsAlgClosed L := AlgebraicClosure.isAlgClosed k
    let SL := Spec (CommRingCat.of L)
    let ρ : SL ⟶ Spec K := Spec.map (CommRingCat.ofHom (algebraMap k L))
    let l : SL ⟶ L₀ := ρ ≫ eL.inv
    let i : SL ⟶ a.S := l ≫ i₀
    let j : SL ⟶ b.S := l ≫ j₀
    let hSL : IsSpecOfField SL := IsSpecOfField.ofSpec (CommRingCat.of L) (Field.toIsField L)
    let xa := (Y.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x
    let xb := (Y.X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x
    have hvalL : M.obj.map i.op pa.x = M.obj.map j.op pb.x := by
      have h := congrArg (fun x => M.obj.map l.op x) hval
      simpa [i, j, l, ρ] using h
    have hnatA₁ : pt M.obj ((π.app ⟨op SL⟩).toFunctor.obj xa) =
        pt M.obj (((ofAlgSpace M).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
          ((π.app ⟨op a.S⟩).toFunctor.obj a.x)) := by
      simpa [xa] using hom_eq M.obj (((Cat.Hom.toNatIso (π.naturality i.op.toLoc)).app a.x).hom)
    have hnatA₂ : pt M.obj (((ofAlgSpace M).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
        ((π.app ⟨op a.S⟩).toFunctor.obj a.x)) = M.obj.map i.op pa.x := by
      change pt M.obj
        (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} M.obj).map i.op.toLoc).toFunctor.obj
          ((π.app ⟨op a.S⟩).toFunctor.obj a.x)) = M.obj.map i.op pa.x
      simpa [pa] using pt_map (F := M.obj) (g := i) (M := (π.app ⟨op a.S⟩).toFunctor.obj a.x)
    have hnatA := hnatA₁.trans hnatA₂
    have hnatB₁ : pt M.obj ((π.app ⟨op SL⟩).toFunctor.obj xb) =
        pt M.obj (((ofAlgSpace M).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
          ((π.app ⟨op b.S⟩).toFunctor.obj b.x)) := by
      simpa [xb] using hom_eq M.obj (((Cat.Hom.toNatIso (π.naturality j.op.toLoc)).app b.x).hom)
    have hnatB₂ : pt M.obj (((ofAlgSpace M).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
        ((π.app ⟨op b.S⟩).toFunctor.obj b.x)) = M.obj.map j.op pb.x := by
      change pt M.obj
        (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} M.obj).map j.op.toLoc).toFunctor.obj
          ((π.app ⟨op b.S⟩).toFunctor.obj b.x)) = M.obj.map j.op pb.x
      simpa [pb] using pt_map (F := M.obj) (g := j) (M := (π.app ⟨op b.S⟩).toFunctor.obj b.x)
    have hnatB := hnatB₁.trans hnatB₂
    have hpi : pt M.obj ((π.app ⟨op SL⟩).toFunctor.obj xa) =
        pt M.obj ((π.app ⟨op SL⟩).toFunctor.obj xb) := by
      rw [hnatA, hnatB]
      exact hvalL
    obtain ⟨e⟩ := hGeom.nonempty_iso_obj L hpi
    have hsource : StackPoints.mk a = StackPoints.mk b :=
      StackPoints.mk_eq_of_pullback_iso a.isSpecOfField b.isSpecOfField hSL i j e
    exact (ha.symm.trans hsource).trans hb
  exact ⟨hInj, hSurj⟩

end HodgeAtoms.Stack
