module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

/-!
# The map of a smooth atlas on points is surjective

New-layer restatement (all schemes of a universe `u`, no base) of the old `smoothAtlas_pointOfScheme_surjective` (stated there
over schemes over `Spec ℂ` at universe 0).
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a stack in groupoids `X` on all schemes and a smooth atlas `A : h_U ⟶ X`, the map
`|U| → |X|`, `s ↦ pointOfScheme X U A s`, is surjective (Stacks, Tag 04XE). -/
@[blueprint "def.stack_layer.users.dm_realization.child4"]
theorem smoothAtlas_pointOfScheme_surjective (X : StackInGroupoids.{u})
    (A : SmoothAtlas X.toSchPseudofunctor) :
    Function.Surjective
      (fun s : A.U => dmFiniteTypeProperStacks.pointOfScheme X A.U A.map s) := by
  intro p
  induction p using Quot.ind with
  | _ a =>
    rcases a with ⟨S, hS, x⟩
    let t : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor :=
      pointTrans X.toSchPseudofunctor S x
    obtain ⟨R, π, hsurj⟩ := A.isSurjective.2.2 S t
    let g : π.U ⟶ S := yoneda.preimage (π.a ≫ R.toBase)
    have hg : Surjective g := hsurj
    have hS_ne : Nonempty S := by
      rcases hS with ⟨K, hK, ⟨e⟩⟩
      let _ : Field K := hK.toField
      exact ⟨e.inv ⟨⊥, Ideal.isPrime_bot⟩⟩
    obtain ⟨s₀⟩ := hS_ne
    obtain ⟨w, _⟩ := hg.surj s₀
    let fU : π.U ⟶ A.U := yoneda.preimage (π.a ≫ R.toSource)
    refine ⟨fU w, ?_⟩
    let L : Scheme.{u} := Spec (π.U.residueField w)
    have hL : IsSpecOfField L := ⟨π.U.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let cw : L ⟶ π.U := π.U.fromSpecResidueField w
    let i : L ⟶ Spec (A.U.residueField (fU w)) := Spec.map (fU.residueFieldMap w)
    let j : L ⟶ S := cw ≫ g
    refine Quot.sound ⟨L, hL, i, j, ⟨?_⟩⟩
    let idU : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op A.U)) :=
      show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩
    let yA : X.toSchPseudofunctor.obj (.mk (op A.U)) :=
      (A.map.app (.mk (op A.U))).toFunctor.obj idU
    let v₁ : (.mk (op A.U) : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶
        .mk (op (Spec (A.U.residueField (fU w)))) :=
      (A.U.fromSpecResidueField (fU w)).op.toLoc
    let v₂ : (.mk (op (Spec (A.U.residueField (fU w)))) : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶
        .mk (op L) :=
      i.op.toLoc
    have hv : v₁ ≫ v₂ = (cw ≫ fU).op.toLoc := by
      change (A.U.fromSpecResidueField (fU w)).op.toLoc ≫ i.op.toLoc = (cw ≫ fU).op.toLoc
      rw [← Quiver.Hom.comp_toLoc, ← op_comp, fU.SpecMap_residueFieldMap_fromSpecResidueField]
    let z : R.space.obj (op L) := (π.a.app (op L)) cw
    let P := (R.equiv (op L)).obj
      (show ULift.{u + 1} (Discrete (R.space.obj (op L))) from ⟨⟨z⟩⟩)
    have hPfst : ((schemeStack A.U).toSchPseudofunctor.map (cw ≫ fU).op.toLoc).toFunctor.obj idU =
        P.fst := by
      have h1 : pt (yoneda.obj A.U)
          (((schemeStack A.U).toSchPseudofunctor.map (cw ≫ fU).op.toLoc).toFunctor.obj idU) =
          cw ≫ fU :=
        (pt_map (yoneda.obj A.U) (cw ≫ fU) idU).trans (Category.comp_id (cw ≫ fU))
      have h2 : pt (yoneda.obj A.U) P.fst = cw ≫ fU := by
        change (R.toSource.app (op L)) ((π.a.app (op L)) cw) = cw ≫ fU
        have hcomp : ((π.a ≫ R.toSource).app (op L)) cw = ((yoneda.map fU).app (op L)) cw := by
          rw [yoneda.map_preimage]
        simpa using hcomp
      cases hP : P.fst with
      | up d =>
        cases d with
        | mk m =>
          cases hQ : ((schemeStack A.U).toSchPseudofunctor.map (cw ≫ fU).op.toLoc).toFunctor.obj idU with
          | up d' =>
            cases d' with
            | mk m' =>
              have hm : m' = m := by
                rw [hQ] at h1
                rw [hP] at h2
                exact h1.trans h2.symm
              subst hm
              rfl
    have hPsnd : pt (yoneda.obj S) P.snd = j := by
      change (R.toBase.app (op L)) ((π.a.app (op L)) cw) = cw ≫ g
      have hcomp : ((π.a ≫ R.toBase).app (op L)) cw = ((yoneda.map g).app (op L)) cw := by
        rw [yoneda.map_preimage]
      simpa using hcomp
    have e1 : (X.toSchPseudofunctor.map v₂).toFunctor.obj
          ((X.toSchPseudofunctor.map v₁).toFunctor.obj yA) ≅
        (X.toSchPseudofunctor.map (v₁ ≫ v₂)).toFunctor.obj yA :=
      ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp v₁ v₂)).app yA).symm
    have e2 : (X.toSchPseudofunctor.map (v₁ ≫ v₂)).toFunctor.obj yA ≅
        (X.toSchPseudofunctor.map (cw ≫ fU).op.toLoc).toFunctor.obj yA :=
      eqToIso (congrArg (fun u => (X.toSchPseudofunctor.map u).toFunctor.obj yA) hv)
    have e3 : (X.toSchPseudofunctor.map (cw ≫ fU).op.toLoc).toFunctor.obj yA ≅
        (A.map.app (.mk (op L))).toFunctor.obj
          (((schemeStack A.U).toSchPseudofunctor.map (cw ≫ fU).op.toLoc).toFunctor.obj idU) :=
      ((Cat.Hom.toNatIso (A.map.naturality (cw ≫ fU).op.toLoc)).app idU).symm
    have e4 : (A.map.app (.mk (op L))).toFunctor.obj
          (((schemeStack A.U).toSchPseudofunctor.map (cw ≫ fU).op.toLoc).toFunctor.obj idU) ≅
        (A.map.app (.mk (op L))).toFunctor.obj P.fst :=
      eqToIso (congrArg (A.map.app (.mk (op L))).toFunctor.obj hPfst)
    have e5 : (A.map.app (.mk (op L))).toFunctor.obj P.fst ≅
        (t.app (.mk (op L))).toFunctor.obj P.snd :=
      P.iso
    have e6 : (t.app (.mk (op L))).toFunctor.obj P.snd ≅
        (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj x :=
      eqToIso (congrArg (fun k : L ⟶ S => (X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj x) hPsnd)
    exact e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5 ≪≫ e6

end HodgeAtoms.Stack
