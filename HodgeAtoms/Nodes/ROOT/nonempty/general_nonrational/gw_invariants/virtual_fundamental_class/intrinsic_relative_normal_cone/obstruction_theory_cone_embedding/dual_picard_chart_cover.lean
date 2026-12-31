module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
import HodgeAtoms.Nodes.«def».chow.stack_points.eqvGen_rel_iff
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Joint surjectivity on scheme points, as in the perfect-amplitude hypothesis, implies
that every stack point is the scheme point of some chart at some point of its scheme. -/
theorem stackPoints_cover_of_schemePoint_cover {X : StackInGroupoids.{u}} {I : Type u}
    (Z : I → Scheme.{u})
    (q : ∀ i, (schemeStack (Z i)).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hcover : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor) (x : T),
      ∃ (i : I) (R : SpaceRep (q i) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x) :
    ∀ p : StackPoints X, ∃ (i : I) (z : Z i), StackPoints.ofScheme (q i) z = p := by
  intro p
  obtain ⟨a, rfl⟩ := StackPoints.exists_rep p
  obtain ⟨S, hS, x⟩ := a
  haveI : Subsingleton S := (isSpecOfField_subsingleton hS).1
  haveI : Nonempty S := (isSpecOfField_subsingleton hS).2
  set t : (schemeStack S).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    (StackInGroupoids.yonedaEquiv S X).inverse.obj x with ht
  obtain ⟨i, R, y, hy⟩ := hcover S t (Classical.arbitrary S)
  obtain ⟨b, rfl⟩ := Points.exists_rep y
  obtain ⟨L, hL, rL⟩ := b
  haveI : Subsingleton L := (isSpecOfField_subsingleton hL).1
  haveI : Nonempty L := (isSpecOfField_subsingleton hL).2
  haveI : ∀ c : FieldPoint (yoneda.obj S), Nonempty c.S :=
    fun c => (isSpecOfField_subsingleton c.isSpecOfField).2
  haveI : ∀ c : FieldPoint (yoneda.obj S), Subsingleton c.S :=
    fun c => (isSpecOfField_subsingleton c.isSpecOfField).1
  set gT : L ⟶ S := (R.toBase.app (op L) rL : L ⟶ S) with hgT
  set gZ : L ⟶ Z i := (R.toSource.app (op L) rL : L ⟶ Z i) with hgZ
  have h1 : ∀ {Y : Scheme.{u}} (s : (yoneda.obj S).obj (op Y)),
      yoneda.preimage (yonedaEquiv.symm s) = (s : Y ⟶ S) := by
    intro Y s
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    rfl
  have himg : ∀ {c d : FieldPoint (yoneda.obj S)} (h : Relation.EqvGen Points.Rel c d),
      ((yoneda.preimage (yonedaEquiv.symm c.x)) (Classical.arbitrary c.S)) =
        ((yoneda.preimage (yonedaEquiv.symm d.x)) (Classical.arbitrary d.S)) := by
    intro c d h
    induction h with
    | rel a b hab =>
      obtain ⟨M, hM, u, v, huv⟩ := hab
      haveI : Subsingleton M := (isSpecOfField_subsingleton hM).1
      haveI : Nonempty M := (isSpecOfField_subsingleton hM).2
      have huv' : u ≫ yoneda.preimage (yonedaEquiv.symm a.x) =
          v ≫ yoneda.preimage (yonedaEquiv.symm b.x) := by
        rw [h1, h1]
        exact huv
      calc ((yoneda.preimage (yonedaEquiv.symm a.x)) (Classical.arbitrary a.S))
          = ((u ≫ yoneda.preimage (yonedaEquiv.symm a.x)) (Classical.arbitrary M)) := by
            rw [Scheme.Hom.comp_apply, Subsingleton.elim (u (Classical.arbitrary M))
              (Classical.arbitrary a.S)]
        _ = ((v ≫ yoneda.preimage (yonedaEquiv.symm b.x)) (Classical.arbitrary M)) := by rw [huv']
        _ = ((yoneda.preimage (yonedaEquiv.symm b.x)) (Classical.arbitrary b.S)) := by
            rw [Scheme.Hom.comp_apply, Subsingleton.elim (v (Classical.arbitrary M))
              (Classical.arbitrary b.S)]
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  have ht0 : gT (Classical.arbitrary L) = Classical.arbitrary S := by
    have hy' : Points.mk ⟨L, hL, R.toBase.app (op L) rL⟩ =
        Points.mk ⟨Spec (S.residueField (Classical.arbitrary S)),
          ⟨S.residueField (Classical.arbitrary S), Field.toIsField _, ⟨Iso.refl _⟩⟩,
          S.fromSpecResidueField (Classical.arbitrary S)⟩ := by
      have h := hy
      rw [Points.map_mk] at h
      exact h
    have h := himg (Points.eqvGen_of_mk_eq hy')
    rw [h1, h1] at h
    rw [hgT]
    exact h.trans (S.fromSpecResidueField_apply (Classical.arbitrary S) _)
  refine ⟨i, gZ (Classical.arbitrary L), ?_⟩
  rw [← StackPoints.ofObj_app_schemeMap (q i) gZ (Classical.arbitrary L)]
  set cL := (R.equiv (op L)).obj
    (show ULift.{u + 1} (Discrete (R.space.obj (op L))) from ⟨⟨rL⟩⟩) with hcL
  have hf : cL.fst = (show ULift.{u + 1} (Discrete (L ⟶ Z i)) from ⟨⟨gZ⟩⟩) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (op L)).injective
    rw [hcL, ← SpaceRep.toSource_app]
    rfl
  have hs : cL.snd = (show ULift.{u + 1} (Discrete (L ⟶ S)) from ⟨⟨gT⟩⟩) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (op L)).injective
    rw [hcL]
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op L) (R.objOf rL).snd =
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op L)
        (show ULift.{u + 1} (Discrete (L ⟶ S)) from ⟨⟨gT⟩⟩)
    rw [← SpaceRep.toBase_app]
    rfl
  have hiso : ((q i).app ⟨op L⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (L ⟶ Z i)) from ⟨⟨gZ⟩⟩) ≅
      (t.app ⟨op L⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (L ⟶ S)) from ⟨⟨gT⟩⟩) := by
    have h := cL.iso
    rw [hf, hs] at h
    exact h
  have natIso : ∀ {V S' : Scheme.{u}}
      (ψ : (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) (g : S' ⟶ V),
      (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          ((ψ.app ⟨op V⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)) ≅
        (ψ.app ⟨op S'⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S' ⟶ V)) from ⟨⟨g⟩⟩) := fun {V S'} ψ g =>
    (Cat.Hom.toNatIso (ψ.naturality g.op.toLoc)).symm.app _ ≪≫
      (ψ.app ⟨op S'⟩).toFunctor.mapIso (eqToIso (by
        change (⟨⟨g ≫ 𝟙 V⟩⟩ : ULift.{u + 1} (Discrete (S' ⟶ V))) = ⟨⟨g⟩⟩; simp))
  have htx : (t.app ⟨op S⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩) ≅ x := by
    rw [ht]
    exact (StackInGroupoids.yonedaEquiv S X).counitIso.app x
  have hrelL : StackPoints.Rel
      (⟨L, hL, ((q i).app ⟨op L⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (L ⟶ Z i)) from ⟨⟨gZ⟩⟩)⟩ : StackFieldPoint
          X.toSchPseudofunctor)
      ⟨S, hS, x⟩ := by
    rw [StackPoints.rel_iff]
    exact ⟨L, hL, 𝟙 L, gT, ⟨((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨op L⟩)).app _).trans
      (hiso.trans ((natIso t gT).symm.trans
        ((X.toSchPseudofunctor.map gT.op.toLoc).toFunctor.mapIso htx)))⟩⟩
  have hrel1 : StackPoints.Rel
      (⟨Spec (L.residueField (Classical.arbitrary L)),
        ⟨L.residueField (Classical.arbitrary L), Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (X.toSchPseudofunctor.map (L.fromSpecResidueField (Classical.arbitrary L)).op.toLoc).toFunctor.obj
          (((q i).app ⟨op L⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (L ⟶ Z i)) from ⟨⟨gZ⟩⟩))⟩ : StackFieldPoint
          X.toSchPseudofunctor)
      (⟨L, hL, ((q i).app ⟨op L⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (L ⟶ Z i)) from ⟨⟨gZ⟩⟩)⟩ : StackFieldPoint
          X.toSchPseudofunctor) := by
    rw [StackPoints.rel_iff]
    exact ⟨Spec (L.residueField (Classical.arbitrary L)),
      ⟨L.residueField (Classical.arbitrary L), Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, L.fromSpecResidueField (Classical.arbitrary L),
      ⟨((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨op _⟩)).app _).trans (Iso.refl _)⟩⟩
  have hEq : Relation.EqvGen StackPoints.Rel
      (⟨Spec (L.residueField (Classical.arbitrary L)),
        ⟨L.residueField (Classical.arbitrary L), Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (X.toSchPseudofunctor.map (L.fromSpecResidueField (Classical.arbitrary L)).op.toLoc).toFunctor.obj
          (((q i).app ⟨op L⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (L ⟶ Z i)) from ⟨⟨gZ⟩⟩))⟩ : StackFieldPoint
          X.toSchPseudofunctor)
      ⟨S, hS, x⟩ := by
    apply Relation.EqvGen.trans
    · apply Relation.EqvGen.rel
      exact hrel1
    · apply Relation.EqvGen.rel
      exact hrelL
  exact StackPoints.mk_eq_mk.mpr hEq

end HodgeAtoms.Stack
