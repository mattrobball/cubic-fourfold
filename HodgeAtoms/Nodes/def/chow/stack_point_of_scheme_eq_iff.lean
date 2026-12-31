module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a morphism of stacks `f : h_W ⟶ X` and points `s₁ s₂` of the scheme `W`, the points
of `|X|` given by `s₁` and `s₂` agree exactly when some spectrum of a field `L` with a point `l`
has morphisms `t₁ t₂ : L ⟶ W` sending `l` to `s₁` and `s₂` whose images `f(t₁)`, `f(t₂)` are
isomorphic in the fibre of `X` over `L`. -/
@[blueprint "def.chow.stack_point_of_scheme_eq_iff"]
theorem StackPoints.ofScheme_eq_iff {W : Scheme.{u}} {X : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom (schemeStack W) X) (s₁ s₂ : W) :
    StackPoints.ofScheme f s₁ = StackPoints.ofScheme f s₂ ↔
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (l : L) (t₁ t₂ : L ⟶ W),
        t₁ l = s₁ ∧ t₂ l = s₂ ∧
          Nonempty ((f.app (.mk (op L))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (L ⟶ W)) from ⟨⟨t₁⟩⟩) ≅
            (f.app (.mk (op L))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (L ⟶ W)) from ⟨⟨t₂⟩⟩)) := by
  classical
  have hfield : ∀ {L : Scheme.{u}}, IsSpecOfField L → Subsingleton L ∧ Nonempty L := by
    intro L hL
    obtain ⟨K, hK, ⟨eK⟩⟩ := hL
    let _ := hK.toField
    let e : L ≅ Spec (CommRingCat.of K) := eK
    refine ⟨⟨fun x y => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e x, ← Scheme.hom_inv_apply e y,
      Subsingleton.elim (e.hom x) (e.hom y)]
  have heqv : ∀ {a b : StackFieldPoint X.toSchPseudofunctor},
      Relation.EqvGen StackPoints.Rel a b → StackPoints.Rel a b := by
    intro a b h
    induction h with
    | rel a b hab => exact hab
    | refl a =>
      exact StackPoints.rel_iff.mpr ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, ⟨Iso.refl _⟩⟩
    | symm a b _ ih =>
      obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp ih
      exact StackPoints.rel_iff.mpr ⟨L, hL, j, i, ⟨e.symm⟩⟩
    | trans a b c _ _ ihab ihbc =>
      exact StackPoints.rel_iff.mpr
        (StackPoints.rel_trans (StackPoints.rel_iff.mp ihab) (StackPoints.rel_iff.mp ihbc))
  have hmk : ∀ s : W, StackPoints.ofScheme f s = StackPoints.mk
      ⟨Spec (W.residueField s), ⟨W.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (X.toSchPseudofunctor.map (W.fromSpecResidueField s).op.toLoc).toFunctor.obj
          ((f.app (.mk (op W))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))⟩ := fun s => rfl
  have hpull : ∀ {S₁ S₂ : Scheme.{u}} (i : S₁ ⟶ S₂) (t : S₂ ⟶ W),
      ((schemeStack W).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S₂ ⟶ W)) from ⟨⟨t⟩⟩) =
        (show ULift.{u + 1} (Discrete (S₁ ⟶ W)) from ⟨⟨i ≫ t⟩⟩) := by
    intro S₁ S₂ i t
    rfl
  have hpull_id : ∀ {S' : Scheme.{u}} (t : S' ⟶ W),
      ((schemeStack W).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩) =
        (show ULift.{u + 1} (Discrete (S' ⟶ W)) from ⟨⟨t⟩⟩) := by
    intro S' t
    rw [hpull t (𝟙 W), Category.comp_id]
  constructor
  · intro h
    rw [hmk s₁, hmk s₂, StackPoints.mk_eq_mk] at h
    obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp (heqv h)
    obtain ⟨hsubL, hneL⟩ := hfield hL
    letI := hsubL
    letI := hneL
    refine ⟨L, hL, Classical.arbitrary L, i ≫ W.fromSpecResidueField s₁,
      j ≫ W.fromSpecResidueField s₂, ?_, ?_, ⟨?_⟩⟩
    · show W.fromSpecResidueField s₁ (i (Classical.arbitrary L)) = s₁
      exact W.fromSpecResidueField_apply s₁ _
    · show W.fromSpecResidueField s₂ (j (Classical.arbitrary L)) = s₂
      exact W.fromSpecResidueField_apply s₂ _
    · exact
        (f.app (.mk (op L))).toFunctor.mapIso (eqToIso (hpull i (W.fromSpecResidueField s₁))).symm ≪≫
        (Cat.Hom.toNatIso (f.naturality i.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (Spec (W.residueField s₁) ⟶ W)) from
            ⟨⟨W.fromSpecResidueField s₁⟩⟩) ≪≫
        (X.toSchPseudofunctor.map i.op.toLoc).toFunctor.mapIso
          ((f.app (.mk (op (Spec (W.residueField s₁))))).toFunctor.mapIso
            (eqToIso (hpull_id (W.fromSpecResidueField s₁))).symm ≪≫
           (Cat.Hom.toNatIso (f.naturality (W.fromSpecResidueField s₁).op.toLoc)).app
            (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)) ≪≫
        e ≪≫
        (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso (f.naturality (W.fromSpecResidueField s₂).op.toLoc)).symm.app
            (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩) ≪≫
           (f.app (.mk (op (Spec (W.residueField s₂))))).toFunctor.mapIso
            (eqToIso (hpull_id (W.fromSpecResidueField s₂)))) ≪≫
        (Cat.Hom.toNatIso (f.naturality j.op.toLoc)).symm.app
          (show ULift.{u + 1} (Discrete (Spec (W.residueField s₂) ⟶ W)) from
            ⟨⟨W.fromSpecResidueField s₂⟩⟩) ≪≫
        (f.app (.mk (op L))).toFunctor.mapIso (eqToIso (hpull j (W.fromSpecResidueField s₂)))
  · rintro ⟨L, hL, l, t₁, t₂, ht₁, ht₂, ⟨e⟩⟩
    obtain ⟨hsubL, _⟩ := hfield hL
    letI := hsubL
    have hL' := hL
    obtain ⟨K, hK, ⟨eK⟩⟩ := hL
    letI := hK.toField
    have hfact : ∀ (t : L ⟶ W) (s : W), t l = s →
        ∃ i : L ⟶ Spec (W.residueField s), i ≫ W.fromSpecResidueField s = t := by
      intro t s ht
      let t' : Spec (CommRingCat.of K) ⟶ W := eK.inv ≫ t
      have ht' : t' (IsLocalRing.closedPoint K) = s := by
        have h1 : eK.inv (IsLocalRing.closedPoint K) = l := Subsingleton.elim _ _
        show t (eK.inv (IsLocalRing.closedPoint K)) = s
        rw [h1, ht]
      subst ht'
      refine ⟨eK.hom ≫ Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo t')), ?_⟩
      have hdesc := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K W t'
      calc (eK.hom ≫ Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo t'))) ≫
              W.fromSpecResidueField (t' (IsLocalRing.closedPoint K))
          = eK.hom ≫ (Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo t')) ≫
              W.fromSpecResidueField (t' (IsLocalRing.closedPoint K))) := Category.assoc _ _ _
        _ = eK.hom ≫ t' := by rw [hdesc]
        _ = t := by
            show eK.hom ≫ eK.inv ≫ t = t
            rw [← Category.assoc, eK.hom_inv_id, Category.id_comp]
    obtain ⟨i₁, hi₁⟩ := hfact t₁ s₁ ht₁
    obtain ⟨i₂, hi₂⟩ := hfact t₂ s₂ ht₂
    have hobj₁ : (show ULift.{u + 1} (Discrete (L ⟶ W)) from
        ⟨⟨i₁ ≫ W.fromSpecResidueField s₁⟩⟩) =
        (show ULift.{u + 1} (Discrete (L ⟶ W)) from ⟨⟨t₁⟩⟩) :=
      congrArg (fun g : L ⟶ W => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (L ⟶ W)))) hi₁
    have hobj₂ : (show ULift.{u + 1} (Discrete (L ⟶ W)) from
        ⟨⟨i₂ ≫ W.fromSpecResidueField s₂⟩⟩) =
        (show ULift.{u + 1} (Discrete (L ⟶ W)) from ⟨⟨t₂⟩⟩) :=
      congrArg (fun g : L ⟶ W => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (L ⟶ W)))) hi₂
    rw [hmk s₁, hmk s₂]
    apply StackPoints.sound
    apply StackPoints.rel_iff.mpr
    refine ⟨L, hL', i₁, i₂, ⟨?_⟩⟩
    exact
      (X.toSchPseudofunctor.map i₁.op.toLoc).toFunctor.mapIso
        ((Cat.Hom.toNatIso (f.naturality (W.fromSpecResidueField s₁).op.toLoc)).symm.app
          (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩) ≪≫
         (f.app (.mk (op (Spec (W.residueField s₁))))).toFunctor.mapIso
          (eqToIso (hpull_id (W.fromSpecResidueField s₁)))) ≪≫
      (Cat.Hom.toNatIso (f.naturality i₁.op.toLoc)).symm.app
        (show ULift.{u + 1} (Discrete (Spec (W.residueField s₁) ⟶ W)) from
          ⟨⟨W.fromSpecResidueField s₁⟩⟩) ≪≫
      (f.app (.mk (op L))).toFunctor.mapIso
        (eqToIso (hpull i₁ (W.fromSpecResidueField s₁)) ≪≫ eqToIso hobj₁) ≪≫
      e ≪≫
      (f.app (.mk (op L))).toFunctor.mapIso
        ((eqToIso (hpull i₂ (W.fromSpecResidueField s₂)) ≪≫ eqToIso hobj₂).symm) ≪≫
      (Cat.Hom.toNatIso (f.naturality i₂.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (Spec (W.residueField s₂) ⟶ W)) from
          ⟨⟨W.fromSpecResidueField s₂⟩⟩) ≪≫
      (X.toSchPseudofunctor.map i₂.op.toLoc).toFunctor.mapIso
        ((f.app (.mk (op (Spec (W.residueField s₂))))).toFunctor.mapIso
          (eqToIso (hpull_id (W.fromSpecResidueField s₂))).symm ≪≫
         (Cat.Hom.toNatIso (f.naturality (W.fromSpecResidueField s₂).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))

end HodgeAtoms.Stack
