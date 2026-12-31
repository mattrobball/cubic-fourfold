module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The locally constant ranks of the pullbacks of `E` to all test schemes agree on each
connected component of the space of stack points of `X`, defining a unique rank on every
component. -/
@[blueprint "stack_bundle_rank_on_connected_components"]
theorem stackBundleRankOnConnectedComponents {X : StackInGroupoids.{u}}
    (E : StackFiniteLocallyFreeModule X) :
    ∃! r : ConnectedComponents (StackPoints X) → ℕ,
      ∀ (t : X.toSchPseudofunctor.CoGrothendieck) (s : t.base),
        r (ConnectedComponents.mk (StackPoints.ofObj t.fiber s)) = (E.pullback t).rank s := by
  have hfield : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
      Subsingleton.elim (e.hom a) (e.hom b)]
  have hrank : ∀ {y' y : X.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) (s : y'.base),
      (E.pullback y').rank s = (E.pullback y).rank (f.base s) := by
    intro y' y f s
    have h := FiniteLocallyFreeSheaf.rank_eq_of_iso
      ((ObjectProperty.ι _).mapIso (stackFiniteLocallyFree_trans E f))
    have hs := congrFun (congrArg DFunLike.coe h) s
    rw [FiniteLocallyFreeSheaf.rank_pullback_apply] at hs
    exact hs.symm
  let pt : ∀ a : StackFieldPoint X.toSchPseudofunctor, a.S :=
    fun a => Classical.choice (hfield a.isSpecOfField).2
  let fr : StackFieldPoint X.toSchPseudofunctor → ℕ :=
    fun a => (E.pullback ⟨a.S, a.x⟩).rank (pt a)
  have hfr : ∀ a, fr a = (E.pullback ⟨a.S, a.x⟩).rank (pt a) := fun a => rfl
  have hrel : ∀ a b : StackFieldPoint X.toSchPseudofunctor,
      StackPoints.Rel a b → fr a = fr b := by
    intro a b hab
    obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp hab
    haveI := (hfield a.isSpecOfField).1
    haveI := (hfield b.isSpecOfField).1
    haveI := (hfield hL).1
    let tL : L := Classical.choice (hfield hL).2
    let ca : X.toSchPseudofunctor.CoGrothendieck :=
      ⟨L, (X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x⟩
    let cb : X.toSchPseudofunctor.CoGrothendieck :=
      ⟨L, (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x⟩
    let fa : ca ⟶ ⟨a.S, a.x⟩ := { base := i, fiber := 𝟙 _ }
    let fb : cb ⟶ ⟨b.S, b.x⟩ := { base := j, fiber := 𝟙 _ }
    let fe : ca ⟶ cb :=
      ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor L).mapIso e).hom
    have step1 : fr a = (E.pullback ca).rank tL := by
      rw [hfr a]
      have h1 := hrank fa tL
      have h2 : fa.base tL = pt a := Subsingleton.elim _ _
      rw [h2] at h1
      exact h1.symm
    have step2 : (E.pullback ca).rank tL = (E.pullback cb).rank tL := hrank fe tL
    have step3 : (E.pullback cb).rank tL = fr b := by
      rw [hfr b]
      have h1 := hrank fb tL
      have h2 : fb.base tL = pt b := Subsingleton.elim _ _
      rw [h2] at h1
      exact h1
    exact step1.trans (step2.trans step3)
  let f0 : StackPoints X → ℕ := StackPoints.lift fr hrel
  have hf0mk : ∀ a, f0 (StackPoints.mk a) = fr a :=
    fun a => StackPoints.lift_mk fr hrel a
  have hidobj : ∀ {L : Scheme.{u}} (z : X.toSchPseudofunctor.obj (.mk (op L))),
      Nonempty ((X.toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.obj z ≅ z) := by
    intro L z
    refine ⟨{ hom := (X.toSchPseudofunctor.mapId (.mk (op L))).hom.toNatTrans.app z,
              inv := (X.toSchPseudofunctor.mapId (.mk (op L))).inv.toNatTrans.app z,
              hom_inv_id := ?_, inv_hom_id := ?_ }⟩
    · have h := congrArg (fun α => α.toNatTrans.app z)
        (X.toSchPseudofunctor.mapId (.mk (op L))).hom_inv_id
      simpa using h
    · have h := congrArg (fun α => α.toNatTrans.app z)
        (X.toSchPseudofunctor.mapId (.mk (op L))).inv_hom_id
      simpa using h
  have hkey : ∀ (t : X.toSchPseudofunctor.CoGrothendieck) (s : t.base),
      f0 (StackPoints.ofObj t.fiber s) = (E.pullback t).rank s := by
    intro t s
    have h1 : f0 (StackPoints.ofObj t.fiber s) =
        fr ⟨Spec (t.base.residueField s),
          ⟨t.base.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (X.toSchPseudofunctor.map
            (t.base.fromSpecResidueField s).op.toLoc).toFunctor.obj t.fiber⟩ := by
      rw [StackPoints.ofObj_eq_quot_mk]
      exact hf0mk _
    rw [h1, hfr]
    let fc : (⟨Spec (t.base.residueField s),
        (X.toSchPseudofunctor.map
          (t.base.fromSpecResidueField s).op.toLoc).toFunctor.obj t.fiber⟩ :
        X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨t.base, t.fiber⟩ :=
      { base := t.base.fromSpecResidueField s, fiber := 𝟙 _ }
    have h2 := hrank fc (pt ⟨Spec (t.base.residueField s),
      ⟨t.base.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (X.toSchPseudofunctor.map
        (t.base.fromSpecResidueField s).op.toLoc).toFunctor.obj t.fiber⟩)
    have h3 : fc.base (pt ⟨Spec (t.base.residueField s),
      ⟨t.base.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (X.toSchPseudofunctor.map
        (t.base.fromSpecResidueField s).op.toLoc).toFunctor.obj t.fiber⟩) = s :=
      Scheme.fromSpecResidueField_apply s _
    rw [h3] at h2
    exact h2
  have hf0 : Continuous f0 := by
    rw [continuous_def]
    intro s _
    rw [StackPoints.isOpen_iff_ofScheme]
    intro U p
    have heq : (StackPoints.ofScheme p) ⁻¹' (f0 ⁻¹' s) =
        (⇑(E.pullback (⟨U, (p.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)⟩ :
          X.toSchPseudofunctor.CoGrothendieck)).rank) ⁻¹' s := by
      ext y
      simp only [Set.mem_preimage]
      rw [StackPoints.ofScheme_eq_ofObj,
        hkey ⟨U, (p.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)⟩ y]
    rw [heq]
    exact (isOpen_discrete s).preimage (E.pullback _).rank.continuous
  refine ⟨hf0.connectedComponentsLift, ?_, ?_⟩
  · intro t s
    exact (hf0.connectedComponentsLift_apply_coe _).trans (hkey t s)
  · intro r' hr'
    funext c
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨a, rfl⟩ := StackPoints.exists_rep p
    have hofObj : StackPoints.ofObj a.x (pt a) = StackPoints.mk a := by
      rw [StackPoints.ofObj_eq_quot_mk]
      exact StackPoints.mk_eq_of_pullback_iso
        (⟨a.S.residueField (pt a), Field.toIsField _, ⟨Iso.refl _⟩⟩ :
          IsSpecOfField (Spec (a.S.residueField (pt a))))
        a.isSpecOfField
        (⟨a.S.residueField (pt a), Field.toIsField _, ⟨Iso.refl _⟩⟩ :
          IsSpecOfField (Spec (a.S.residueField (pt a))))
        (𝟙 _) (a.S.fromSpecResidueField (pt a)) (hidobj _).some
    have hR := hr' ⟨a.S, a.x⟩ (pt a)
    rw [hofObj] at hR
    exact hR.trans ((hf0.connectedComponentsLift_apply_coe _).trans (hf0mk a)).symm

end HodgeAtoms.Stack
