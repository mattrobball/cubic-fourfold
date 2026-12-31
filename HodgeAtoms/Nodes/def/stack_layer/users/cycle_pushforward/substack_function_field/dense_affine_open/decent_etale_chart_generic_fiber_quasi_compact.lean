module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.decent_algebraic_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A scheme whose presheaf of points has a compact space of points is quasi-compact. -/
private theorem compactSpace_of_compactSpace_points (Y : Scheme.{u})
    (h : @CompactSpace (Points (yoneda.obj Y))
      (Points.instTopologicalSpace (yoneda.obj Y))) : CompactSpace Y := by
  classical
  have hfield : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
      Subsingleton.elim (e.hom a) (e.hom b)]
  let pt : ∀ a : FieldPoint (yoneda.obj Y), a.S := fun a =>
    Classical.choice (hfield a.isSpecOfField).2
  have hpt : ∀ (a : FieldPoint (yoneda.obj Y)) (s : a.S), s = pt a := fun a s =>
    (hfield a.isSpecOfField).1.elim _ _
  let r : Points (yoneda.obj Y) → Y := Points.lift (fun a => (show a.S ⟶ Y from a.x) (pt a)) (by
    rintro a b ⟨L, hL, i, j, h⟩
    obtain ⟨l⟩ := (hfield hL).2
    have h₀ : i ≫ a.x = j ≫ b.x := h
    have h' := congrArg (fun φ : L ⟶ Y => φ l) h₀
    simp only [Scheme.Hom.comp_apply] at h'
    dsimp only
    rw [← hpt a (i l), ← hpt b (j l), h'])
  have hr : ∀ (U : Scheme.{u}) (v : U ⟶ Y) (z : U),
      r (Points.map (yoneda.map v) (schemePoint U z)) = v z := by
    intro U v z
    simp only [r, schemePoint, Points.map_mk, Points.lift_mk]
    simp
  have hcont : Continuous r := by
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
    rw [continuous_coinduced_dom]
    obtain ⟨v, rfl⟩ := yoneda.map_surjective u
    have : (r ∘ fun y => Points.map (yoneda.map v) (schemePoint U y)) = v.base :=
      funext fun z => hr U v z
    rw [this]; exact v.base.hom.continuous
  have hleft : ∀ y, r (schemePoint Y y) = y := fun y => by
    have := hr Y (𝟙 Y) y
    rwa [yoneda.map_id, pointsMap_id] at this
  refine ⟨?_⟩
  have himg : r '' Set.univ = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨schemePoint Y y, trivial, hleft y⟩
  rw [← himg]
  exact isCompact_univ.image hcont

/-- Isomorphic presheaves have homeomorphic spaces of points. -/
private theorem compactSpace_points_of_iso {A B : SchemePresheaf.{u}} (e : A ≅ B)
    (h : @CompactSpace (Points A) (Points.instTopologicalSpace A)) :
    @CompactSpace (Points B) (Points.instTopologicalSpace B) := by
  have pcont : ∀ {A B : SchemePresheaf.{u}} (φ : A ⟶ B), Continuous (Points.map φ) := by
    intro A B φ
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
    rw [continuous_coinduced_dom]
    have h : (Points.map φ ∘ fun y => Points.map u (schemePoint U y)) =
        fun y => Points.map (u ≫ φ) (schemePoint U y) :=
      funext fun y => (pointsMap_comp u φ _).symm
    rw [h]
    exact continuous_iSup_rng (i := U)
      (continuous_iSup_rng (i := u ≫ φ) continuous_coinduced_rng)
  refine ⟨?_⟩
  have himg : Points.map e.hom '' Set.univ = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨Points.map e.inv y, trivial, by
      rw [← pointsMap_comp, e.inv_hom_id, pointsMap_id]⟩
  rw [← himg]
  exact isCompact_univ.image (pcont e.hom)

/-- Decency makes the generic fibre of the self-relation of an étale chart quasi-compact. -/
@[blueprint "decent_etale_chart_generic_fiber_quasi_compact"]
theorem decentEtaleChart_genericFiber_quasiCompact (M : AlgSpace.{u})
    (hDecent : decentAlgebraicSpace M) (U : Scheme.{u}) [IsIntegral U]
    (hU_aff : IsAffine U) (hU_ne : Nonempty U)
    (a : yoneda.obj U ⟶ M.obj) (ha : MorphismProperty.presheaf @Etale a) :
    QuasiCompact (Limits.pullback.snd (ha.rep.snd a)
      (U.fromSpecResidueField (genericPoint U))) := by
  classical
  let η : U := genericPoint U
  let K : Type u := U.residueField η
  let ι : Spec (U.residueField η) ⟶ U := U.fromSpecResidueField η
  -- The point `Spec κ(η) ⟶ M` as a morphism of stacks.
  let α : StackInGroupoids.Hom (schemeStack (Spec (.of K))) (ofAlgSpace M) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι ≫ a)
  have hqc : dmFiniteTypeProperStacks.IsQuasiCompactStackHom α :=
    hDecent _ K α ⟨schemePoint _ (Classical.choice inferInstance), rfl⟩
  have hcpt : CompactSpace (Points (Limits.pullback (yoneda.map ι ≫ a) a)) := by
    have := (qcqs_algebraic_space_agreement (X := AlgSpace.ofScheme.obj (Spec (.of K)))
      (Y := M) α).1.mp hqc U hU_aff a
    -- `homOfStrongTrans α` is definitionally `yoneda.map ι ≫ a`.
    exact this
  -- The scheme `P = (U ×_M U) ×_U Spec κ(η)` represents that presheaf pullback.
  let s := ha.rep.snd a
  have sq₁ : IsPullback (yoneda.map (Limits.pullback.fst s ι))
      (yoneda.map (Limits.pullback.snd s ι)) (yoneda.map s) (yoneda.map ι) :=
    (IsPullback.of_hasPullback s ι).map yoneda
  have sq₂ : IsPullback (yoneda.map (ha.rep.fst' a)) (yoneda.map s) a a :=
    ha.rep.isPullback' a
  have sq : IsPullback (yoneda.map (Limits.pullback.snd s ι))
      (yoneda.map (Limits.pullback.fst s ι) ≫ yoneda.map (ha.rep.fst' a))
      (yoneda.map ι ≫ a) a := by
    exact (sq₁.paste_horiz sq₂).flip
  have hP : CompactSpace ↥(Limits.pullback s ι) :=
    compactSpace_of_compactSpace_points _
      (compactSpace_points_of_iso sq.isoPullback.symm hcpt)
  exact quasiCompact_of_compactSpace _

end HodgeAtoms.Stack
