module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
public import HodgeAtoms.Nodes.def.stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# Quasi-compact and quasi-separated morphisms of schemes, read on their stacks

New-layer restatement (schemes of a universe `u`, no base) of the old
`…dm_finite_type_proper_stacks.v1.qcqs_scheme_agreement` (stated there over `Spec ℂ` at universe
0; nothing in it uses the complex numbers).
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- For a morphism of schemes `g : X ⟶ T`, the affine-tested quasi-separatedness of
`h_g : h_X ⟶ h_T` is Mathlib's `QuasiSeparated g`, and every morphism of stacks `h_X ⟶ h_T`
with underlying morphism of presheaves `h_g` is quasi-compact, respectively quasi-separated,
exactly when `g` is quasi-compact, respectively quasi-separated. -/
@[blueprint "def.stack_layer.users.dm_realization.qcqs_scheme_agreement"]
theorem qcqs_scheme_agreement {X T : Scheme.{u}} (g : X ⟶ T) :
    (dmFiniteTypeProperStacks.IsQuasiSeparatedHom (yoneda.map g) ↔ QuasiSeparated g) ∧
    ∀ m : StackInGroupoids.Hom (schemeStack X) (schemeStack T),
      homOfStrongTrans m = yoneda.map g →
        (dmFiniteTypeProperStacks.IsQuasiCompactStackHom m ↔ QuasiCompact g) ∧
        (dmFiniteTypeProperStacks.IsQuasiSeparatedStackHom m ↔ QuasiSeparated g) := by
  have pcomp : ∀ {A B C : SchemePresheaf.{u}} (φ : A ⟶ B) (ψ : B ⟶ C) (x : Points A),
      Points.map (φ ≫ ψ) x = Points.map ψ (Points.map φ x) := by
    exact pointsMap_comp
  have pid : ∀ (A : SchemePresheaf.{u}) (x : Points A), Points.map (𝟙 A) x = x := by
    exact pointsMap_id
  have pcont : ∀ {A B : SchemePresheaf.{u}} (φ : A ⟶ B), Continuous (Points.map φ) := by
    intro A B φ
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
    rw [continuous_coinduced_dom]
    have h : (Points.map φ ∘ fun y => Points.map u (schemePoint U y)) =
        fun y => Points.map (u ≫ φ) (schemePoint U y) :=
      funext fun y => (pcomp u φ _).symm
    rw [h]
    exact continuous_iSup_rng (i := U)
      (continuous_iSup_rng (i := u ≫ φ) continuous_coinduced_rng)
  have phomeo : ∀ {A B : SchemePresheaf.{u}} (φ : A ⟶ B) [IsIso φ],
      IsHomeomorph (Points.map φ) := by
    intro A B φ _
    exact (Homeomorph.mk ⟨Points.map φ, Points.map (inv φ),
      fun x => by rw [← pcomp, IsIso.hom_inv_id, pid],
      fun x => by rw [← pcomp, IsIso.inv_hom_id, pid]⟩
      (pcont φ) (pcont (inv φ))).isHomeomorph
  have compactIso {A B : SchemePresheaf.{u}} (e : A ≅ B) :
      CompactSpace (Points A) ↔ CompactSpace (Points B) := by
    constructor
    · intro h
      exact @Homeomorph.compactSpace _ _ _ _ h ((phomeo e.hom).homeomorph)
    · intro h
      exact @Homeomorph.compactSpace _ _ _ _ h ((phomeo e.inv).homeomorph)
  have postcompPullbackIso {A B C D : SchemePresheaf.{u}} {f : A ⟶ C} {h : B ⟶ C}
      (e : C ≅ D) : pullback f h ≅ pullback (f ≫ e.hom) (h ≫ e.hom) := by
    let forward : pullback f h ⟶ pullback (f ≫ e.hom) (h ≫ e.hom) :=
      pullback.lift (pullback.fst f h) (pullback.snd f h)
        (by simpa [Category.assoc] using pullback.condition (f := f) (g := h))
    let backward : pullback (f ≫ e.hom) (h ≫ e.hom) ⟶ pullback f h :=
      pullback.lift (pullback.fst (f ≫ e.hom) (h ≫ e.hom))
        (pullback.snd (f ≫ e.hom) (h ≫ e.hom)) (by
          apply (cancel_mono e.hom).1
          simpa [Category.assoc] using
            pullback.condition (f := f ≫ e.hom) (g := h ≫ e.hom))
    refine ⟨forward, backward, ?_, ?_⟩
    · apply pullback.hom_ext <;>
        simp [forward, backward]
    · apply pullback.hom_ext <;>
        simp [forward, backward]
  let D : Scheme.{u} := pullback g g
  let d : X ⟶ D := pullback.diagonal g
  let e := PreservesPullback.iso yoneda g g
  have hd : yoneda.map (pullback.diagonal g) ≫
      (PreservesPullback.iso yoneda g g).hom = pullback.diagonal (yoneda.map g) := by
    apply pullback.hom_ext <;> simp [← Functor.map_comp]
  have nestedIso {S S' : Scheme.{u}}
      (s : yoneda.obj S ⟶ pullback (yoneda.map g) (yoneda.map g))
      (t : S' ⟶ S) :
      ∃ (r : S ⟶ D),
        yoneda.map t ≫ s = yoneda.map (t ≫ r) ≫ e.hom ∧
        Nonempty (pullback (pullback.snd (pullback.diagonal (yoneda.map g)) s)
          (yoneda.map t) ≅ pullback (yoneda.map d) (yoneda.map (t ≫ r))) := by
    obtain ⟨r, hr⟩ := yoneda.map_surjective (s ≫ e.inv)
    have hs : s = yoneda.map r ≫ e.hom := by
      calc
        s = s ≫ (e.inv ≫ e.hom) := by simp
        _ = (s ≫ e.inv) ≫ e.hom := by simp [Category.assoc]
        _ = yoneda.map r ≫ e.hom := by rw [hr]
    have hcomp : yoneda.map t ≫ s = yoneda.map (t ≫ r) ≫ e.hom := by
      calc
        yoneda.map t ≫ s = yoneda.map t ≫ (yoneda.map r ≫ e.hom) := by rw [hs]
        _ = (yoneda.map t ≫ yoneda.map r) ≫ e.hom := by simp [Category.assoc]
        _ = yoneda.map (t ≫ r) ≫ e.hom := by rw [← Functor.map_comp]
    refine ⟨r, hcomp, ?_⟩
    refine ⟨(pullbackLeftPullbackSndIso (pullback.diagonal (yoneda.map g)) s
        (yoneda.map t)).trans ?_⟩
    exact (pullback.congrHom hd.symm hcomp).trans
      (postcompPullbackIso (f := yoneda.map d) (h := yoneda.map (t ≫ r)) e).symm
  have hqsQC :
      dmFiniteTypeProperStacks.IsQuasiSeparatedHom (yoneda.map g) ↔
        IsQuasiCompactHom (yoneda.map d) := by
    dsimp [dmFiniteTypeProperStacks, IsQuasiCompactHom]
    constructor
    · intro h S hS r
      let s : yoneda.obj S ⟶ pullback (yoneda.map g) (yoneda.map g) :=
        yoneda.map r ≫ e.hom
      have hp := h S hS s S hS (𝟙 S)
      obtain ⟨r', hcomp, eiso⟩ := nestedIso s (𝟙 S)
      have hr : r' = r := by
        apply Functor.map_injective yoneda
        apply (cancel_mono e.hom).1
        calc
          yoneda.map r' ≫ e.hom = yoneda.map (𝟙 S ≫ r') ≫ e.hom := by simp
          _ = yoneda.map (𝟙 S) ≫ s := hcomp.symm
          _ = yoneda.map r ≫ e.hom := by simp [s]
      have hcompact := (compactIso (Classical.choice eiso)).mp hp
      have hr' : 𝟙 S ≫ r' = r := by simp [hr]
      have eMap : pullback (yoneda.map d) (yoneda.map (𝟙 S ≫ r')) ≅
          pullback (yoneda.map d) (yoneda.map r) :=
        pullback.congrHom rfl (by rw [hr'])
      exact (compactIso eMap).mp hcompact
    · intro h S hS s S' hS' t
      obtain ⟨r, _, eiso⟩ := nestedIso s t
      exact (compactIso (Classical.choice eiso)).mpr (h S' hS' (t ≫ r))
  have hqcDiag : IsQuasiCompactHom (yoneda.map d) ↔ QuasiCompact d :=
    (scheme_agreement d).2.2.2.2.2.2.1
  have hqcScheme : IsQuasiCompactHom (yoneda.map g) ↔ QuasiCompact g :=
    (scheme_agreement g).2.2.2.2.2.2.1
  have hqsScheme :
      dmFiniteTypeProperStacks.IsQuasiSeparatedHom (yoneda.map g) ↔ QuasiSeparated g := by
    rw [hqsQC, quasiSeparated_iff]
    exact hqcDiag
  refine ⟨hqsScheme, ?_⟩
  intro m hm
  have hAgree := qcqs_algebraic_space_agreement (X := AlgSpace.ofScheme.obj X)
    (Y := AlgSpace.ofScheme.obj T) m
  have hQCtest :
      (∀ (S : Scheme.{u}) (_ : IsAffine S) (y : yoneda.obj S ⟶ yoneda.obj T),
        CompactSpace (Points (pullback (homOfStrongTrans m) y))) ↔
        IsQuasiCompactHom (yoneda.map g) := by
    rw [hm]
    dsimp [IsQuasiCompactHom]
    constructor
    · intro h S hS s
      exact h S hS (yoneda.map s)
    · intro h S hS y
      obtain ⟨s, rfl⟩ := yoneda.map_surjective y
      exact h S hS s
  have hQSclass :
      (∀ (S : Scheme.{u}) (_ : IsAffine S)
        (s : yoneda.obj S ⟶ pullback (homOfStrongTrans m) (homOfStrongTrans m)),
        IsQuasiCompactHom (pullback.snd (pullback.diagonal (homOfStrongTrans m)) s)) ↔
        dmFiniteTypeProperStacks.IsQuasiSeparatedHom (yoneda.map g) := by
    rw [hm]
    rfl
  exact ⟨hAgree.1.trans (hQCtest.trans hqcScheme),
    (hAgree.2.trans hQSclass).trans hqsScheme⟩

end HodgeAtoms.Stack
