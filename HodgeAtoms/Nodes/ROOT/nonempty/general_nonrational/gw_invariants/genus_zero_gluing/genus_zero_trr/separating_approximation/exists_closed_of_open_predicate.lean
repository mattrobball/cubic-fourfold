module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.frames
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.reduced_closed_subset
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- An object predicate represented by opens on every test scheme cuts out the complement of a closed substack. -/
theorem exists_closed_of_open_predicate {Y : StackOver S₀} (hY : IsSeparatedDMFiniteType Y)
    (P : Y.X.toSchPseudofunctor.CoGrothendieck → Prop)
    (hP : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck, ∃ U : x.base.Opens, ∀ (y : Y.X.toSchPseudofunctor.CoGrothendieck) (f : y ⟶ x), P y ↔ ∀ t : y.base, f.base t ∈ U) :
    ∃ Z : ClosedSubstack Y.X, ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      (Z.openComplementObjects Y.X).prop ⟨op x.base⟩ x.fiber ↔ P x := by
  let F := Y.X.toSchPseudofunctor
  have hfield (x y : F.CoGrothendieck) (hx : IsSpecOfField x.base)
      (hy : IsSpecOfField y.base) (f : y ⟶ x) : P y ↔ P x := by
    obtain ⟨U, hU⟩ := hP x
    obtain ⟨l⟩ := (isSpecOfField_subsingleton hy).2
    have : Subsingleton x.base := (isSpecOfField_subsingleton hx).1
    rw [hU y f, hU x (𝟙 x)]
    exact ⟨fun h t => (Subsingleton.elim (f.base l) t) ▸ h l,
      fun h t => h (f.base t)⟩
  let O : Set (StackPoints Y.X) := by
    refine {q | ?_}
    unfold StackPoints at q
    refine Quot.lift (fun a : StackFieldPoint Y.X.toSchPseudofunctor => P ⟨a.S, a.x⟩) ?_ q
    intro a b h
    obtain ⟨L, hL, i, j, ⟨e⟩⟩ := h
    let z : F.CoGrothendieck := ⟨L, (F.map i.op.toLoc).toFunctor.obj a.x⟩
    exact propext ((hfield ⟨a.S, a.x⟩ z a.isSpecOfField hL ⟨i, 𝟙 _⟩).symm.trans
      (hfield ⟨b.S, b.x⟩ z b.isSpecOfField hL ⟨j, e.hom⟩))
  have ho : IsOpen O := by
    apply StackPoints.isOpen_iff_ofScheme.mpr
    intro T p
    let x : F.CoGrothendieck := ⟨T, (p.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
    obtain ⟨U, hU⟩ := hP x
    suffices StackPoints.ofScheme p ⁻¹' O = (U : Set T) by
      rw [this]
      exact U.isOpen
    ext t
    rw [Set.mem_preimage, StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
    let y : F.CoGrothendieck := ⟨Spec (T.residueField t),
      (F.map (T.fromSpecResidueField t).op.toLoc).toFunctor.obj x.fiber⟩
    simp only [O, Set.mem_ofPred_eq]
    change P y ↔ t ∈ U
    rw [hU y ⟨T.fromSpecResidueField t, 𝟙 _⟩]
    change (∀ l : Spec (T.residueField t), T.fromSpecResidueField t l ∈ U) ↔ _
    obtain ⟨l⟩ : Nonempty (Spec (T.residueField t)) := inferInstance
    exact ⟨fun h => (T.fromSpecResidueField_apply t l) ▸ h l,
      fun h m => (T.fromSpecResidueField_apply t m).symm ▸ h⟩
  obtain ⟨Z, hZ, -⟩ := exists_closedSubstack_reduced_of_isClosed Y hY Oᶜ ho.isClosed_compl
  refine ⟨Z, fun x => ?_⟩
  obtain ⟨U, hU⟩ := hP x
  have test (K : Type) [Field K] (f : Spec (.of K) ⟶ x.base) :
      (¬ Z.objects.prop ⟨op (Spec (.of K))⟩ ((F.map f.op.toLoc).toFunctor.obj x.fiber)) ↔
      ∀ l : Spec (.of K), f l ∈ U := by
    let a : StackFieldPoint F := ⟨Spec (.of K), IsSpecOfField.ofSpec _ (Field.toIsField _),
      (F.map f.op.toLoc).toFunctor.obj x.fiber⟩
    have h : Z.objects.prop ⟨op a.S⟩ a.x ↔ ¬ P ⟨a.S, a.x⟩ := by
      refine (hZ a).trans ?_
      rw [Set.mem_compl_iff]
      apply not_congr
      change (Quot.mk _ a : StackPoints Y.X) ∈ O ↔ _
      simp only [O]
      exact Iff.rfl
    exact (not_congr h).trans (not_not.trans (hU ⟨a.S, a.x⟩ ⟨f, 𝟙 _⟩))
  rw [hU x (𝟙 x)]
  constructor
  · intro h t
    obtain ⟨l⟩ : Nonempty (Spec (x.base.residueField t)) := inferInstance
    have ht := (test _ (x.base.fromSpecResidueField t)).mp
      (h _ (x.base.fromSpecResidueField t)) l
    exact (x.base.fromSpecResidueField_apply t l) ▸ ht
  · intro h K _ f
    exact (test K f).mpr (fun l => h (f l))

end HodgeAtoms.Stack
