module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.clopen_substack_loci
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.open_image

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Open immersions covering each field point exactly once give a clopen partition. -/
@[blueprint "HodgeAtoms.Stack.conePartitionOfOpenCover"]
theorem conePartitionOfOpenCover {B : Scheme.{0}} (W : StackOver B) {ι : Type*}
    (M : ι → StackInGroupoids.{0}) (f : ∀ i, StackInGroupoids.Hom (M i) W.X)
    (ho : ∀ i, representableOpenImmersion W.X.toSchPseudofunctor (M i).toSchPseudofunctor (f i))
    (cover : ∀ (T : Scheme.{0}), IsSpecOfField T → ∀ w : W.X.toSchPseudofunctor.obj ⟨op T⟩,
      ∃ i y, Nonempty (((f i).app ⟨op T⟩).toFunctor.obj y ≅ w))
    (uniq : ∀ (T : Scheme.{0}), IsSpecOfField T → ∀ (i j : ι)
      (x : (M i).toSchPseudofunctor.obj ⟨op T⟩) (y : (M j).toSchPseudofunctor.obj ⟨op T⟩),
      Nonempty (((f i).app ⟨op T⟩).toFunctor.obj x ≅ ((f j).app ⟨op T⟩).toFunctor.obj y) → i = j) :
    ∃ part : ConePresentationPartition W ι, ∀ i (T : Scheme.{0})
      (w : W.X.toSchPseudofunctor.obj ⟨op T⟩),
      (∃ y, Nonempty (((f i).app ⟨op T⟩).toFunctor.obj y ≅ w)) ↔
        (part.piece i).objects.prop ⟨op T⟩ w := by
  classical
  let P : ι → W.X.toSchPseudofunctor.ObjectProperty := fun i =>
    { prop := fun U y => ∃ a : (M i).toSchPseudofunctor.obj U,
        Nonempty (((f i).app U).toFunctor.obj a ≅ y) }
  have hIso : ∀ i, (P i).IsClosedUnderIsomorphisms := fun i =>
    { isClosedUnderIsomorphisms := fun _ => ⟨fun e h => by
        obtain ⟨a, ⟨e₁⟩⟩ := h
        exact ⟨a, ⟨e₁ ≪≫ e⟩⟩⟩ }
  have hMap : ∀ i, (P i).IsClosedUnderMapObj := fun i =>
    { map_obj := fun {_X _Y} {_x} hM g => by
        obtain ⟨a, ⟨e₁⟩⟩ := hM
        refine ⟨(((M i).toSchPseudofunctor.map g).toFunctor).obj a, ⟨?_⟩⟩
        exact (Cat.Hom.toNatIso ((f i).naturality g)).app a ≪≫
          ((W.X.toSchPseudofunctor.map g).toFunctor).mapIso e₁ }
  have hWex : ∀ i (T : Scheme.{0}) (x : W.X.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ W' : T.Opens, ∀ (V : Scheme.{0}) (g : V ⟶ T),
        (P i).prop ⟨op V⟩ ((W.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ↔
          ∀ v : V, g v ∈ W' :=
    fun i T x => exists_opens_essImage_iff (f i) (ho i) T x
  have hClosed : ∀ i (T : Scheme.{0}) (x : W.X.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ W' : T.Opens, IsClosed (W' : Set T) ∧ ∀ (V : Scheme.{0}) (g : V ⟶ T),
        (P i).prop ⟨op V⟩ ((W.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ↔
          ∀ v : V, g v ∈ W' := by
    intro i T x
    choose W' hW' using fun j => hWex j T x
    have key : ∀ s : T, ∃ a : StackFieldPoint W.X.toSchPseudofunctor,
        ∀ j, s ∈ W' j ↔ (P j).prop ⟨op a.S⟩ a.x := by
      intro s
      let g : Spec (T.residueField s) ⟶ T := T.fromSpecResidueField s
      refine ⟨⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (W.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x⟩, fun j => ?_⟩
      have hg : ∀ v : Spec (T.residueField s), g v = s := fun v =>
        T.fromSpecResidueField_apply s v
      refine ⟨fun h => (hW' j _ g).mpr (fun v => ?_), fun h => ?_⟩
      · rw [hg v]
        exact h
      · obtain ⟨v⟩ : Nonempty (Spec (T.residueField s)) := inferInstance
        have h₁ := (hW' j _ g).mp h v
        rwa [hg v] at h₁
    have coverW : ∀ s : T, ∃ j, s ∈ W' j := by
      intro s
      obtain ⟨a, ha⟩ := key s
      obtain ⟨j, y, ⟨e⟩⟩ := cover a.S a.isSpecOfField a.x
      exact ⟨j, (ha j).mpr ⟨y, ⟨e⟩⟩⟩
    have disjW : ∀ s : T, ∀ j k, s ∈ W' j → s ∈ W' k → j = k := by
      intro s j k hj hk
      obtain ⟨a, ha⟩ := key s
      obtain ⟨yj, ⟨ej⟩⟩ := (ha j).mp hj
      obtain ⟨yk, ⟨ek⟩⟩ := (ha k).mp hk
      exact uniq a.S a.isSpecOfField j k yj yk ⟨ej ≪≫ ek.symm⟩
    refine ⟨W' i, ?_, fun V g => hW' i V g⟩
    have hc : (W' i : Set T)ᶜ = ⋃ j ∈ {j | j ≠ i}, (W' j : Set T) := by
      ext s
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, SetLike.mem_coe,
        exists_prop]
      refine ⟨fun h => ?_, fun ⟨j, hj, hs⟩ h => hj (disjW s j i hs h)⟩
      obtain ⟨j, hj⟩ := coverW s
      exact ⟨j, fun e => h (e ▸ hj), hj⟩
    rw [← isOpen_compl_iff, hc]
    exact isOpen_biUnion fun j _ => (W' j).isOpen
  have hpiece : ∀ i, ∃ Z : ClosedSubstack W.X, Z.objects = P i ∧
      representableOpenImmersion W.X.toSchPseudofunctor
        (Z.toStackOver W).X.toSchPseudofunctor (Z.inclusionOver W).left := by
    intro i
    haveI : (P i).IsClosedUnderIsomorphisms := hIso i
    haveI : (P i).IsClosedUnderMapObj := hMap i
    obtain ⟨hs, hCI, hRep⟩ := exists_isStack_isClosedImmersion_of_clopen_loci (P i) (hClosed i)
    refine ⟨⟨P i, hIso i, hMap i, hs, hCI⟩, rfl, ?_⟩
    exact hRep
  choose piece hObj hRep using hpiece
  refine ⟨{ piece := piece, isOpen := hRep, disjoint := ?_, covers := ?_ },
    fun i T w => ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro p hi hj
    obtain ⟨zi, hzi⟩ := hi
    obtain ⟨zj, hzj⟩ := hj
    induction zi using Quot.ind with
    | mk ai =>
      induction zj using Quot.ind with
      | mk aj =>
        have hpi : (Quot.mk _ ⟨ai.S, ai.isSpecOfField, ai.x.obj⟩ : StackPoints W.X) = p :=
          (pointsMap_mk ((piece i).inclusionOver W).left ai.S ai.isSpecOfField ai.x).symm.trans
            hzi
        have hpj : (Quot.mk _ ⟨aj.S, aj.isSpecOfField, aj.x.obj⟩ : StackPoints W.X) = p :=
          (pointsMap_mk ((piece j).inclusionOver W).left aj.S aj.isSpecOfField aj.x).symm.trans
            hzj
        have htrans := ClosedSubstack.mem_of_points_eq (piece i)
          ⟨aj.S, aj.isSpecOfField, aj.x.obj⟩ ⟨ai.S, ai.isSpecOfField, ai.x.obj⟩
          (hpi.trans hpj.symm).symm ai.x.property
        rw [hObj i] at htrans
        obtain ⟨yi, ⟨ei⟩⟩ := htrans
        have hpropj : (P j).prop ⟨op aj.S⟩ aj.x.obj := by
          rw [← hObj j]
          exact aj.x.property
        obtain ⟨yj, ⟨ej⟩⟩ := hpropj
        exact hij (uniq aj.S aj.isSpecOfField i j yi yj ⟨ei ≪≫ ej.symm⟩)
  · ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    induction p using Quot.ind with
    | mk a =>
      obtain ⟨i, y, ⟨e⟩⟩ := cover a.S a.isSpecOfField a.x
      refine ⟨i, Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, ?_⟩⟩, ?_⟩
      · rw [hObj i]
        exact ⟨y, ⟨e⟩⟩
      · exact pointsMap_mk ((piece i).inclusionOver W).left a.S a.isSpecOfField _
  · show (∃ y, Nonempty (((f i).app ⟨op T⟩).toFunctor.obj y ≅ w)) ↔
      (piece i).objects.prop ⟨op T⟩ w
    rw [hObj i]

end HodgeAtoms.Stack
