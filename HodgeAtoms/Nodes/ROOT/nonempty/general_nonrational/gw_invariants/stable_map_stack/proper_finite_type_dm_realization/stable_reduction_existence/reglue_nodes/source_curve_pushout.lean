module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_finite_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_model_prestable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_split_normalization

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- The source-curve gluing step in regluing component models. It constructs the genus-zero
marked prestable family as a pushout of the component models along the node-branch sections. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout"]
theorem sourceCurvePushout {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {n : ℕ} (C : PointedPrestableFamily (Spec (.of K)) n)
    (hCgenus : GenusZero C.toBase) {m : ℕ}
    (ν : Fin m → (projectiveLine K ⟶ C.total))
    (hν : ∀ i, ν i ≫ C.toBase = projectiveLine K ↘ Spec (.of K))
    (hfin : ∀ i, IsFinite (ν i))
    (hsurj : ∀ x : C.total, ∃ i y, ν i y = x)
    (hinj : ∀ i i' y y', ν i y = ν i' y' → ν i y ∈ C.toBase.smoothLocus →
      i = i' ∧ y = y')
    (hopen : ∀ i, IsOpenImmersion ((ν i) ∣_ C.toBase.smoothLocus))
    (hbranch : ∀ i y, ν i y ∉ C.toBase.smoothLocus →
      ∃ p : Spec (.of K) ⟶ projectiveLine K,
        p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ ∧ y ∈ Set.range p)
    (N : Fin m → TauCeti.Model R K (projectiveLine K)
      (projectiveLine K ↘ Spec (.of K)))
    [∀ i, (N i).IsProper]
    (hnodal : ∀ i, AtWorstNodalOfRelativeDimensionOne (N i).toBase)
    (hspecial : ∀ i (p p' : Spec (.of K) ⟶ projectiveLine K)
      (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
      (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
      (¬ Set.range (p ≫ ν i) ⊆ C.toBase.smoothLocus ∨
        ∃ l, p ≫ ν i = C.marking l) →
      (¬ Set.range (p' ≫ ν i) ⊆ C.toBase.smoothLocus ∨
        ∃ l, p' ≫ ν i = C.marking l) →
      Set.range ((N i).extendSection p hp) ⊆ (N i).toBase.smoothLocus ∧
        (p ≠ p' → Disjoint (Set.range ((N i).extendSection p hp))
          (Set.range ((N i).extendSection p' hp')))) :
    ∃ (P : PointedPrestableFamily (Spec (.of R)) n)
      (ι : ∀ i, (N i).total ⟶ P.total)
      (e : P.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≅ C)
      (ιK : ∀ i, projectiveLine K ⟶
        (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).total),
      GenusZero P.toBase ∧
      (∀ i, ι i ≫ P.toBase = (N i).toBase) ∧
      (∀ i, (N i).genericι ≫ ι i =
        ιK i ≫ TauCeti.genericFiberι R K P.toBase) ∧
      (∀ i, ιK i ≫ e.hom.hom = ν i) ∧
      (∀ i j (p p' : Spec (.of K) ⟶ projectiveLine K)
        (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
        (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
        (hnode : p ≫ ν i = p' ≫ ν j) →
        (hni : ¬ Set.range (p ≫ ν i) ⊆ C.toBase.smoothLocus) →
        (hnj : ¬ Set.range (p' ≫ ν j) ⊆ C.toBase.smoothLocus) →
        (N i).extendSection p hp ≫ ι i = (N j).extendSection p' hp' ≫ ι j) ∧
      (∀ (Z : Scheme.{u}) (f g : C.total ⟶ Z),
        (∀ i, ν i ≫ f = ν i ≫ g) → f = g) ∧
      (∀ (Z : Scheme.{u}) (φ ψ : P.total ⟶ Z),
        (∀ i, ι i ≫ φ = ι i ≫ ψ) → φ = ψ) ∧
      (∀ (Z : Scheme.{u}) (f : ∀ i, (N i).total ⟶ Z),
        (∀ i j (p p' : Spec (.of K) ⟶ projectiveLine K)
          (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
          (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
          (hnode : p ≫ ν i = p' ≫ ν j) →
          (hni : ¬ Set.range (p ≫ ν i) ⊆ C.toBase.smoothLocus) →
          (hnj : ¬ Set.range (p' ≫ ν j) ⊆ C.toBase.smoothLocus) →
          (N i).extendSection p hp ≫ f i = (N j).extendSection p' hp' ≫ f j) →
        ∃ φ : P.total ⟶ Z, ∀ i, ι i ≫ φ = f i) := by
  classical
  obtain ⟨hdetectC, hdescC, hconnC, htreeC⟩ :=
    splitNormalizationPattern C hCgenus ν hν hfin hsurj hinj hopen hbranch
  haveI : ∀ i, PrestableFamily (N i).toBase :=
    fun i => (projectiveLineModelPrestableGenusZero (N i) (hnodal i)).1
  have hgencomp : ∀ i, GenusZero (N i).toBase :=
    fun i => (projectiveLineModelPrestableGenusZero (N i) (hnodal i)).2
  have h_cast_ext : ∀ (a b : Fin m) (h : a = b)
      (p : Spec (.of K) ⟶ projectiveLine K)
      (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _) (s0 : Spec (.of R)),
      eqToHom (congrArg (fun i => (N i).total) h) ((N a).extendSection p hp s0) =
        (N b).extendSection p hp s0 := by
    intro a b h p hp s0
    subst h
    simp
  have h_cast_cast : ∀ (a b : Fin m) (h : a = b)
      (p : Spec (.of K) ⟶ projectiveLine K)
      (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _) (s0 : Spec (.of R)),
      eqToHom (congrArg (fun i => (N i).total) h.symm)
        (eqToHom (congrArg (fun i => (N i).total) h) ((N a).extendSection p hp s0)) =
        (N a).extendSection p hp s0 := by
    intro a b h p hp s0
    subst h
    simp
  have hloop : ∀ (i : Fin m) (p p' : Spec (.of K) ⟶ projectiveLine K)
      (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
      (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
      p ≫ ν i = p' ≫ ν i →
      ¬ Set.range (p ≫ ν i) ⊆ C.toBase.smoothLocus →
      ¬ Set.range (p' ≫ ν i) ⊆ C.toBase.smoothLocus → p = p' := by
    intro i p p' hp hp' hnode hni hnj
    by_contra hne'
    obtain ⟨a, ha⟩ := htreeC K
      (fun a' b' q q' _ _ _ _ _ _ =>
        (if (a' = i ∧ q = p ∧ b' = i ∧ q' = p') then 1 else 0) -
          (if (b' = i ∧ q' = p ∧ a' = i ∧ q = p') then 1 else 0))
      (fun _ _ _ _ _ _ _ _ _ _ => (neg_sub _ _).symm)
    have h1 := ha i i p p' hp hp' hnode hni hnj (fun h => hne' h.2)
    rw [if_pos ⟨rfl, rfl, rfl, rfl⟩, if_neg (fun h => hne' h.2.1.symm), sub_self, sub_zero] at h1
    exact zero_ne_one h1
  set W : Type u := { d : Fin m × Fin m × (Spec (.of K) ⟶ projectiveLine K) ×
      (Spec (.of K) ⟶ projectiveLine K) //
    (d.2.2.1 ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _) ∧
    (d.2.2.2 ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _) ∧
    d.2.2.1 ≫ ν d.1 = d.2.2.2 ≫ ν d.2.1 ∧
    ¬ Set.range (d.2.2.1 ≫ ν d.1) ⊆ C.toBase.smoothLocus ∧
    ¬ Set.range (d.2.2.2 ≫ ν d.2.1) ⊆ C.toBase.smoothLocus ∧ d.1 < d.2.1 } with hWdef
  have hsW : ∀ w : W, (N w.1.1).extendSection w.1.2.2.1 w.2.1 ≫ (N w.1.1).toBase =
      𝟙 (Spec (.of R)) :=
    fun w => (N w.1.1).extendSection_toBase _ _
  have htW : ∀ w : W, (N w.1.2.1).extendSection w.1.2.2.2 w.2.2.1 ≫ (N w.1.2.1).toBase =
      𝟙 (Spec (.of R)) :=
    fun w => (N w.1.2.1).extendSection_toBase _ _
  have hneW : ∀ w : W, w.1.1 ≠ w.1.2.1 := fun w => ne_of_lt w.2.2.2.2.2.2
  have hsmoothW : ∀ w : W,
      Set.range ((N w.1.1).extendSection w.1.2.2.1 w.2.1) ⊆
        ((N w.1.1).toBase).smoothLocus ∧
      Set.range ((N w.1.2.1).extendSection w.1.2.2.2 w.2.2.1) ⊆
        ((N w.1.2.1).toBase).smoothLocus :=
    fun w => ⟨(hspecial w.1.1 w.1.2.2.1 w.1.2.2.1 w.2.1 w.2.1
        (Or.inl w.2.2.2.2.1) (Or.inl w.2.2.2.2.1)).1,
      (hspecial w.1.2.1 w.1.2.2.2 w.1.2.2.2 w.2.2.1 w.2.2.1
        (Or.inl w.2.2.2.2.2.1) (Or.inl w.2.2.2.2.2.1)).1⟩
  have hpartner : ∀ (i j k : Fin m) (p q q' : Spec (.of K) ⟶ projectiveLine K)
      (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
      (hq : q ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
      (hq' : q' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
      p ≫ ν i = q ≫ ν j → p ≫ ν i = q' ≫ ν k →
      ¬ Set.range (p ≫ ν i) ⊆ C.toBase.smoothLocus →
      ¬ Set.range (q ≫ ν j) ⊆ C.toBase.smoothLocus →
      ¬ Set.range (q' ≫ ν k) ⊆ C.toBase.smoothLocus →
      i ≠ j → i ≠ k → j = k ∧ q = q' := by
    intro i j k p q q' hp hq hq' hnode hnode' hn hnq hnq' hij hik
    have hjk : q ≫ ν j = q' ≫ ν k := hnode.symm.trans hnode'
    by_cases h : j = k
    · subst h
      exact ⟨rfl, hloop j q q' hq hq' hjk hnq hnq'⟩
    · exfalso
      obtain ⟨a, ha⟩ := htreeC K
        (fun i' j' p' r' _ _ _ _ _ _ =>
          (if i' = i ∧ p' = p ∧ j' = j ∧ r' = q then 1 else 0) -
            (if j' = i ∧ r' = p ∧ i' = j ∧ p' = q then 1 else 0))
        (fun _ _ _ _ _ _ _ _ _ _ => (neg_sub _ _).symm)
      have e1 := ha i j p q hp hq hnode hn hnq (fun h' => hij h'.1)
      have e2 := ha i k p q' hp hq' hnode' hn hnq' (fun h' => hik h'.1)
      have e3 := ha j k q q' hq hq' hjk hnq hnq' (fun h' => h h'.1)
      rw [if_pos ⟨rfl, rfl, rfl, rfl⟩, if_neg (fun h' => hij h'.1.symm), sub_zero] at e1
      rw [if_neg (fun h' => h h'.2.2.1.symm), if_neg (fun h' => hik h'.1.symm), sub_zero] at e2
      rw [if_neg (fun h' => hij h'.1.symm), if_neg (fun h' => hik h'.1.symm), sub_zero] at e3
      apply one_ne_zero (α := K)
      rw [← e1, sub_eq_zero.mp e3 |>.trans (sub_eq_zero.mp e2).symm, sub_self]
  have hkey : ∀ (i : Fin m) (p p' : Spec (.of K) ⟶ projectiveLine K)
      (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
      (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
      ¬ Set.range (p ≫ ν i) ⊆ C.toBase.smoothLocus →
      ¬ Set.range (p' ≫ ν i) ⊆ C.toBase.smoothLocus →
      (p = p' → False) →
      Disjoint (Set.range ((N i).extendSection p hp))
        (Set.range ((N i).extendSection p' hp')) :=
    fun i p p' hp hp' hn hn' hne => (hspecial i p p' hp hp' (Or.inl hn) (Or.inl hn')).2 hne
  have hdisjW :
      (∀ (i : Fin m) (w w' : W) (hw : w.1.1 = i) (hw' : w'.1.1 = i), w ≠ w' →
        Disjoint (Set.range ((N w.1.1).extendSection w.1.2.2.1 w.2.1 ≫
            eqToHom (congrArg (fun i => (N i).total) hw)))
          (Set.range ((N w'.1.1).extendSection w'.1.2.2.1 w'.2.1 ≫
            eqToHom (congrArg (fun i => (N i).total) hw')))) ∧
      (∀ (i : Fin m) (w w' : W) (hw : w.1.1 = i) (hw' : w'.1.2.1 = i),
        Disjoint (Set.range ((N w.1.1).extendSection w.1.2.2.1 w.2.1 ≫
            eqToHom (congrArg (fun i => (N i).total) hw)))
          (Set.range ((N w'.1.2.1).extendSection w'.1.2.2.2 w'.2.2.1 ≫
            eqToHom (congrArg (fun i => (N i).total) hw')))) ∧
      (∀ (i : Fin m) (w w' : W) (hw : w.1.2.1 = i) (hw' : w'.1.1 = i),
        Disjoint (Set.range ((N w.1.2.1).extendSection w.1.2.2.2 w.2.2.1 ≫
            eqToHom (congrArg (fun i => (N i).total) hw)))
          (Set.range ((N w'.1.1).extendSection w'.1.2.2.1 w'.2.1 ≫
            eqToHom (congrArg (fun i => (N i).total) hw')))) ∧
      (∀ (i : Fin m) (w w' : W) (hw : w.1.2.1 = i) (hw' : w'.1.2.1 = i), w ≠ w' →
        Disjoint (Set.range ((N w.1.2.1).extendSection w.1.2.2.2 w.2.2.1 ≫
            eqToHom (congrArg (fun i => (N i).total) hw)))
          (Set.range ((N w'.1.2.1).extendSection w'.1.2.2.2 w'.2.2.1 ≫
            eqToHom (congrArg (fun i => (N i).total) hw')))) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i w w' hw hw' hww'
      obtain ⟨⟨i1, j, p, q⟩, hp, hq, hnode, hn, hnq, hlt⟩ := w
      obtain ⟨⟨i2, k, p', q'⟩, hp', hq', hnode', hn', hnq', hlt'⟩ := w'
      change i1 = i at hw
      change i2 = i at hw'
      subst hw
      subst hw'
      simp only [eqToHom_refl, Category.comp_id]
      refine hkey _ p p' hp hp' hn hn' (fun h => ?_)
      subst h
      obtain ⟨h1, h2⟩ := hpartner _ j k p q q' hp hq hq' hnode hnode' hn hnq hnq'
        (ne_of_lt hlt) (ne_of_lt hlt')
      subst h1
      subst h2
      exact hww' rfl
    · intro i w w' hw hw'
      obtain ⟨⟨i1, j, p, q⟩, hp, hq, hnode, hn, hnq, hlt⟩ := w
      obtain ⟨⟨k, i2, q', p'⟩, hq', hp', hnode', hnq', hn', hlt'⟩ := w'
      change i1 = i at hw
      change i2 = i at hw'
      subst hw
      subst hw'
      simp only [eqToHom_refl, Category.comp_id]
      refine hkey _ p p' hp hp' hn hn' (fun h => ?_)
      subst h
      obtain ⟨h1, -⟩ := hpartner _ j k p q q' hp hq hq' hnode hnode'.symm hn hnq hnq'
        (ne_of_lt hlt) (ne_of_gt hlt')
      subst h1
      exact lt_asymm hlt hlt'
    · intro i w w' hw hw'
      obtain ⟨⟨j, i1, q, p⟩, hq, hp, hnode, hnq, hn, hlt⟩ := w
      obtain ⟨⟨i2, k, p', q'⟩, hp', hq', hnode', hn', hnq', hlt'⟩ := w'
      change i1 = i at hw
      change i2 = i at hw'
      subst hw
      subst hw'
      simp only [eqToHom_refl, Category.comp_id]
      refine hkey _ p p' hp hp' hn hn' (fun h => ?_)
      subst h
      obtain ⟨h1, -⟩ := hpartner _ j k p q q' hp hq hq' hnode.symm hnode' hn hnq hnq'
        (ne_of_gt hlt) (ne_of_lt hlt')
      subst h1
      exact lt_asymm hlt hlt'
    · intro i w w' hw hw' hww'
      obtain ⟨⟨j, i1, q, p⟩, hq, hp, hnode, hnq, hn, hlt⟩ := w
      obtain ⟨⟨k, i2, q', p'⟩, hq', hp', hnode', hnq', hn', hlt'⟩ := w'
      change i1 = i at hw
      change i2 = i at hw'
      subst hw
      subst hw'
      simp only [eqToHom_refl, Category.comp_id]
      refine hkey _ p p' hp hp' hn hn' (fun h => ?_)
      subst h
      obtain ⟨h1, h2⟩ := hpartner _ j k p q q' hp hq hq' hnode.symm hnode'.symm hn hnq hnq'
        (ne_of_gt hlt) (ne_of_gt hlt')
      subst h1
      subst h2
      exact hww' rfl
  have hconnW : ∀ i j : Fin m, Relation.ReflTransGen
      (fun a b => ∃ w : W, (w.1.1 = a ∧ w.1.2.1 = b) ∨ (w.1.1 = b ∧ w.1.2.1 = a)) i j := by
    intro i j
    have h := hconnC i j
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _hab hstep ih =>
      obtain ⟨p, p', hp, hp', hnode, hni, hnj⟩ := hstep
      rename_i x y z
      by_cases hyz : y = z
      · subst hyz
        exact ih
      · rcases lt_or_gt_of_ne hyz with hlt | hlt
        · exact Relation.ReflTransGen.tail ih
            ⟨⟨⟨y, z, p, p'⟩, hp, hp', hnode, hni, hnj, hlt⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact Relation.ReflTransGen.tail ih
            ⟨⟨⟨z, y, p', p⟩, hp', hp, hnode.symm, hnj, hni, hlt⟩, Or.inr ⟨rfl, rfl⟩⟩
  have htreeW : ∀ (κ : Type u) [Field κ] (b : W → κ),
      ∃ a : Fin m → κ, ∀ w, a w.1.1 - a w.1.2.1 = b w := by
    intro κ _ b
    obtain ⟨a, ha⟩ := htreeC κ
      (fun i j p p' hp hp' hnode hni hnj _ =>
        if h : i < j then b ⟨⟨i, j, p, p'⟩, hp, hp', hnode, hni, hnj, h⟩
        else if h' : j < i then -b ⟨⟨j, i, p', p⟩, hp', hp, hnode.symm, hnj, hni, h'⟩
        else 0)
      (fun i j p p' hp hp' hnode hni hnj _ => by
        rcases lt_trichotomy i j with h | h | h
        · rw [dif_pos h, dif_neg h.not_gt, dif_pos h, neg_neg]
        · subst h
          simp only [lt_irrefl, dite_false, neg_zero]
        · rw [dif_neg h.not_gt, dif_pos h, dif_pos h])
    refine ⟨a, fun w => ?_⟩
    obtain ⟨⟨i, j, p, p'⟩, hp, hp', hnode, hni, hnj, hne⟩ := w
    have h1 := ha i j p p' hp hp' hnode hni hnj (fun h => ne_of_lt hne h.1)
    try dsimp only at h1
    rw [dif_pos hne] at h1
    exact h1
  haveI : ∀ w : W, IsClosedImmersion ((N w.1.1).extendSection w.1.2.2.1 w.2.1) :=
    fun w => TauCeti.Model.isClosedImmersion_extendSection _ _ _
  haveI : ∀ w : W, IsClosedImmersion ((N w.1.2.1).extendSection w.1.2.2.2 w.2.2.1) :=
    fun w => TauCeti.Model.isClosedImmersion_extendSection _ _ _
  haveI : Finite W := by
    refine Finite.of_injective (fun w : W => (w.1.1, w.1.2.1)) (fun w w' h => ?_)
    by_contra hne
    classical
    obtain ⟨a, ha⟩ := htreeW K (fun v => if v = w then 1 else 0)
    have h1 := ha w
    have h2 := ha w'
    obtain ⟨h3, h4⟩ := Prod.mk.inj h
    rw [if_pos rfl] at h1
    rw [if_neg (Ne.symm hne), ← h3, ← h4, h1] at h2
    exact one_ne_zero h2
  obtain ⟨Q, πQ, ι, hιclosed, hover, hident, hunique, hdesc, hbc⟩ :=
    finiteGlueQuotient (W := W) (fun i => (N i).total) (fun i => (N i).toBase)
      (fun w : W => w.1.1) (fun w : W => w.1.2.1)
      (fun w : W => (N w.1.1).extendSection w.1.2.2.1 w.2.1)
      (fun w : W => (N w.1.2.1).extendSection w.1.2.2.2 w.2.2.1)
      hsW htW hneW hdisjW
  have hm : Nonempty (Fin m) := by
    have hconn : ConnectedSpace ↥(pullback C.toBase (𝟙 (Spec (.of K)))) :=
      (inferInstance : GeometricallyConnected C.toBase).geometrically_connectedSpace (𝟙 (Spec (.of K)))
        (pullback.fst C.toBase (𝟙 (Spec (.of K)))) (pullback.snd C.toBase (𝟙 (Spec (.of K))))
        (IsPullback.of_hasPullback _ _)
    obtain ⟨q⟩ := hconn.toNonempty
    obtain ⟨i, -, -⟩ := hsurj (pullback.fst C.toBase (𝟙 (Spec (.of K))) q)
    exact ⟨i⟩
  obtain ⟨hprest, hgenQ, hsmoothQ, hinter⟩ :=
    gluePrestableGenusZero (fun i => (N i).total) (fun i => (N i).toBase) hgencomp hm
      (fun w : W => w.1.1) (fun w : W => w.1.2.1)
      (fun w : W => (N w.1.1).extendSection w.1.2.2.1 w.2.1)
      (fun w : W => (N w.1.2.1).extendSection w.1.2.2.2 w.2.2.1)
      hsW htW hsmoothW hdisjW hconnW htreeW Q πQ ι hover hident hdesc hunique
  have hmark : ∀ l : Fin n, ∃ (i : Fin m) (p : Spec (.of K) ⟶ projectiveLine K)
      (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _), p ≫ ν i = C.marking l := by
    intro l
    obtain ⟨i, y, hy⟩ := hsurj (C.marking l default)
    have hymem : ν i y ∈ C.toBase.smoothLocus := by
      rw [hy]
      exact C.range_marking_subset_smoothLocus l ⟨default, rfl⟩
    haveI : IsOpenImmersion ((ν i) ∣_ C.toBase.smoothLocus) := hopen i
    set gm : ((ν i) ⁻¹ᵁ C.toBase.smoothLocus).toScheme ⟶ C.total :=
      (ν i) ∣_ C.toBase.smoothLocus ≫ C.toBase.smoothLocus.ι with hgmdef
    have hgm : IsOpenImmersion gm := inferInstance
    have hgm_eq : gm = ((ν i) ⁻¹ᵁ C.toBase.smoothLocus).ι ≫ ν i :=
      morphismRestrict_ι (ν i) C.toBase.smoothLocus
    have hrange : Set.range (C.marking l) ⊆ Set.range gm := by
      rintro x ⟨s, rfl⟩
      have hs : s = default := Subsingleton.elim _ _
      subst hs
      refine ⟨⟨y, hymem⟩, ?_⟩
      rw [hgm_eq]
      show ν i y = C.marking l default
      exact hy
    refine ⟨i, IsOpenImmersion.lift gm (C.marking l) hrange ≫
      ((ν i) ⁻¹ᵁ C.toBase.smoothLocus).ι, ?_, ?_⟩
    · have hcomp : (IsOpenImmersion.lift gm (C.marking l) hrange ≫
          ((ν i) ⁻¹ᵁ C.toBase.smoothLocus).ι) ≫ ν i = C.marking l := by
        rw [Category.assoc, ← hgm_eq, IsOpenImmersion.lift_fac]
      rw [← hν i, ← Category.assoc, hcomp]
      exact C.marking_comp_toBase l
    · rw [Category.assoc, ← hgm_eq, IsOpenImmersion.lift_fac]
  choose iL pL hpL hpmL using hmark
  have hmarkcomp : ∀ l, ((N (iL l)).extendSection (pL l) (hpL l) ≫ ι (iL l)) ≫ πQ =
      𝟙 (Spec (.of R)) := by
    intro l
    rw [Category.assoc, hover (iL l)]
    exact TauCeti.Model.extendSection_toBase _ _ _
  have hmarkdisj : Pairwise (fun l l' =>
      Disjoint (Set.range ((N (iL l)).extendSection (pL l) (hpL l) ≫ ι (iL l)))
        (Set.range ((N (iL l')).extendSection (pL l') (hpL l') ≫ ι (iL l')))) := by
    intro l l' hll'
    refine Set.disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨s0, hs0⟩ := hx
    obtain ⟨s1, hs1⟩ := hx'
    have hEq : ι (iL l) ((N (iL l)).extendSection (pL l) (hpL l) s0) =
        ι (iL l') ((N (iL l')).extendSection (pL l') (hpL l') s1) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hs0, hs1]
    rcases hinter (iL l) (iL l') _ _ hEq with ⟨hii, hxy⟩ | ⟨w, hw1, hw2, s0w, hx1, hx2⟩ |
      ⟨w, hw1, hw2, s0w, hx1, hx2⟩
    · have hplne : pL l ≠ pL l' := by
        intro hpp
        have hmarkeq : C.marking l = C.marking l' := by
          rw [← hpmL l, ← hpmL l', hpp, hii]
        have hmem : C.marking l default ∈ Set.range (C.marking l') :=
          ⟨default, by rw [hmarkeq]⟩
        exact Set.disjoint_left.mp (C.pairwise_disjoint_range hll') ⟨default, rfl⟩ hmem
      have hdisj := (hspecial (iL l) (pL l) (pL l') (hpL l) (hpL l')
        (Or.inr ⟨l, hpmL l⟩) (Or.inr ⟨l', by rw [hii]; exact hpmL l'⟩)).2 hplne
      have hpt : (N (iL l)).extendSection (pL l') (hpL l') s1 =
          (N (iL l)).extendSection (pL l) (hpL l) s0 := by
        rw [← h_cast_ext _ _ hii.symm (pL l') (hpL l') s1, hxy]
        exact h_cast_cast _ _ hii (pL l) (hpL l) s0
      exact Set.disjoint_left.mp hdisj ⟨s0, rfl⟩ ⟨s1, hpt⟩
    · have hx1' : (N (iL l)).extendSection (pL l) (hpL l) s0 =
          (N (iL l)).extendSection w.1.2.2.1 w.2.1 s0w := by
        rw [hx1, Scheme.Hom.comp_apply]
        exact h_cast_ext _ _ hw1 _ _ _
      have hndw : ¬ Set.range (w.1.2.2.1 ≫ ν (iL l)) ⊆ C.toBase.smoothLocus := by
        have h0 := w.2.2.2.2.1
        rwa [hw1] at h0
      have hpne : pL l ≠ w.1.2.2.1 := by
        intro hpp
        apply hndw
        rw [← hpp, hpmL l]
        exact C.range_marking_subset_smoothLocus l
      have hdisj := (hspecial (iL l) (pL l) w.1.2.2.1 (hpL l) w.2.1
        (Or.inr ⟨l, hpmL l⟩) (Or.inl hndw)).2 hpne
      exact Set.disjoint_left.mp hdisj ⟨s0, rfl⟩ ⟨s0w, hx1'.symm⟩
    · have hx1' : (N (iL l)).extendSection (pL l) (hpL l) s0 =
          (N (iL l)).extendSection w.1.2.2.2 w.2.2.1 s0w := by
        rw [hx1, Scheme.Hom.comp_apply]
        exact h_cast_ext _ _ hw1 _ _ _
      have hndw : ¬ Set.range (w.1.2.2.2 ≫ ν (iL l)) ⊆ C.toBase.smoothLocus := by
        have h0 := w.2.2.2.2.2.1
        rwa [hw1] at h0
      have hpne : pL l ≠ w.1.2.2.2 := by
        intro hpp
        apply hndw
        rw [← hpp, hpmL l]
        exact C.range_marking_subset_smoothLocus l
      have hdisj := (hspecial (iL l) (pL l) w.1.2.2.2 (hpL l) w.2.2.1
        (Or.inr ⟨l, hpmL l⟩) (Or.inl hndw)).2 hpne
      exact Set.disjoint_left.mp hdisj ⟨s0, rfl⟩ ⟨s0w, hx1'.symm⟩
  have hmarksmooth : ∀ l,
      Set.range ((N (iL l)).extendSection (pL l) (hpL l) ≫ ι (iL l)) ⊆
        πQ.smoothLocus := by
    haveI : PrestableFamily πQ := hprest
    intro l y hy
    obtain ⟨s0, rfl⟩ := hy
    rw [Scheme.Hom.comp_apply]
    refine hsmoothQ (iL l) ((N (iL l)).extendSection (pL l) (hpL l) s0) ?_ ?_ ?_
    · exact (hspecial (iL l) (pL l) (pL l) (hpL l) (hpL l)
        (Or.inr ⟨l, hpmL l⟩) (Or.inr ⟨l, hpmL l⟩)).1 ⟨s0, rfl⟩
    · intro w hw s0' hEq
      have hEq' : (N (iL l)).extendSection (pL l) (hpL l) s0 =
          (N (iL l)).extendSection w.1.2.2.1 w.2.1 s0' := by
        rw [hEq, Scheme.Hom.comp_apply]
        exact h_cast_ext _ _ hw _ _ _
      have hndw : ¬ Set.range (w.1.2.2.1 ≫ ν (iL l)) ⊆ C.toBase.smoothLocus := by
        have h0 := w.2.2.2.2.1
        rwa [hw] at h0
      have hpne : pL l ≠ w.1.2.2.1 := by
        intro hpp
        apply hndw
        rw [← hpp, hpmL l]
        exact C.range_marking_subset_smoothLocus l
      exact Set.disjoint_left.mp ((hspecial (iL l) (pL l) w.1.2.2.1 (hpL l) w.2.1
        (Or.inr ⟨l, hpmL l⟩) (Or.inl hndw)).2 hpne) ⟨s0, rfl⟩ ⟨s0', hEq'.symm⟩
    · intro w hw s0' hEq
      have hEq' : (N (iL l)).extendSection (pL l) (hpL l) s0 =
          (N (iL l)).extendSection w.1.2.2.2 w.2.2.1 s0' := by
        rw [hEq, Scheme.Hom.comp_apply]
        exact h_cast_ext _ _ hw _ _ _
      have hndw : ¬ Set.range (w.1.2.2.2 ≫ ν (iL l)) ⊆ C.toBase.smoothLocus := by
        have h0 := w.2.2.2.2.2.1
        rwa [hw] at h0
      have hpne : pL l ≠ w.1.2.2.2 := by
        intro hpp
        apply hndw
        rw [← hpp, hpmL l]
        exact C.range_marking_subset_smoothLocus l
      exact Set.disjoint_left.mp ((hspecial (iL l) (pL l) w.1.2.2.2 (hpL l) w.2.2.1
        (Or.inr ⟨l, hpmL l⟩) (Or.inl hndw)).2 hpne) ⟨s0, rfl⟩ ⟨s0', hEq'.symm⟩
  haveI : PrestableFamily πQ := hprest
  set P : PointedPrestableFamily (Spec (.of R)) n :=
    { total := Q, toBase := πQ,
      marking := fun l => (N (iL l)).extendSection (pL l) (hpL l) ≫ ι (iL l),
      marking_comp_toBase := hmarkcomp, pairwise_disjoint_range := hmarkdisj,
      range_marking_subset_smoothLocus := hmarksmooth } with hPdef
  have hInvSnd : ∀ i, (N i).genericFiberIso.inv.left ≫
      pullback.snd ((N i).toBase) (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
      (projectiveLine K ↘ Spec (.of K)) :=
    fun i => Over.w ((N i).genericFiberIso.inv)
  have hHomSnd : ∀ i, (N i).genericFiberIso.hom.left ≫
      (projectiveLine K ↘ Spec (.of K)) =
      pullback.snd ((N i).toBase) (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
    fun i => Over.w ((N i).genericFiberIso.hom)
  have hInvHom : ∀ i, (N i).genericFiberIso.inv.left ≫
      (N i).genericFiberIso.hom.left = 𝟙 (projectiveLine K) := by
    intro i
    have h := congrArg (fun φ : Over.mk (projectiveLine K ↘ Spec (.of K)) ⟶
      Over.mk (projectiveLine K ↘ Spec (.of K)) => φ.left)
      (Iso.inv_hom_id (N i).genericFiberIso)
    simpa using h
  have hHomInv : ∀ i, (N i).genericFiberIso.hom.left ≫
      (N i).genericFiberIso.inv.left =
      𝟙 (pullback ((N i).toBase) (Spec.map (CommRingCat.ofHom (algebraMap R K)))) := by
    intro i
    have h := congrArg (fun φ : TauCeti.genericFiber R K (N i).toBase ⟶
      TauCeti.genericFiber R K (N i).toBase => φ.left)
      (Iso.hom_inv_id (N i).genericFiberIso)
    simpa using h
  have hgenfst' : ∀ i, (N i).genericι =
      (N i).genericFiberIso.inv.left ≫
      TauCeti.genericFiberι R K ((N i).toBase) :=
    fun i => TauCeti.Model.genericι_def _
  have hHomGen : ∀ i, (N i).genericFiberIso.hom.left ≫ (N i).genericι =
      pullback.fst ((N i).toBase) (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
    intro i
    rw [TauCeti.Model.genericι_def, ← Category.assoc, hHomInv i]
    exact Category.id_comp _
  have hident' : ∀ (i j : Fin m) (p p' : Spec (.of K) ⟶ projectiveLine K)
      (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
      (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
      p ≫ ν i = p' ≫ ν j →
      ¬ Set.range (p ≫ ν i) ⊆ C.toBase.smoothLocus →
      ¬ Set.range (p' ≫ ν j) ⊆ C.toBase.smoothLocus → i ≠ j →
      (N i).extendSection p hp ≫ ι i = (N j).extendSection p' hp' ≫ ι j := by
    intro i j p p' hp hp' hnode hni hnj hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hident ⟨⟨i, j, p, p'⟩, hp, hp', hnode, hni, hnj, hlt⟩
    · exact (hident ⟨⟨j, i, p', p⟩, hp', hp, hnode.symm, hnj, hni, hlt⟩).symm
  have hιKcompat : ∀ (i j : Fin m) (p p' : Spec (.of K) ⟶ projectiveLine K)
      (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
      (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
      p ≫ ν i = p' ≫ ν j →
      ¬ Set.range (p ≫ ν i) ⊆ C.toBase.smoothLocus →
      ¬ Set.range (p' ≫ ν j) ⊆ C.toBase.smoothLocus →
      p ≫ (fun i => pullback.lift ((N i).genericι ≫ ι i)
        (projectiveLine K ↘ Spec (.of K))
        (by rw [Category.assoc, hover i]; exact TauCeti.Model.genericι_toBase _)) i =
      p' ≫ (fun i => pullback.lift ((N i).genericι ≫ ι i)
        (projectiveLine K ↘ Spec (.of K))
        (by rw [Category.assoc, hover i]; exact TauCeti.Model.genericι_toBase _)) j := by
    intro i j p p' hp hp' hnode hni hnj
    by_cases hij : i = j
    · subst hij
      have hpp := hloop i p p' hp hp' hnode hni hnj
      subst hpp
      rfl
    · apply pullback.hom_ext
      · try dsimp only
        simp only [Category.assoc, pullback.lift_fst]
        rw [← Category.assoc p ((N i).genericι) (ι i),
          ← TauCeti.Model.specMap_extendSection (N i) p hp, Category.assoc,
          hident' i j p p' hp hp' hnode hni hnj hij,
          ← Category.assoc p' ((N j).genericι) (ι j),
          ← TauCeti.Model.specMap_extendSection (N j) p' hp', ← Category.assoc]
      · try dsimp only
        simp only [Category.assoc, pullback.lift_snd, hp, hp']
  obtain ⟨ψ, hψ⟩ := hdescC
    (pullback πQ (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (fun i => pullback.lift ((N i).genericι ≫ ι i)
      (projectiveLine K ↘ Spec (.of K))
      (by rw [Category.assoc, hover i]; exact TauCeti.Model.genericι_toBase _))
    hιKcompat
  have hliftproof : ∀ (i : Fin m) (p : Spec (.of K) ⟶ projectiveLine K)
      (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
      (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ (N i).extendSection p hp) ≫
        (N i).toBase =
      𝟙 (Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    intro i p hp
    rw [Category.assoc, TauCeti.Model.extendSection_toBase, Category.comp_id,
      Category.id_comp]
  have hsgkey : ∀ (i : Fin m) (p : Spec (.of K) ⟶ projectiveLine K)
      (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
      pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
        (N i).extendSection p hp) (𝟙 (Spec (.of K)))
        (hliftproof _ _ _) =
      p ≫ (N i).genericFiberIso.inv.left := by
    intro i p hp
    apply pullback.hom_ext
    · calc (pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
            (N i).extendSection p hp) (𝟙 (Spec (.of K)))
            (hliftproof _ _ _)) ≫
          pullback.fst ((N i).toBase) (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
          Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ (N i).extendSection p hp :=
        pullback.lift_fst _ _ _
        _ = p ≫ (N i).genericι := TauCeti.Model.specMap_extendSection _ _ _
        _ = p ≫ (((N i).genericFiberIso.inv.left ≫
            TauCeti.genericFiberι R K ((N i).toBase)) :
            projectiveLine K ⟶ (N i).total) := by rw [hgenfst' i]
        _ = (p ≫ (N i).genericFiberIso.inv.left) ≫
            pullback.fst ((N i).toBase)
            (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
          rw [Category.assoc]
    · calc (pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
            (N i).extendSection p hp) (𝟙 (Spec (.of K)))
            (hliftproof _ _ _)) ≫
          pullback.snd ((N i).toBase) (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
          𝟙 (Spec (.of K)) := pullback.lift_snd _ _ _
        _ = (p ≫ (N i).genericFiberIso.inv.left) ≫
            pullback.snd ((N i).toBase)
            (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
          rw [Category.assoc, hInvSnd i, hp]
  have hcompat : ∀ w : W,
      pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
        (N w.1.1).extendSection w.1.2.2.1 w.2.1) (𝟙 (Spec (.of K)))
        (hliftproof _ _ _) ≫
        ((N w.1.1).genericFiberIso.hom.left ≫ ν w.1.1) =
      pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
        (N w.1.2.1).extendSection w.1.2.2.2 w.2.2.1) (𝟙 (Spec (.of K)))
        (hliftproof _ _ _) ≫
        ((N w.1.2.1).genericFiberIso.hom.left ≫ ν w.1.2.1) := by
    intro w
    obtain ⟨⟨i, j, p, p'⟩, hp, hp', hnode, hni, hnj, hne⟩ := w
    calc
      pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
          (N i).extendSection p hp) (𝟙 (Spec (.of K)))
          (hliftproof _ _ _) ≫
          ((N i).genericFiberIso.hom.left ≫ ν i) = p ≫ ν i := by
        rw [hsgkey i p hp, Category.assoc,
          ← Category.assoc ((N i).genericFiberIso.inv.left)
            ((N i).genericFiberIso.hom.left) (ν i), hInvHom i]
        simp
      _ = p' ≫ ν j := by rw [hnode]
      _ = pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
          (N j).extendSection p' hp') (𝟙 (Spec (.of K)))
          (hliftproof _ _ _) ≫
          ((N j).genericFiberIso.hom.left ≫ ν j) := by
        rw [hsgkey j p' hp', Category.assoc,
          ← Category.assoc ((N j).genericFiberIso.inv.left)
            ((N j).genericFiberIso.hom.left) (ν j), hInvHom j]
        simp
  obtain ⟨hbcuniq, hbcdesc⟩ := hbc (Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (fun w => pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
      (N w.1.1).extendSection w.1.2.2.1 w.2.1) (𝟙 (Spec (.of K)))
      (hliftproof w.1.1 w.1.2.2.1 w.2.1))
    (fun w => pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
      (N w.1.2.1).extendSection w.1.2.2.2 w.2.2.1) (𝟙 (Spec (.of K)))
      (hliftproof w.1.2.1 w.1.2.2.2 w.2.2.1))
    (fun w => pullback.lift_fst _ _ _) (fun w => pullback.lift_fst _ _ _)
    (fun w => pullback.lift_snd _ _ _) (fun w => pullback.lift_snd _ _ _)
    (fun i => pullback.lift (pullback.fst ((N i).toBase)
      (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ ι i)
      (pullback.snd ((N i).toBase) (Spec.map (CommRingCat.ofHom (algebraMap R K))))
      (by simp [Category.assoc, hover i]))
    (fun i => pullback.lift_fst _ _ _) (fun i => pullback.lift_snd _ _ _)
  obtain ⟨φe, hφe⟩ := hbcdesc C.total
    (fun i => (N i).genericFiberIso.hom.left ≫ ν i) hcompat
  have hιKιT : ∀ i, (fun i => pullback.lift ((N i).genericι ≫ ι i)
        (projectiveLine K ↘ Spec (.of K))
        (by rw [Category.assoc, hover i]; exact TauCeti.Model.genericι_toBase _)) i =
      (N i).genericFiberIso.inv.left ≫
      (fun i => pullback.lift (pullback.fst ((N i).toBase)
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ ι i)
        (pullback.snd ((N i).toBase) (Spec.map (CommRingCat.ofHom (algebraMap R K))))
        (by simp [Category.assoc, hover i])) i := by
    intro i
    try dsimp only
    apply pullback.hom_ext
    · calc (pullback.lift ((N i).genericι ≫ ι i) (projectiveLine K ↘ Spec (.of K))
            (by rw [Category.assoc, hover i]; exact TauCeti.Model.genericι_toBase _)) ≫
          pullback.fst πQ (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
          (N i).genericι ≫ ι i := pullback.lift_fst _ _ _
        _ = ((N i).genericFiberIso.inv.left ≫
            TauCeti.genericFiberι R K ((N i).toBase)) ≫ ι i := by rw [hgenfst' i]
        _ = (N i).genericFiberIso.inv.left ≫
            (pullback.fst ((N i).toBase)
            (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ ι i) := by
          rw [Category.assoc]
        _ = ((N i).genericFiberIso.inv.left ≫
            pullback.lift (pullback.fst ((N i).toBase)
              (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ ι i)
              (pullback.snd ((N i).toBase)
              (Spec.map (CommRingCat.ofHom (algebraMap R K))))
              (by simp [Category.assoc, hover i])) ≫
            pullback.fst πQ (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
          rw [Category.assoc, pullback.lift_fst]
    · calc (pullback.lift ((N i).genericι ≫ ι i) (projectiveLine K ↘ Spec (.of K))
            (by rw [Category.assoc, hover i]; exact TauCeti.Model.genericι_toBase _)) ≫
          pullback.snd πQ (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
          (projectiveLine K ↘ Spec (.of K)) := pullback.lift_snd _ _ _
        _ = (N i).genericFiberIso.inv.left ≫
            pullback.snd ((N i).toBase)
            (Spec.map (CommRingCat.ofHom (algebraMap R K))) := (hInvSnd i).symm
        _ = ((N i).genericFiberIso.inv.left ≫
            pullback.lift (pullback.fst ((N i).toBase)
              (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ ι i)
              (pullback.snd ((N i).toBase)
              (Spec.map (CommRingCat.ofHom (algebraMap R K))))
              (by simp [Category.assoc, hover i])) ≫
            pullback.snd πQ (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
          rw [Category.assoc, pullback.lift_snd]
  have hHomιK : ∀ i, (N i).genericFiberIso.hom.left ≫
      (fun i => pullback.lift ((N i).genericι ≫ ι i)
        (projectiveLine K ↘ Spec (.of K))
        (by rw [Category.assoc, hover i]; exact TauCeti.Model.genericι_toBase _)) i =
      (fun i => pullback.lift (pullback.fst ((N i).toBase)
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ ι i)
        (pullback.snd ((N i).toBase) (Spec.map (CommRingCat.ofHom (algebraMap R K))))
        (by simp [Category.assoc, hover i])) i := by
    intro i
    try dsimp only
    apply pullback.hom_ext
    · calc
        ((N i).genericFiberIso.hom.left ≫
            pullback.lift ((N i).genericι ≫ ι i) (projectiveLine K ↘ Spec (.of K))
            (by rw [Category.assoc, hover i]; exact TauCeti.Model.genericι_toBase _)) ≫
          pullback.fst πQ (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
          (N i).genericFiberIso.hom.left ≫ ((N i).genericι ≫ ι i) := by
          rw [Category.assoc, pullback.lift_fst]
        _ = ((N i).genericFiberIso.hom.left ≫ (N i).genericι) ≫ ι i :=
          (Category.assoc _ _ _).symm
        _ = pullback.fst ((N i).toBase)
            (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ ι i := by
          rw [hHomGen i]
        _ = (pullback.lift (pullback.fst ((N i).toBase)
              (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ ι i)
              (pullback.snd ((N i).toBase)
              (Spec.map (CommRingCat.ofHom (algebraMap R K))))
              (by simp [Category.assoc, hover i])) ≫
            pullback.fst πQ (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
          (pullback.lift_fst _ _ _).symm
    · calc
        ((N i).genericFiberIso.hom.left ≫
            pullback.lift ((N i).genericι ≫ ι i) (projectiveLine K ↘ Spec (.of K))
            (by rw [Category.assoc, hover i]; exact TauCeti.Model.genericι_toBase _)) ≫
          pullback.snd πQ (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
          (N i).genericFiberIso.hom.left ≫ (projectiveLine K ↘ Spec (.of K)) := by
          rw [Category.assoc, pullback.lift_snd]
        _ = pullback.snd ((N i).toBase)
            (Spec.map (CommRingCat.ofHom (algebraMap R K))) := hHomSnd i
        _ = (pullback.lift (pullback.fst ((N i).toBase)
              (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ ι i)
              (pullback.snd ((N i).toBase)
              (Spec.map (CommRingCat.ofHom (algebraMap R K))))
              (by simp [Category.assoc, hover i])) ≫
            pullback.snd πQ (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
          (pullback.lift_snd _ _ _).symm
  have hιKφe : ∀ i, (fun i => pullback.lift ((N i).genericι ≫ ι i)
        (projectiveLine K ↘ Spec (.of K))
        (by rw [Category.assoc, hover i]; exact TauCeti.Model.genericι_toBase _)) i ≫
      φe = ν i := by
    intro i
    rw [hιKιT i, Category.assoc, hφe i]
    try dsimp only
    rw [← Category.assoc ((N i).genericFiberIso.inv.left)
      ((N i).genericFiberIso.hom.left) (ν i), hInvHom i]
    simp
  have hinv1 : ψ ≫ φe = 𝟙 C.total :=
    hdetectC C.total (ψ ≫ φe) (𝟙 C.total) (fun i => by
      rw [← Category.assoc, hψ i, hιKφe i, Category.comp_id])
  have hinv2 : φe ≫ ψ =
      𝟙 (pullback πQ (Spec.map (CommRingCat.ofHom (algebraMap R K)))) :=
    hbcuniq _ (φe ≫ ψ) (𝟙 _) (fun i => by
      rw [← Category.assoc, hφe i]
      try dsimp only
      rw [Category.assoc, hψ i, hHomιK i]
      simp)
  have he_over : φe ≫ C.toBase =
      pullback.snd πQ (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
    hbcuniq (Spec (.of K)) (φe ≫ C.toBase) _ (fun i => by
      rw [← Category.assoc, hφe i]
      try dsimp only
      rw [Category.assoc, hν i, hHomSnd i, pullback.lift_snd])
  have hmark' : ∀ l, (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).marking l =
      pL l ≫ (fun i => pullback.lift ((N i).genericι ≫ ι i)
        (projectiveLine K ↘ Spec (.of K))
        (by rw [Category.assoc, hover i]; exact TauCeti.Model.genericι_toBase _)) (iL l) := by
    intro l
    apply pullback.hom_ext
    · calc ((P.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).marking l) ≫
            pullback.fst πQ (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
          Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
          ((N (iL l)).extendSection (pL l) (hpL l) ≫ ι (iL l)) :=
        PointedPrestableFamily.pullback_marking_fst _ _ _
        _ = (pL l ≫ (fun i => pullback.lift ((N i).genericι ≫ ι i)
              (projectiveLine K ↘ Spec (.of K))
              (by rw [Category.assoc, hover i]; exact TauCeti.Model.genericι_toBase _)) (iL l)) ≫
            pullback.fst πQ (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
          try dsimp only
          rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
            TauCeti.Model.specMap_extendSection, Category.assoc]
    · calc ((P.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).marking l) ≫
            pullback.snd πQ (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
          𝟙 (Spec (.of K)) :=
        PointedPrestableFamily.pullback_marking_snd _ _ _
        _ = (pL l ≫ (fun i => pullback.lift ((N i).genericι ≫ ι i)
              (projectiveLine K ↘ Spec (.of K))
              (by rw [Category.assoc, hover i]; exact TauCeti.Model.genericι_toBase _)) (iL l)) ≫
            pullback.snd πQ (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
          try dsimp only
          rw [Category.assoc, pullback.lift_snd, hpL l]
  have he_mark : ∀ l, (P.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))).marking l ≫ φe = C.marking l := by
    intro l
    calc ((P.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).marking l) ≫ φe =
        (pL l ≫ (fun i => pullback.lift ((N i).genericι ≫ ι i)
          (projectiveLine K ↘ Spec (.of K))
          (by rw [Category.assoc, hover i]; exact TauCeti.Model.genericι_toBase _)) (iL l)) ≫ φe := by
          rw [hmark' l]; exact rfl
      _ = pL l ≫ ((fun i => pullback.lift ((N i).genericι ≫ ι i)
          (projectiveLine K ↘ Spec (.of K))
          (by rw [Category.assoc, hover i]; exact TauCeti.Model.genericι_toBase _)) (iL l) ≫ φe) :=
        Category.assoc _ _ _
      _ = pL l ≫ ν (iL l) := congrArg (pL l ≫ ·) (hιKφe (iL l))
      _ = C.marking l := hpmL l
  have hinv_over : ψ ≫ pullback.snd πQ (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
      C.toBase :=
    hdetectC (Spec (.of K)) _ C.toBase (fun i => by
      rw [← Category.assoc, hψ i]
      try dsimp only
      rw [pullback.lift_snd, hν i])
  have hinv_mark : ∀ l, C.marking l ≫ ψ =
      (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).marking l :=
    fun l => by
      rw [← hpmL l, Category.assoc, hψ (iL l)]
      exact (hmark' l).symm
  have hnodecl : ∀ (i j : Fin m) (p p' : Spec (.of K) ⟶ projectiveLine K)
      (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
      (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
      p ≫ ν i = p' ≫ ν j →
      ¬ Set.range (p ≫ ν i) ⊆ C.toBase.smoothLocus →
      ¬ Set.range (p' ≫ ν j) ⊆ C.toBase.smoothLocus →
      (N i).extendSection p hp ≫ ι i = (N j).extendSection p' hp' ≫ ι j := by
    intro i j p p' hp hp' hnode hni hnj
    by_cases hij : i = j
    · subst hij
      have hpp := hloop i p p' hp hp' hnode hni hnj
      subst hpp
      rfl
    · exact hident' i j p p' hp hp' hnode hni hnj hij
  have hdescP : ∀ (Z : Scheme.{u}) (f : ∀ i, (N i).total ⟶ Z),
      (∀ (i j : Fin m) (p p' : Spec (.of K) ⟶ projectiveLine K)
        (hp : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
        (hp' : p' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _),
        p ≫ ν i = p' ≫ ν j →
        ¬ Set.range (p ≫ ν i) ⊆ C.toBase.smoothLocus →
        ¬ Set.range (p' ≫ ν j) ⊆ C.toBase.smoothLocus →
        (N i).extendSection p hp ≫ f i = (N j).extendSection p' hp' ≫ f j) →
      ∃ φ : Q ⟶ Z, ∀ i, ι i ≫ φ = f i :=
    fun Z f hf => hdesc Z f (fun w => hf w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2
      w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2.1)
  refine ⟨P, ι, Iso.mk ⟨φe, he_over, he_mark⟩ ⟨ψ, hinv_over, hinv_mark⟩
    (PointedPrestableFamily.Hom.ext hinv2) (PointedPrestableFamily.Hom.ext hinv1),
    fun i => pullback.lift ((N i).genericι ≫ ι i)
      (projectiveLine K ↘ Spec (.of K))
      (by rw [Category.assoc, hover i]; exact TauCeti.Model.genericι_toBase _),
    hgenQ, hover, ?_, ?_, hnodecl, hdetectC, hunique, hdescP⟩
  · intro i
    try dsimp only
    exact (pullback.lift_fst _ _ _).symm
  · intro i
    exact hιKφe i

end HodgeAtoms.Stack
