module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_prestable
public import HodgeAtoms.Nodes.def.curve_gluing.section_gluing_markings
import HodgeAtoms.Nodes.def.curve_gluing.section_gluing_markings.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A prestable family of curves is locally of finite presentation. -/
private theorem prestableFamily_locallyOfFinitePresentation {X S : Scheme.{u}} {f : X ⟶ S}
    (h : PrestableFamily f) : LocallyOfFinitePresentation f :=
  haveI := h
  haveI : SyntomicOfRelativeDimension 1 f := PrestableFamily.syntomic f
  SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 f

/-- A smooth point of one piece of a pushout along closed immersions, away from the glued locus,
is a smooth point of the pushout. -/
private theorem mem_smoothLocus_of_piece {S Z X Y W : Scheme.{u}} {i : Z ⟶ X} {j : Z ⟶ Y}
    {a : X ⟶ W} {b : Y ⟶ W} [IsClosedImmersion i] [IsClosedImmersion j]
    (h : IsPushout i j a b) {p : W ⟶ S} {f : X ⟶ S} (e : a ≫ p = f)
    (hp : LocallyOfFinitePresentation p) (hf : LocallyOfFinitePresentation f) {x : X}
    (hx : x ∈ f.smoothLocus) (hxi : x ∉ Set.range i) : a x ∈ p.smoothLocus := by
  subst e
  exact Stack.A7 h p x hx hxi

/-- The retained markings of the family glued along the last markings (the first `m` of `P`
followed by the first `n` of `Q`, as in `sectionGluingMarkings`) have pairwise disjoint images:
within each piece this is inherited from `P` and `Q`, and across the pieces the images can meet
only at the glued last marking, which no retained marking equals. Each retained marking lies in
the smooth locus of its own piece and differs from the glued marking, so it avoids the node and
lies in the smooth locus of the glued family over `S`. -/
@[blueprint "section_gluing_markings_smooth"]
theorem sectionGluingMarkings_smooth {S : Scheme.{u}} {m n : ℕ}
    (P : PointedPrestableFamily S (m + 1)) (Q : PointedPrestableFamily S (n + 1)) :
    haveI := sectionGluing_prestable P Q
    Pairwise (fun i j => Disjoint (Set.range (sectionGluingMarkings P Q i))
        (Set.range (sectionGluingMarkings P Q j))) ∧
      ∀ i, Set.range (sectionGluingMarkings P Q i) ⊆ (sectionGluingOver P Q).hom.smoothLocus := by
  have hprest := sectionGluing_prestable P Q
  have hpo : HasPushout (P.marking (Fin.last m)) (Q.marking (Fin.last n)) :=
    hasPushout_of_isClosedImmersion _ _
  have hpush : IsPushout (P.marking (Fin.last m)) (Q.marking (Fin.last n))
      (pushout.inl _ _) (pushout.inr _ _) := IsPushout.of_hasPushout _ _
  obtain ⟨hinl, hinr, hpb, -⟩ := Stack.pushoutBasic_A4 (S := S) hpush
  have ha : pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n)) ≫
      (sectionGluingOver P Q).hom = P.toBase := pushout.inl_desc _ _ _
  have hb : pushout.inr (P.marking (Fin.last m)) (Q.marking (Fin.last n)) ≫
      (sectionGluingOver P Q).hom = Q.toBase := pushout.inr_desc _ _ _
  have hπ : LocallyOfFinitePresentation (sectionGluingOver P Q).hom :=
    prestableFamily_locallyOfFinitePresentation hprest
  have hP : LocallyOfFinitePresentation P.toBase :=
    prestableFamily_locallyOfFinitePresentation P.prestableFamily
  have hQ : LocallyOfFinitePresentation Q.toBase :=
    prestableFamily_locallyOfFinitePresentation Q.prestableFamily
  have hneP : ∀ k : Fin m, k.castSucc ≠ Fin.last m := fun k => (Fin.castSucc_lt_last k).ne
  have hneQ : ∀ k : Fin n, k.castSucc ≠ Fin.last n := fun k => (Fin.castSucc_lt_last k).ne
  have hoffP : ∀ (k : Fin m) (s : S), P.marking k.castSucc s ∉
      Set.range (P.marking (Fin.last m)) := fun k s hs =>
    Set.disjoint_left.mp (P.pairwise_disjoint_range (hneP k)) ⟨s, rfl⟩ hs
  have hoffQ : ∀ (k : Fin n) (s : S), Q.marking k.castSucc s ∉
      Set.range (Q.marking (Fin.last n)) := fun k s hs =>
    Set.disjoint_left.mp (Q.pairwise_disjoint_range (hneQ k)) ⟨s, rfl⟩ hs
  have hcross : ∀ (i : Fin m) (j : Fin n) (s t : S),
      pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n))
          (P.marking i.castSucc s) ≠
        pushout.inr (P.marking (Fin.last m)) (Q.marking (Fin.last n))
          (Q.marking j.castSucc t) := fun i j s t h => by
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback hpb _ _ h
    exact hoffP i s ⟨z, hz⟩
  constructor
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [sectionGluingMarkings_castAdd, sectionGluingMarkings_castAdd] at ht
        replace ht : pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n))
            (P.marking j.castSucc t) =
          pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n))
            (P.marking i.castSucc s) :=
          (Scheme.Hom.comp_apply _ _ t).symm.trans (ht.trans (Scheme.Hom.comp_apply _ _ s))
        have hne : j.castSucc ≠ i.castSucc := fun h => hij (by
          rw [Fin.castSucc_injective _ h])
        exact Set.disjoint_left.mp (P.pairwise_disjoint_range hne) ⟨t, rfl⟩
          ⟨s, (hinl.isClosedEmbedding.injective ht).symm⟩
      | right j =>
        rw [sectionGluingMarkings_castAdd, sectionGluingMarkings_natAdd] at ht
        replace ht : pushout.inr (P.marking (Fin.last m)) (Q.marking (Fin.last n))
            (Q.marking j.castSucc t) =
          pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n))
            (P.marking i.castSucc s) :=
          (Scheme.Hom.comp_apply _ _ t).symm.trans (ht.trans (Scheme.Hom.comp_apply _ _ s))
        exact hcross i j s t ht.symm
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [sectionGluingMarkings_natAdd, sectionGluingMarkings_castAdd] at ht
        replace ht : pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n))
            (P.marking j.castSucc t) =
          pushout.inr (P.marking (Fin.last m)) (Q.marking (Fin.last n))
            (Q.marking i.castSucc s) :=
          (Scheme.Hom.comp_apply _ _ t).symm.trans (ht.trans (Scheme.Hom.comp_apply _ _ s))
        exact hcross j i t s ht
      | right j =>
        rw [sectionGluingMarkings_natAdd, sectionGluingMarkings_natAdd] at ht
        replace ht : pushout.inr (P.marking (Fin.last m)) (Q.marking (Fin.last n))
            (Q.marking j.castSucc t) =
          pushout.inr (P.marking (Fin.last m)) (Q.marking (Fin.last n))
            (Q.marking i.castSucc s) :=
          (Scheme.Hom.comp_apply _ _ t).symm.trans (ht.trans (Scheme.Hom.comp_apply _ _ s))
        have hne : j.castSucc ≠ i.castSucc := fun h => hij (by
          rw [Fin.castSucc_injective _ h])
        exact Set.disjoint_left.mp (Q.pairwise_disjoint_range hne) ⟨t, rfl⟩
          ⟨s, (hinr.isClosedEmbedding.injective ht).symm⟩
  · intro i
    rintro _ ⟨s, rfl⟩
    induction i using Fin.addCases with
    | left i =>
      rw [sectionGluingMarkings_castAdd]
      refine (congrArg (· ∈ _) (Scheme.Hom.comp_apply _ _ s)).mpr ?_
      exact mem_smoothLocus_of_piece hpush ha hπ hP
        (P.range_marking_subset_smoothLocus i.castSucc ⟨s, rfl⟩) (hoffP i s)
    | right i =>
      rw [sectionGluingMarkings_natAdd]
      refine (congrArg (· ∈ _) (Scheme.Hom.comp_apply _ _ s)).mpr ?_
      exact mem_smoothLocus_of_piece hpush.flip hb hπ hQ
        (Q.range_marking_subset_smoothLocus i.castSucc ⟨s, rfl⟩) (hoffQ i s)

end HodgeAtoms
