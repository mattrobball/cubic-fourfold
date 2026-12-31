module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.piecewise_bf_overlap
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero
public import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.Concepts.piecewise_bf_overlap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp_zero
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api.chow_proper_pushforward_def
import HodgeAtoms.Nodes.Concepts.clopen_substack_loci
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_pushforward_base_change
import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.two_cartesian_comp_full
import HodgeAtoms.Nodes.def.chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.def.chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_base_change.isTwoCartesianWithCell_identity
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

universe u

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

/-- Degree-preserving restriction along an open immersion. -/
def openChowRestriction {K : Type u} [Field K] {U X : StackOver (Spec (CommRingCat.of K))}
    (hU : DM U) (hX : DM X) (i : StackOver.Hom U X)
    (hi : representableOpenImmersion X.X.toSchPseudofunctor U.X.toSchPseudofunctor i.left)
    (k : ℤ) : rationalChowGroup X.X k →ₗ[ℚ] rationalChowGroup U.X k :=
  rationalChowReindex (Int.add_zero k) ∘ₗ
    rationalChowFlatPullback hU hX i (representableOpenImmersion_flat_pure_zero _ hi).1 0
      (representableOpenImmersion_flat_pure_zero _ hi).2 k

theorem openChowRestriction_apply {K : Type u} [Field K]
    {U X : StackOver (Spec (CommRingCat.of K))}
    (hU : DM U) (hX : DM X) (i : StackOver.Hom U X)
    (hi : representableOpenImmersion X.X.toSchPseudofunctor U.X.toSchPseudofunctor i.left)
    (k : ℤ) (z : rationalChowGroup X.X k) :
    openChowRestriction hU hX i hi k z =
      rationalChowReindex (Int.add_zero k)
        (rationalChowFlatPullback hU hX i (representableOpenImmersion_flat_pure_zero _ hi).1 0
          (representableOpenImmersion_flat_pure_zero _ hi).2 k z) := by
  simp only [openChowRestriction, LinearMap.comp_apply]

theorem openChowRestriction_push {K : Type u} [Field K]
    {Y Y' P P' : StackOver (Spec (CommRingCat.of K))}
    (hY : DM Y) (hY' : DM Y') (hP : DM P) (hP' : DM P')
    (g : StackOver.Hom Y' Y) (p : StackOver.Hom P Y) (p' : StackOver.Hom P' Y')
    (gp : StackOver.Hom P' P)
    (hg : representableOpenImmersion Y.X.toSchPseudofunctor Y'.X.toSchPseudofunctor g.left)
    (hgp : representableOpenImmersion P.X.toSchPseudofunctor P'.X.toSchPseudofunctor gp.left)
    (hp : IsProperMorphismDMStacks hP hY p) (hp' : IsProperMorphismDMStacks hP' hY' p')
    (hsq : IsTwoCartesian gp.left p'.left p.left g.left) (k : ℤ)
    (z : rationalChowGroup P.X k) :
    openChowRestriction hY' hY g hg k (chowProperPushforward K k hP hY p hp z) =
      chowProperPushforward K k hP' hY' p' hp' (openChowRestriction hP' hP gp hgp k z) := by
  have h := openImmersionPushforward_baseChange Y Y' P P' hY hY' hP hP' g p p' gp 0
    (representableOpenImmersion_flat_pure_zero _ hg).1
    (representableOpenImmersion_flat_pure_zero _ hg).2 hp hp'
    (representableOpenImmersion_flat_pure_zero _ hgp).1
    (representableOpenImmersion_flat_pure_zero _ hgp).2 hsq k k (Int.add_zero k) z
  rw [cast_eq_rationalChowReindex (Int.add_zero k), cast_eq_rationalChowReindex (Int.add_zero k)] at h
  exact h

/-- The self-intersection square of a closed substack. -/
theorem closedSubstack_self_isTwoCartesian {S : Scheme.{u}} {X : StackOver S}
    (Z : ClosedSubstack X.X) :
    IsTwoCartesian (𝟙 (Z.toStackOver X).toOver : StackOver.Hom _ _).left
      (𝟙 (Z.toStackOver X).toOver : StackOver.Hom _ _).left
      (Z.inclusionOver X).left (Z.inclusionOver X).left := by
  let v := (Z.inclusionOver X).left
  have h0 : IsTwoCartesian
      (A := (Z.toStackOver X).X) (B := (Z.toStackOver X).X) (C := (Z.toStackOver X).X)
      (D := (Z.toStackOver X).X)
      (𝟙 (Z.toStackOver X).X.toSchPseudofunctor) (𝟙 (Z.toStackOver X).X.toSchPseudofunctor)
      (𝟙 (Z.toStackOver X).X.toSchPseudofunctor) (𝟙 (Z.toStackOver X).X.toSchPseudofunctor) := by
    obtain ⟨sq, h1, h2, h3, -⟩ := (isTwoCartesianWithCell_identity
      (𝟙 (Z.toStackOver X).X.toSchPseudofunctor :
        StackInGroupoids.Hom (Z.toStackOver X).X (Z.toStackOver X).X)).exists_square
    exact ⟨sq, h1, h2, h3⟩
  have hv : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (v.app b).toFunctor.Full ∧ (v.app b).toFunctor.Faithful :=
    fun b => ⟨(ObjectProperty.fullyFaithfulι (Z.objects.prop b)).full,
      (ObjectProperty.fullyFaithfulι (Z.objects.prop b)).faithful⟩
  have h1 := isTwoCartesian_comp_full (v := v) hv h0
  have e := Bicategory.leftUnitor (B := SchPseudofunctor.{u}) v
  have h2 := isTwoCartesian_of_iso_bottom e h1
  exact isTwoCartesian_of_iso_bottom e (isTwoCartesian_swap h2)

section
variable {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))} (hX : DM X)

theorem openChowRestriction_push_self (Z : ClosedSubstack X.X)
    (hZ : DM (Z.toStackOver X))
    (hi : representableOpenImmersion X.X.toSchPseudofunctor
      (Z.toStackOver X).X.toSchPseudofunctor (Z.inclusionOver X).left)
    (hp : IsProperMorphismDMStacks hZ hX (Z.inclusionOver X)) (k : ℤ)
    (z : rationalChowGroup (Z.toStackOver X).X k) :
    openChowRestriction hZ hX (Z.inclusionOver X) hi k
      (chowProperPushforward K k hZ hX (Z.inclusionOver X) hp z) = z := by
  have hsq := closedSubstack_self_isTwoCartesian Z
  let idZ : StackOver.Hom (Z.toStackOver X) (Z.toStackOver X) := 𝟙 (Z.toStackOver X).toOver
  have hid : representableOpenImmersion (Z.toStackOver X).X.toSchPseudofunctor
      (Z.toStackOver X).X.toSchPseudofunctor idZ.left :=
    representableOpenImmersion_of_twoCartesian (X := (Z.toStackOver X).X)
      (X' := (Z.toStackOver X).X) (Y := X.X) (Y' := (Z.toStackOver X).X) hsq hi
  rw [openChowRestriction_push hX hZ hZ hZ (Z.inclusionOver X) (Z.inclusionOver X)
    idZ idZ hi hid hp (dmStackProperIdentity _ hZ) hsq k z]
  obtain ⟨_, _, h⟩ := rationalChowFlatPullback_id (Z.toStackOver X) hZ
  exact (LinearMap.congr_fun (chowProperPushforward_id K k hZ).2 _).trans (h k z)

variable {ι : Type} [Fintype ι] (partition : ConePresentationPartition X ι)
  (hPiece : ∀ i : ι, DM ((partition.piece i).toStackOver X))
  (hProper : ∀ i : ι,
    IsProperMorphismDMStacks (hPiece i) hX ((partition.piece i).inclusionOver X))

omit [Fintype ι] in
theorem overlap_self_isEmpty {i j : ι} (hij : i ≠ j) :
    IsEmpty (StackPoints (((overlapPartition partition partition i).piece j).toStackOver
      ((partition.piece i).toStackOver X)).X) := by
  refine ⟨fun w => ?_⟩
  induction w using Quot.ind with
  | mk a =>
    have h₁ : (Quot.mk _ ⟨a.S, a.isSpecOfField,
        (((partition.piece i).inclusionOver X).left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩ :
          StackPoints X.X) ∈
        Set.range (points_map_continuous ((partition.piece i).inclusionOver X).left).choose :=
      ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩,
        pointsMap_mk ((partition.piece i).inclusionOver X).left a.S a.isSpecOfField a.x.obj⟩
    have h₂ : (Quot.mk _ ⟨a.S, a.isSpecOfField,
        (((partition.piece i).inclusionOver X).left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩ :
          StackPoints X.X) ∈
        Set.range (points_map_continuous ((partition.piece j).inclusionOver X).left).choose :=
      ⟨Quot.mk _ ⟨a.S, a.isSpecOfField,
        ⟨(((partition.piece i).inclusionOver X).left.app ⟨op a.S⟩).toFunctor.obj a.x.obj,
          (overlapPartition_mem_iff partition partition i j ⟨op a.S⟩ a.x.obj).mp a.x.property⟩⟩,
        pointsMap_mk ((partition.piece j).inclusionOver X).left a.S a.isSpecOfField _⟩
    exact Set.disjoint_left.mp (partition.disjoint hij) h₁ h₂

omit [Fintype ι] in
theorem openChowRestriction_push_ne {i j : ι} (hij : i ≠ j) (k : ℤ)
    (z : rationalChowGroup ((partition.piece j).toStackOver X).X k) :
    openChowRestriction (hPiece i) hX ((partition.piece i).inclusionOver X) (partition.isOpen i) k
      (chowProperPushforward K k (hPiece j) hX ((partition.piece j).inclusionOver X)
        (hProper j) z) = 0 := by
  obtain ⟨r, hsq⟩ := overlapPartition_exists_map partition partition i j
  have hW := overlapPartition_DM partition partition hPiece i j
  have hr := representableOpenImmersion_of_twoCartesian hsq (partition.isOpen i)
  rw [openChowRestriction_push hX (hPiece i) (hPiece j) hW _ _ _ r (partition.isOpen i) hr
    (hProper j) (closedSubstack_inclusionOver_isProper (hPiece i) _ hW) hsq k z]
  have := overlap_self_isEmpty partition hij
  have := rationalChowGroup_subsingleton_of_isEmpty
    (((overlapPartition partition partition i).piece j).toStackOver ((partition.piece i).toStackOver X)).X k
  rw [Subsingleton.elim (openChowRestriction hW (hPiece j) r hr k z) 0, map_zero]

end

/-- Restrictions along representable open immersions commute across a commutative square. -/
theorem openChowRestriction_comm {K : Type u} [Field K]
    {A B C D : StackOver (Spec (CommRingCat.of K))} (hA : DM A) (hB : DM B) (hC : DM C)
    (hD : DM D) (f : StackOver.Hom A B) (g : StackOver.Hom B D) (f' : StackOver.Hom A C)
    (g' : StackOver.Hom C D)
    (e : CategoryStruct.comp (obj := StackInGroupoids.{u}) f.left g.left =
      CategoryStruct.comp (obj := StackInGroupoids.{u}) f'.left g'.left)
    (hf : representableOpenImmersion B.X.toSchPseudofunctor A.X.toSchPseudofunctor f.left)
    (hg : representableOpenImmersion D.X.toSchPseudofunctor B.X.toSchPseudofunctor g.left)
    (hf' : representableOpenImmersion C.X.toSchPseudofunctor A.X.toSchPseudofunctor f'.left)
    (hg' : representableOpenImmersion D.X.toSchPseudofunctor C.X.toSchPseudofunctor g'.left)
    (k : ℤ) (z : rationalChowGroup D.X k) :
    openChowRestriction hA hB f hf k (openChowRestriction hB hD g hg k z) =
      openChowRestriction hA hC f' hf' k (openChowRestriction hC hD g' hg' k z) := by
  have gen : ∀ {P Q : StackOver (Spec (CommRingCat.of K))} (hP : DM P) (hQ : DM Q)
      (p : StackOver.Hom P Q) (hp : IsFlatMorphismDMStacks p.left)
      (hd : IsPureRelativeDimensionDMStacks p.left 0) (m : ℤ) (hm : m = k)
      (y : rationalChowGroup Q.X m),
      rationalChowReindex (Int.add_zero k)
          (rationalChowFlatPullback hP hQ p hp 0 hd k (rationalChowReindex hm y)) =
        rationalChowReindex (show m + ((0 : ℕ) : ℤ) = k by omega)
          (rationalChowFlatPullback hP hQ p hp 0 hd m y) := by
    intro P Q hP hQ p hp hd m hm y
    subst hm
    rw [rationalChowReindex_rfl]
  have congrMap : ∀ (h h' : StackOver.Hom A D) (_ : h = h')
      (p : IsFlatMorphismDMStacks h.left) (d : IsPureRelativeDimensionDMStacks h.left 0)
      (p' : IsFlatMorphismDMStacks h'.left) (d' : IsPureRelativeDimensionDMStacks h'.left 0),
      rationalChowFlatPullback hA hD h p 0 d k z =
        rationalChowFlatPullback hA hD h' p' 0 d' k z := by
    rintro h _ rfl p d p' d'
    rfl
  have f0 := representableOpenImmersion_flat_pure_zero _ hf
  have g0 := representableOpenImmersion_flat_pure_zero _ hg
  have f0' := representableOpenImmersion_flat_pure_zero _ hf'
  have g0' := representableOpenImmersion_flat_pure_zero _ hg'
  obtain ⟨p, d, H⟩ :=
    rationalChowFlatPullback_comp_zero hA hB hD f g f0.1 g0.1 0 f0.2 g0.2
  obtain ⟨p', d', H'⟩ :=
    rationalChowFlatPullback_comp_zero hA hC hD f' g' f0'.1 g0'.1 0 f0'.2 g0'.2
  have key := congrMap _ _ (CategoryTheory.Over.OverMorphism.ext e) p d p' d'
  rw [H k z, H' k z] at key
  have key' := congrArg (rationalChowReindex (X := A.X) (Int.add_zero k)) key
  rw [rationalChowReindex_trans, rationalChowReindex_trans] at key'
  simp only [openChowRestriction_apply]
  rw [gen hA hB f f0.1 f0.2 _ (Int.add_zero k), gen hA hC f' f0'.1 f0'.2 _ (Int.add_zero k)]
  exact key'

section
variable {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))} (hX : DM X)

/-- A closed substack which is also open has a complement forming a two-piece clopen
partition with it, and a Chow class vanishing on both pieces is zero. -/
theorem exists_complement_partition_chow (Z : ClosedSubstack X.X)
    (hZ : DM (Z.toStackOver X))
    (hZo : representableOpenImmersion X.X.toSchPseudofunctor
      (Z.toStackOver X).X.toSchPseudofunctor (Z.inclusionOver X).left)
    (hZp : IsProperMorphismDMStacks hZ hX (Z.inclusionOver X))
    (hloci : ∀ (T : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩), ∃ W : T.Opens,
      IsClosed (W : Set T) ∧ ∀ (V : Scheme.{u}) (g : V ⟶ T),
        Z.objects.prop ⟨op V⟩ ((X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ↔
          ∀ v : V, g v ∈ W) :
    ∃ two : ConePresentationPartition X Bool, two.piece true = Z ∧
      ∃ hC : DM ((two.piece false).toStackOver X), ∀ (k : ℤ) (β : rationalChowGroup X.X k),
        openChowRestriction hZ hX (Z.inclusionOver X) hZo k β = 0 →
        openChowRestriction hC hX ((two.piece false).inclusionOver X) (two.isOpen false) k β = 0 →
        β = 0 := by
  have hiso : ∀ T, (Z.objects.prop T).IsClosedUnderIsomorphisms := fun T =>
    Z.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
  let P := Z.openComplementObjects X.X
  have hPl : ∀ (T : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩), ∃ W : T.Opens,
      IsClosed (W : Set T) ∧ ∀ (V : Scheme.{u}) (g : V ⟶ T),
        P.prop ⟨op V⟩ ((X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ↔
          ∀ v : V, g v ∈ W := by
    intro T x
    obtain ⟨W, hWc, hW⟩ := hloci T x
    refine ⟨⟨(W : Set T)ᶜ, hWc.isOpen_compl⟩, W.isOpen.isClosed_compl, fun V g => ?_⟩
    have comp : ∀ (R : Scheme.{u}) (f : R ⟶ V),
        Z.objects.prop ⟨op R⟩ ((X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            ((X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x)) ↔
          ∀ w : R, g (f w) ∈ W := by
      intro R f
      have i := (Cat.Hom.toNatIso
        (X.X.toSchPseudofunctor.mapComp g.op.toLoc f.op.toLoc)).app x
      refine Iff.trans ?_ (hW R (f ≫ g))
      exact ⟨fun h => (Z.objects.prop _).prop_of_iso i.symm h,
        fun h => (Z.objects.prop _).prop_of_iso i h⟩
    constructor
    · intro h v hv
      refine h (V.residueField v) (V.fromSpecResidueField v) ((comp _ _).mpr fun w => ?_)
      rw [V.fromSpecResidueField_apply]
      exact hv
    · intro h L _ f hf
      obtain ⟨w⟩ : Nonempty (Spec (.of L)) := inferInstance
      exact h (f w) ((comp _ f).mp hf w)
  obtain ⟨hs, hc, -⟩ := exists_isStack_isClosedImmersion_of_clopen_loci P hPl
  let C : ClosedSubstack X.X := ⟨P, inferInstance, inferInstance, hs, hc⟩
  obtain ⟨hZ', hC, hi, hj, hjd, hjo, hseq⟩ := chowLocalizationSequence X Z hX
  have hCo : representableOpenImmersion X.X.toSchPseudofunctor
      (C.toStackOver X).X.toSchPseudofunctor (C.inclusionOver X).left := hjo
  have hdisj : Disjoint
      (Set.range (points_map_continuous (Z.inclusionOver X).left).choose : Set (StackPoints X.X))
      (Set.range (points_map_continuous (C.inclusionOver X).left).choose :
        Set (StackPoints X.X)) := by
    rw [Set.disjoint_left]
    rintro y ⟨w₁, rfl⟩ ⟨w₂, hw₂⟩
    induction w₁ using Quot.ind with
    | mk a =>
      induction w₂ using Quot.ind with
      | mk b =>
        have hpt : (Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩ : dmFiniteTypeProperStacks.points X.X) =
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩ :=
          (pointsMap_mk (C.inclusionOver X).left b.S b.isSpecOfField b.x).symm.trans
            (hw₂.trans (pointsMap_mk (Z.inclusionOver X).left a.S a.isSpecOfField a.x))
        have hmem : Z.objects.prop ⟨op b.S⟩ b.x.obj :=
          ClosedSubstack.mem_of_points_eq Z ⟨b.S, b.isSpecOfField, b.x.obj⟩
            ⟨a.S, a.isSpecOfField, a.x.obj⟩ hpt a.x.property
        obtain ⟨L, hL, ⟨i⟩⟩ := b.isSpecOfField
        let _ := hL.toField
        have i' : Spec (.of L) ≅ b.S := i.symm
        have hclosed := Z.isClosedUnderMapObj
        exact b.x.property L i'.hom (Z.objects.map_obj hmem i'.hom.op.toLoc)
  have hcov : ∀ y : StackPoints X.X,
      y ∈ (Set.range (points_map_continuous (Z.inclusionOver X).left).choose :
          Set (StackPoints X.X)) ∨
        y ∈ (Set.range (points_map_continuous (C.inclusionOver X).left).choose :
          Set (StackPoints X.X)) := by
    intro y
    induction y using Quot.ind with
    | mk a =>
      by_cases h : P.prop ⟨op a.S⟩ a.x
      · exact Or.inr ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, h⟩⟩,
          pointsMap_mk (C.inclusionOver X).left a.S a.isSpecOfField _⟩
      · refine Or.inl ?_
        have hsub : Subsingleton a.S := by
          obtain ⟨L, hL, ⟨i⟩⟩ := a.isSpecOfField
          let _ := hL.toField
          have i' : Spec (.of L) ≅ a.S := i.symm
          have : Subsingleton (Spec (.of L)) :=
            inferInstanceAs (Subsingleton (PrimeSpectrum L))
          exact (Scheme.homeoOfIso i').symm.injective.subsingleton
        obtain ⟨W, -, hW⟩ := hloci a.S a.x
        have hex : ∃ v : a.S, v ∈ W := by
          by_contra hne
          apply h
          intro L _ f hf
          obtain ⟨w⟩ : Nonempty (Spec (.of L)) := inferInstance
          exact hne ⟨f w, (hW _ f).mp hf w⟩
        obtain ⟨v, hv⟩ := hex
        have h1 := (hW a.S (𝟙 a.S)).mpr fun w => by
          rw [Subsingleton.elim ((𝟙 a.S : a.S ⟶ a.S) w) v]
          exact hv
        have hx : Z.objects.prop ⟨op a.S⟩ a.x :=
          (Z.objects.prop _).prop_of_iso
            ((Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId ⟨op a.S⟩)).app a.x) h1
        exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, hx⟩⟩,
          pointsMap_mk (Z.inclusionOver X).left a.S a.isSpecOfField _⟩
  let two : ConePresentationPartition X Bool :=
    { piece := fun b => bif b then Z else C
      isOpen := fun b => by
        cases b
        · exact hCo
        · exact hZo
      disjoint := by
        intro a b hab
        cases a <;> cases b
        · exact absurd rfl hab
        · exact hdisj.symm
        · exact hdisj
        · exact absurd rfl hab
      covers := by
        refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ?_
        rcases hcov y with h | h
        · exact ⟨true, h⟩
        · exact ⟨false, h⟩ }
  refine ⟨two, rfl, hC, fun k β hβZ hβC => ?_⟩
  obtain ⟨_, h⟩ := hseq k
  obtain ⟨-, -, hex, -⟩ := h
  have hcast : ∀ {a b : ℤ} (e : a = b) (F : rationalChowGroup X.X k →ₗ[ℚ]
      rationalChowGroup (Z.openComplement X).1.X a),
      (cast (congrArg (fun d => rationalChowGroup X.X k →ₗ[ℚ]
        rationalChowGroup (Z.openComplement X).1.X d) e) F) β =
      rationalChowReindex e (F β) := by
    intro a b e F
    subst e
    rw [rationalChowReindex_rfl]
    rfl
  obtain ⟨δ, hδ⟩ := (hex β).mp (by rw [hcast (Int.add_zero k)]; exact hβC)
  have hpush : chowProperPushforward K k hZ hX (Z.inclusionOver X) hZp δ = β := by
    rw [chowProperPushforward_def]
    exact hδ
  have h0 := openChowRestriction_push_self hX Z hZ hZo hZp k δ
  rw [hpush, hβZ] at h0
  rw [← hpush, ← h0, map_zero]

end

/-- A Chow class which vanishes on every piece of a finite clopen partition is zero. -/
theorem eq_zero_of_openChowRestriction_partition_eq_zero {K : Type u} [Field K] {ι : Type}
    [Finite ι] (k : ℤ) (s : Finset ι) {X : StackOver (Spec (CommRingCat.of K))} (hX : DM X)
    (partition : ConePresentationPartition X ι)
    (hPiece : ∀ i : ι, DM ((partition.piece i).toStackOver X))
    (hs : ∀ i, Nonempty (StackPoints ((partition.piece i).toStackOver X).X) → i ∈ s)
    (β : rationalChowGroup X.X k)
    (hβ : ∀ i, openChowRestriction (hPiece i) hX ((partition.piece i).inclusionOver X)
      (partition.isOpen i) k β = 0) : β = 0 := by
  classical
  induction s using Finset.strongInduction generalizing X with
  | H s ih =>
    by_cases hex : ∃ a, Nonempty (StackPoints ((partition.piece a).toStackOver X).X)
    swap
    · have : IsEmpty (StackPoints X.X) := ⟨fun y => by
        have hy : y ∈ ⋃ i, (Set.range
            (points_map_continuous ((partition.piece i).inclusionOver X).left).choose :
              Set (StackPoints X.X)) := by
          rw [partition.covers]
          trivial
        obtain ⟨i, w, -⟩ := Set.mem_iUnion.mp hy
        exact hex ⟨i, ⟨w⟩⟩⟩
      have := rationalChowGroup_subsingleton_of_isEmpty X.X k
      exact Subsingleton.elim _ _
    obtain ⟨a0, ha0⟩ := hex
    obtain ⟨two, htwo, hC, hsplit⟩ := exists_complement_partition_chow hX (partition.piece a0)
      (hPiece a0) (partition.isOpen a0) (closedSubstack_inclusionOver_isProper hX _ (hPiece a0))
      (partition.exists_clopen_mem_iff a0)
    refine hsplit k β (hβ a0) ?_
    have hTwo : ∀ b, DM ((two.piece b).toStackOver X) := by
      intro b
      cases b
      · exact hC
      · rw [htwo]
        exact hPiece a0
    refine ih (s.erase a0) (Finset.erase_ssubset (hs a0 ha0)) hC
      (overlapPartition two partition false) (overlapPartition_DM two partition hTwo false)
      ?_ _ ?_
    · intro a ha
      obtain ⟨w⟩ := ha
      induction w using Quot.ind with
      | mk d =>
        have hmem := (overlapPartition_mem_iff two partition false a ⟨op d.S⟩ d.x.obj).mp
          d.x.property
        refine Finset.mem_erase.mpr ⟨?_, hs a ⟨Quot.mk _ ⟨d.S, d.isSpecOfField, ⟨_, hmem⟩⟩⟩⟩
        rintro rfl
        have h₁ : (Quot.mk _ ⟨d.S, d.isSpecOfField,
            (((two.piece false).inclusionOver X).left.app ⟨op d.S⟩).toFunctor.obj d.x.obj⟩ :
              StackPoints X.X) ∈
            Set.range (points_map_continuous ((two.piece true).inclusionOver X).left).choose := by
          rw [htwo]
          exact ⟨Quot.mk _ ⟨d.S, d.isSpecOfField, ⟨_, hmem⟩⟩,
            pointsMap_mk ((partition.piece a).inclusionOver X).left d.S d.isSpecOfField _⟩
        have h₂ : (Quot.mk _ ⟨d.S, d.isSpecOfField,
            (((two.piece false).inclusionOver X).left.app ⟨op d.S⟩).toFunctor.obj d.x.obj⟩ :
              StackPoints X.X) ∈
            Set.range (points_map_continuous ((two.piece false).inclusionOver X).left).choose :=
          ⟨Quot.mk _ ⟨d.S, d.isSpecOfField, d.x.obj⟩,
            pointsMap_mk ((two.piece false).inclusionOver X).left d.S d.isSpecOfField _⟩
        exact Set.disjoint_left.mp (two.disjoint (show true ≠ false by decide)) h₁ h₂
    · intro a
      obtain ⟨r, e, hr⟩ := overlapPartition_exists_open_map two partition false a
      rw [openChowRestriction_comm (overlapPartition_DM two partition hTwo false a) hC
        (hPiece a) hX _ _ r _ e.symm _ (two.isOpen false) hr (partition.isOpen a), hβ a,
        map_zero]

section
variable {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))} (hX : DM X)
variable {ι : Type} [Fintype ι] (partition : ConePresentationPartition X ι)
  (hPiece : ∀ i : ι, DM ((partition.piece i).toStackOver X))
  (hProper : ∀ i : ι,
    IsProperMorphismDMStacks (hPiece i) hX ((partition.piece i).inclusionOver X))

theorem rationalChow_eq_sum_partition (k : ℤ) (α : rationalChowGroup X.X k) :
    α = ∑ i : ι, chowProperPushforward K k (hPiece i) hX ((partition.piece i).inclusionOver X)
      (hProper i) (openChowRestriction (hPiece i) hX ((partition.piece i).inclusionOver X)
        (partition.isOpen i) k α) := by
  classical
  refine sub_eq_zero.mp (eq_zero_of_openChowRestriction_partition_eq_zero k Finset.univ hX
    partition hPiece (fun i _ => Finset.mem_univ i) _ fun i => ?_)
  rw [map_sub, map_sum, Finset.sum_eq_single i, sub_eq_zero]
  · exact (openChowRestriction_push_self hX _ (hPiece i) (partition.isOpen i) (hProper i) k _).symm
  · intro j _ hj
    exact openChowRestriction_push_ne hX partition hPiece hProper (Ne.symm hj) k _
  · exact fun h => absurd (Finset.mem_univ i) h

end

/-- Gluing: two families on two finite clopen partitions that agree on overlaps have the same
sum of pushforwards. -/
theorem sum_push_eq_of_overlap_agree {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (hX : DM X)
    {κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂]
    (part₁ : ConePresentationPartition X κ₁) (part₂ : ConePresentationPartition X κ₂)
    (hP₁ : ∀ i, DM ((part₁.piece i).toStackOver X))
    (hPr₁ : ∀ i, IsProperMorphismDMStacks (hP₁ i) hX ((part₁.piece i).inclusionOver X))
    (hP₂ : ∀ j, DM ((part₂.piece j).toStackOver X))
    (hPr₂ : ∀ j, IsProperMorphismDMStacks (hP₂ j) hX ((part₂.piece j).inclusionOver X))
    (k : ℤ) (v₁ : ∀ i, rationalChowGroup ((part₁.piece i).toStackOver X).X k)
    (v₂ : ∀ j, rationalChowGroup ((part₂.piece j).toStackOver X).X k)
    (hloc : ∀ i j (r : StackOver.Hom (((overlapPartition part₁ part₂ i).piece j).toStackOver
          ((part₁.piece i).toStackOver X)) ((part₂.piece j).toStackOver X))
        (_ : IsTwoCartesian r.left (((overlapPartition part₁ part₂ i).piece j).inclusionOver
          ((part₁.piece i).toStackOver X)).left
          ((part₂.piece j).inclusionOver X).left ((part₁.piece i).inclusionOver X).left)
        (hr : representableOpenImmersion ((part₂.piece j).toStackOver X).X.toSchPseudofunctor
          (((overlapPartition part₁ part₂ i).piece j).toStackOver
            ((part₁.piece i).toStackOver X)).X.toSchPseudofunctor r.left),
        openChowRestriction (overlapPartition_DM part₁ part₂ hP₁ i j) (hP₂ j) r hr k (v₂ j) =
        openChowRestriction (overlapPartition_DM part₁ part₂ hP₁ i j) (hP₁ i)
          (((overlapPartition part₁ part₂ i).piece j).inclusionOver ((part₁.piece i).toStackOver X))
          ((overlapPartition part₁ part₂ i).isOpen j) k (v₁ i)) :
    (∑ i, chowProperPushforward K k (hP₁ i) hX ((part₁.piece i).inclusionOver X) (hPr₁ i) (v₁ i)) =
      ∑ j, chowProperPushforward K k (hP₂ j) hX ((part₂.piece j).inclusionOver X) (hPr₂ j)
        (v₂ j) := by
  symm
  rw [rationalChow_eq_sum_partition hX part₁ hP₁ hPr₁ k
    (∑ j, chowProperPushforward K k (hP₂ j) hX ((part₂.piece j).inclusionOver X) (hPr₂ j) (v₂ j))]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have hW := overlapPartition_DM part₁ part₂ hP₁ i
  have hq := fun j => closedSubstack_inclusionOver_isProper (hP₁ i) _ (hW j)
  refine Eq.trans ?_ (rationalChow_eq_sum_partition (hP₁ i) (overlapPartition part₁ part₂ i)
    hW hq k (v₁ i)).symm
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨r, hsq⟩ := overlapPartition_exists_map part₁ part₂ i j
  have hr := representableOpenImmersion_of_twoCartesian hsq (part₁.isOpen i)
  rw [openChowRestriction_push hX (hP₁ i) (hP₂ j) (hW j) _ _ _ r (part₁.isOpen i) hr
    (hPr₂ j) (hq j) hsq k (v₂ j), hloc i j r hsq hr]

theorem openChowRestriction_reindex {K : Type u} [Field K]
    {U X : StackOver (Spec (CommRingCat.of K))}
    (hU : DM U) (hX : DM X) (i : StackOver.Hom U X)
    (hi : representableOpenImmersion X.X.toSchPseudofunctor U.X.toSchPseudofunctor i.left)
    {m n : ℤ} (h : m = n) (x : rationalChowGroup X.X m) :
    openChowRestriction hU hX i hi n (rationalChowReindex h x) =
      rationalChowReindex h (openChowRestriction hU hX i hi m x) := by
  subst h
  rw [rationalChowReindex_rfl, rationalChowReindex_rfl]

end HodgeAtoms.Stack
