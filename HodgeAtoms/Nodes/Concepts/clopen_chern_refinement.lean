module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.chern_flat_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod.chern_cap_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_base_change.isTwoCartesianWithCell_identity
import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.two_cartesian_comp_full
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.representable_open_immersion_two_cartesian
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.def.chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators IsMulCommutative

namespace HodgeAtoms.Stack

universe u

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

/-- A morphism whose composite with a fibrewise fully faithful morphism is a representable open
immersion is itself a representable open immersion. -/
theorem representableOpenImmersion_of_comp_fullyFaithful {A B D : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom A B) (v : StackInGroupoids.Hom B D)
    (hv : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (v.app b).toFunctor.Full ∧ (v.app b).toFunctor.Faithful)
    (w : StackInGroupoids.Hom A D)
    (hw : CategoryStruct.comp (obj := StackInGroupoids.{u}) f v = w)
    (h : representableOpenImmersion D.toSchPseudofunctor A.toSchPseudofunctor w) :
    representableOpenImmersion B.toSchPseudofunctor A.toSchPseudofunctor f := by
  subst hw
  have h0 : IsTwoCartesian (A := A) (B := A) (C := B) (D := B)
      (𝟙 A.toSchPseudofunctor) f f (𝟙 B.toSchPseudofunctor) := by
    obtain ⟨sq, h1, h2, h3, -⟩ := (HodgeAtoms.isTwoCartesianWithCell_identity f).exists_square
    exact ⟨sq, h1, h2, h3⟩
  have h1 := isTwoCartesian_comp_full (v := v) hv h0
  have e := Bicategory.leftUnitor (B := SchPseudofunctor.{u}) v
  have h2 := isTwoCartesian_of_iso_bottom e h1
  exact representableOpenImmersion_of_twoCartesian (X := B) (X' := A) (Y := D) (Y' := A)
    (isTwoCartesian_swap h2) h

/-- Restriction along a composite of representable open immersions is the composite of the
restrictions. -/
theorem openChowRestriction_comp {K : Type u} [Field K]
    {A B D : StackOver (Spec (CommRingCat.of K))} (hA : DM A) (hB : DM B) (hD : DM D)
    (f : StackOver.Hom A B) (g : StackOver.Hom B D) (h : StackOver.Hom A D)
    (e : CategoryStruct.comp (obj := StackInGroupoids.{u}) f.left g.left = h.left)
    (hf : representableOpenImmersion B.X.toSchPseudofunctor A.X.toSchPseudofunctor f.left)
    (hg : representableOpenImmersion D.X.toSchPseudofunctor B.X.toSchPseudofunctor g.left)
    (hh : representableOpenImmersion D.X.toSchPseudofunctor A.X.toSchPseudofunctor h.left)
    (k : ℤ) (z : rationalChowGroup D.X k) :
    openChowRestriction hA hB f hf k (openChowRestriction hB hD g hg k z) =
      openChowRestriction hA hD h hh k z := by
  have f0 := representableOpenImmersion_flat_pure_zero _ hf
  have g0 := representableOpenImmersion_flat_pure_zero _ hg
  obtain ⟨p, d, H⟩ :=
    rationalChowFlatPullback_comp_zero hA hB hD f g f0.1 g0.1 0 f0.2 g0.2
  have gen : ∀ (m : ℤ) (hm : m = k) (y : rationalChowGroup B.X m),
      openChowRestriction hA hB f hf k (rationalChowReindex hm y) =
        rationalChowReindex (show m + ((0 : ℕ) : ℤ) = k by omega)
          (rationalChowFlatPullback hA hB f f0.1 0 f0.2 m y) := by
    intro m hm y
    subst hm
    rw [rationalChowReindex_rfl]
    exact openChowRestriction_apply hA hB f hf m y
  have congrMap : ∀ (h' : StackOver.Hom A D) (_ : h' = h)
      (p' : IsFlatMorphismDMStacks h'.left) (d' : IsPureRelativeDimensionDMStacks h'.left 0),
      openChowRestriction hA hD h hh k z =
        rationalChowReindex (Int.add_zero k) (rationalChowFlatPullback hA hD h' p' 0 d' k z) := by
    rintro _ rfl p' d'
    exact openChowRestriction_apply hA hD _ hh k z
  rw [congrMap _ (CategoryTheory.Over.OverMorphism.ext e) p d, H k z,
    openChowRestriction_apply hB hD g hg, gen _ (Int.add_zero k), rationalChowReindex_trans]
  rfl

/-- Restriction along an open immersion commutes with the Chern operations. -/
theorem openChowRestriction_chernOperation {K : Type u} [Field K]
    {Y Y' : StackOver (Spec (CommRingCat.of K))} (hY : DM Y) (hY' : DM Y')
    (g : StackOver.Hom Y' Y)
    (hg : representableOpenImmersion Y.X.toSchPseudofunctor Y'.X.toSchPseudofunctor g.left)
    (F : StackFiniteLocallyFreeModule Y.X) (F' : StackFiniteLocallyFreeModule Y'.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
    (hF' : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F'.pullback x).rank t = r)
    (e : (stackFiniteLocallyFree_pullback g.left F).carrier ≅ F'.carrier)
    (j : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m) :
    openChowRestriction hY' hY g hg (m - (j : ℤ)) (chernOperationsDMStacks Y hY F r hF j m γ) =
      chernOperationsDMStacks Y' hY' F' r hF' j m (openChowRestriction hY' hY g hg m γ) := by
  have hgF : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback g.left F).pullback x).rank t = r :=
    fun x t => stackFiniteLocallyFree_pullback_rank g.left F r hF x t
  have h0 := representableOpenImmersion_flat_pure_zero _ hg
  have key := chernOperationsDMStacks_flatPullback Y Y' hY hY' g 0 h0.1 h0.2 F r hF hgF m j γ
  have key' := key.trans (chernOperationsDMStacks_eq_of_toEtale_iso Y' hY'
    (stackFiniteLocallyFree_pullback g.left F) F' r hgF hF'
    (stackFiniteLocallyFree_toEtaleIso_of_carrierIso e) j _ _)
  rw [cast_eq_rationalChowReindex (show m - (j : ℤ) + ((0 : ℕ) : ℤ) = m + ((0 : ℕ) : ℤ) - (j : ℤ)
    by omega)] at key'
  have gen : ∀ (a : ℤ) (ha : a = m) (w : rationalChowGroup Y'.X a),
      chernOperationsDMStacks Y' hY' F' r hF' j m (rationalChowReindex ha w) =
        rationalChowReindex (show a - (j : ℤ) = m - (j : ℤ) by rw [ha])
          (chernOperationsDMStacks Y' hY' F' r hF' j a w) := by
    intro a ha w
    subst ha
    rw [rationalChowReindex_rfl, rationalChowReindex_rfl]
  rw [openChowRestriction_apply, openChowRestriction_apply, gen _ (Int.add_zero m)]
  refine Eq.trans ?_ (congrArg (rationalChowReindex (X := Y'.X)
    (show m + ((0 : ℕ) : ℤ) - (j : ℤ) = m - (j : ℤ) by omega)) key')
  exact (rationalChowReindex_trans _ _ _).symm

/-- A linear map intertwining two families of commuting endomorphisms intertwines every
polynomial in them. -/
theorem linearMap_aeval_adjoin_apply {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (R : V →ₗ[ℚ] W) {σ : Type*}
    (c : σ → Module.End ℚ V) (c' : σ → Module.End ℚ W)
    [IsMulCommutative (Algebra.adjoin ℚ (Set.range c))]
    [IsMulCommutative (Algebra.adjoin ℚ (Set.range c'))]
    (h : ∀ i v, R (c i v) = c' i (R v)) (P : MvPolynomial σ ℚ) (v : V) :
    R ((MvPolynomial.aeval (fun i =>
        (⟨c i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range c))) P).val v) =
      (MvPolynomial.aeval (fun i =>
        (⟨c' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range c'))) P).val
          (R v) := by
  induction P using MvPolynomial.induction_on generalizing v with
  | C a => simp [Module.algebraMap_end_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, h]

/-- Restriction along an open immersion commutes with every polynomial in the Chern
operations. -/
theorem openChowRestriction_chernPolynomialOperation {K : Type u} [Field K]
    {Y Y' : StackOver (Spec (CommRingCat.of K))} (hY : DM Y) (hY' : DM Y')
    (g : StackOver.Hom Y' Y)
    (hg : representableOpenImmersion Y.X.toSchPseudofunctor Y'.X.toSchPseudofunctor g.left)
    (F : StackFiniteLocallyFreeModule Y.X) (F' : StackFiniteLocallyFreeModule Y'.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
    (hF' : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F'.pullback x).rank t = r)
    (e : (stackFiniteLocallyFree_pullback g.left F).carrier ≅ F'.carrier)
    (P : MvPolynomial (Fin r) ℚ) (j : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m) :
    openChowRestriction hY' hY g hg (m - (j : ℤ)) (chernPolynomialOperation Y hY F r hF P j m γ) =
      chernPolynomialOperation Y' hY' F' r hF' P j m (openChowRestriction hY' hY g hg m γ) := by
  have : IsMulCommutative (Algebra.adjoin ℚ
      (Set.range fun i : Fin r => chernOperationTotal Y hY F r hF (i + 1))) :=
    Algebra.isMulCommutative_adjoin ℚ <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact chernOperationTotal_commute Y hY F F r r hF hF (a + 1) (b + 1)
  have : IsMulCommutative (Algebra.adjoin ℚ
      (Set.range fun i : Fin r => chernOperationTotal Y' hY' F' r hF' (i + 1))) :=
    Algebra.isMulCommutative_adjoin ℚ <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact chernOperationTotal_commute Y' hY' F' F' r r hF' hF' (a + 1) (b + 1)
  let R := DirectSum.lmap (R := ℚ) (fun n : ℤ => openChowRestriction hY' hY g hg n)
  have hR : ∀ (n : ℤ) (x : rationalChowGroup Y.X n),
      R (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) n x) =
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y'.X d) n
          (openChowRestriction hY' hY g hg n x) :=
    fun n x => DirectSum.lmap_lof _ _ _
  have hc : ∀ (i : Fin r) (v : DirectSum ℤ fun d => rationalChowGroup Y.X d),
      R (chernOperationTotal Y hY F r hF (i + 1) v) =
        chernOperationTotal Y' hY' F' r hF' (i + 1) (R v) := by
    intro i v
    have : R ∘ₗ chernOperationTotal Y hY F r hF (i + 1) =
        chernOperationTotal Y' hY' F' r hF' (i + 1) ∘ₗ R := by
      refine DirectSum.linearMap_ext ℚ fun n => LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply]
      rw [chernOperationTotal_lof, hR, hR, chernOperationTotal_lof,
        openChowRestriction_chernOperation hY hY' g hg F F' r hF hF' e]
    exact LinearMap.congr_fun this v
  have comp : ∀ (v : DirectSum ℤ fun d => rationalChowGroup Y.X d) (n : ℤ),
      openChowRestriction hY' hY g hg n
          (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) n v) =
        DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y'.X d) n (R v) :=
    fun v n => (DirectSum.lmap_apply _ _ _).symm
  rw [chernPolynomialOperation_apply, chernPolynomialOperation_apply, comp, ← hR,
    linearMap_aeval_adjoin_apply R _ _ hc]

/-- The sum over a clopen partition of the pushforwards of a polynomial in the Chern operations of
a module, applied to the restricted class, does not change when the partition is refined. -/
theorem sum_push_chernPolynomialOperation_of_refinement {K : Type u} [Field K]
    {Y : StackOver (Spec (CommRingCat.of K))} (hY : DM Y) {α β : Type} [Fintype α] [Fintype β]
    (part : ConePresentationPartition Y α) (hP : ∀ a, DM ((part.piece a).toStackOver Y))
    (hPr : ∀ a, IsProperMorphismDMStacks (hP a) hY ((part.piece a).inclusionOver Y))
    (fine : ConePresentationPartition Y β) (hQ : ∀ b, DM ((fine.piece b).toStackOver Y))
    (hQr : ∀ b, IsProperMorphismDMStacks (hQ b) hY ((fine.piece b).inclusionOver Y))
    (σ : β → α)
    (f : ∀ b, StackOver.Hom ((fine.piece b).toStackOver Y) ((part.piece (σ b)).toStackOver Y))
    (hf : ∀ b, CategoryStruct.comp (obj := StackInGroupoids.{u}) (f b).left
        ((part.piece (σ b)).inclusionOver Y).left = ((fine.piece b).inclusionOver Y).left)
    (E : StackFiniteLocallyFreeModule Y.X) (r : α → ℕ)
    (hr : ∀ a (x : ((part.piece a).toStackOver Y).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base),
      ((stackFiniteLocallyFree_pullback ((part.piece a).inclusionOver Y).left E).pullback x).rank t =
        r a)
    (s : β → ℕ)
    (hs : ∀ b (x : ((fine.piece b).toStackOver Y).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base),
      ((stackFiniteLocallyFree_pullback ((fine.piece b).inclusionOver Y).left E).pullback x).rank t =
        s b)
    (φ : ∀ n : ℕ, MvPolynomial (Fin n) ℚ) (j : ℕ) (m : ℤ) (z : rationalChowGroup Y.X m) :
    ∑ a, chowProperPushforward K (m - (j : ℤ)) (hP a) hY ((part.piece a).inclusionOver Y) (hPr a)
        (chernPolynomialOperation ((part.piece a).toStackOver Y) (hP a)
          (stackFiniteLocallyFree_pullback ((part.piece a).inclusionOver Y).left E) (r a) (hr a)
          (φ (r a)) j m
          (openChowRestriction (hP a) hY ((part.piece a).inclusionOver Y) (part.isOpen a) m z)) =
      ∑ b, chowProperPushforward K (m - (j : ℤ)) (hQ b) hY ((fine.piece b).inclusionOver Y) (hQr b)
        (chernPolynomialOperation ((fine.piece b).toStackOver Y) (hQ b)
          (stackFiniteLocallyFree_pullback ((fine.piece b).inclusionOver Y).left E) (s b) (hs b)
          (φ (s b)) j m
          (openChowRestriction (hQ b) hY ((fine.piece b).inclusionOver Y) (fine.isOpen b) m z)) := by
  classical
  rw [rationalChow_eq_sum_partition hY fine hQ hQr (m - (j : ℤ))
    (∑ a, chowProperPushforward K (m - (j : ℤ)) (hP a) hY ((part.piece a).inclusionOver Y) (hPr a)
      (chernPolynomialOperation ((part.piece a).toStackOver Y) (hP a)
        (stackFiniteLocallyFree_pullback ((part.piece a).inclusionOver Y).left E) (r a) (hr a)
        (φ (r a)) j m
        (openChowRestriction (hP a) hY ((part.piece a).inclusionOver Y) (part.isOpen a) m z)))]
  refine Finset.sum_congr rfl fun b _ => congrArg _ ?_
  have hfo : representableOpenImmersion ((part.piece (σ b)).toStackOver Y).X.toSchPseudofunctor
      ((fine.piece b).toStackOver Y).X.toSchPseudofunctor (f b).left :=
    representableOpenImmersion_of_comp_fullyFaithful (f b).left
      ((part.piece (σ b)).inclusionOver Y).left
      (fun c => ⟨(ObjectProperty.fullyFaithfulι ((part.piece (σ b)).objects.prop c)).full,
        (ObjectProperty.fullyFaithfulι ((part.piece (σ b)).objects.prop c)).faithful⟩)
      ((fine.piece b).inclusionOver Y).left (hf b) (fine.isOpen b)
  have hcomp : ∀ (k : ℤ) (w : rationalChowGroup Y.X k),
      openChowRestriction (hQ b) (hP (σ b)) (f b) hfo k
          (openChowRestriction (hP (σ b)) hY ((part.piece (σ b)).inclusionOver Y)
            (part.isOpen (σ b)) k w) =
        openChowRestriction (hQ b) hY ((fine.piece b).inclusionOver Y) (fine.isOpen b) k w :=
    fun k w => openChowRestriction_comp (hQ b) (hP (σ b)) hY (f b) _ _ (hf b) hfo
      (part.isOpen (σ b)) (fine.isOpen b) k w
  rw [map_sum, Finset.sum_eq_single (σ b)]
  · rw [← hcomp, openChowRestriction_push_self hY (part.piece (σ b)) (hP (σ b))
      (part.isOpen (σ b)) (hPr (σ b))]
    by_cases hne : Nonempty (StackPoints ((fine.piece b).toStackOver Y).X)
    swap
    · have : IsEmpty (StackPoints ((fine.piece b).toStackOver Y).X) := not_nonempty_iff.mp hne
      have := rationalChowGroup_subsingleton_of_isEmpty ((fine.piece b).toStackOver Y).X
        (m - (j : ℤ))
      exact Subsingleton.elim _ _
    have hrank : s b = r (σ b) := by
      obtain ⟨w⟩ := hne
      induction w using Quot.ind with
      | mk a =>
        obtain ⟨L, hL, ⟨i⟩⟩ := a.isSpecOfField
        let _ := hL.toField
        have i' : Spec (.of L) ≅ a.S := i.symm
        obtain ⟨p⟩ : Nonempty (Spec (.of L)) := inferInstance
        let x : ((fine.piece b).toStackOver Y).X.toSchPseudofunctor.CoGrothendieck :=
          ⟨a.S, a.x⟩
        have h1 := hs b x (i'.hom p)
        have h2 := hr (σ b)
          ((Pseudofunctor.CoGrothendieck.map (f b).left).obj x) (i'.hom p)
        rw [← hf b] at h1
        exact h1.symm.trans h2
    have e : (stackFiniteLocallyFree_pullback (f b).left
        (stackFiniteLocallyFree_pullback ((part.piece (σ b)).inclusionOver Y).left E)).carrier ≅
        (stackFiniteLocallyFree_pullback ((fine.piece b).inclusionOver Y).left E).carrier :=
      stackFiniteLocallyFree_pullbackCompIso (f b).left _ E ≪≫
        eqToIso (congrArg (fun q => (stackFiniteLocallyFree_pullback q E).carrier) (hf b))
    have rank_congr : ∀ (n n' : ℕ) (_ : n = n') (hn : ∀ x t,
        ((stackFiniteLocallyFree_pullback ((fine.piece b).inclusionOver Y).left E).pullback x).rank t
          = n) (hn' : ∀ x t,
        ((stackFiniteLocallyFree_pullback ((fine.piece b).inclusionOver Y).left E).pullback x).rank t
          = n') (w : rationalChowGroup ((fine.piece b).toStackOver Y).X m),
        chernPolynomialOperation ((fine.piece b).toStackOver Y) (hQ b)
            (stackFiniteLocallyFree_pullback ((fine.piece b).inclusionOver Y).left E) n hn
            (φ n) j m w =
          chernPolynomialOperation ((fine.piece b).toStackOver Y) (hQ b)
            (stackFiniteLocallyFree_pullback ((fine.piece b).inclusionOver Y).left E) n' hn'
            (φ n') j m w := by
      rintro n _ rfl hn hn' w
      rfl
    have hs' : ∀ (x : ((fine.piece b).toStackOver Y).X.toSchPseudofunctor.CoGrothendieck)
        (t : x.base),
        ((stackFiniteLocallyFree_pullback ((fine.piece b).inclusionOver Y).left E).pullback x).rank t
          = r (σ b) := fun x t => (hs b x t).trans hrank
    exact (openChowRestriction_chernPolynomialOperation (hP (σ b)) (hQ b) (f b) hfo _
      (stackFiniteLocallyFree_pullback ((fine.piece b).inclusionOver Y).left E) (r (σ b))
      (hr (σ b)) hs' e (φ (r (σ b))) j m _).trans
      ((congrArg _ (hcomp m z)).trans (rank_congr _ _ hrank.symm hs' (hs b) _))
  · intro a _ ha
    rw [← hcomp, openChowRestriction_push_ne hY part hP hPr (Ne.symm ha), map_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

end HodgeAtoms.Stack
