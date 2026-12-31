module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.Topology.KrullDimension.ClosedCover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison

public section

open AlgebraicGeometry CategoryTheory MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

/-- In a Noetherian space, if every finite set of points lies in a member of a family `𝓤` of open
sets, then every closed set of dimension less than `k` is covered by `k` members of `𝓤`. -/
theorem HodgeAtoms.exists_open_cover_of_finite_avoid {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] (𝓤 : Set (Set X)) (hopen : ∀ U ∈ 𝓤, IsOpen U)
    (havoid : ∀ S : Finset X, ∃ U ∈ 𝓤, (S : Set X) ⊆ U) :
    ∀ (k : ℕ) (Z : Set X), IsClosed Z → topologicalKrullDim Z < k →
      ∃ u : Fin k → Set X, (∀ j, u j ∈ 𝓤) ∧ Z ⊆ ⋃ j, u j := by
  classical
  intro k
  induction k with
  | zero =>
    intro Z _ hdim
    refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    intro z hz
    exfalso
    have hne : Nonempty (TopologicalSpace.IrreducibleCloseds Z) :=
      ⟨⟨closure {(⟨z, hz⟩ : Z)}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
    have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim Z := Order.krullDim_nonneg
    exact absurd hdim (not_lt.mpr (by simpa using h0))
  | succ k ih =>
    intro Z hZ hdim
    have key : ∀ a : WithBot ℕ∞, a < ((k + 1 : ℕ) : WithBot ℕ∞) → a ≤ (k : WithBot ℕ∞) := by
      intro a ha
      induction a using WithBot.recBotCoe with
      | bot => exact bot_le
      | coe a =>
        have ha' : a < ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast ha
        obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 ha'.ne_top
        have hm : m < k + 1 := by exact_mod_cast ha'
        have hmk : m ≤ k := Nat.lt_succ_iff.1 hm
        exact_mod_cast hmk
    have hle : topologicalKrullDim Z ≤ (k : WithBot ℕ∞) := key _ hdim
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨U, hU, -⟩ := havoid ∅
      exact ⟨fun _ => U, fun _ => hU, Set.empty_subset _⟩
    have : Nonempty Z := hne.to_subtype
    have hfin := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := Z)
    let := hfin.fintype
    have hpt : ∀ C : irreducibleComponents Z, ∃ z : Z, z ∈ C.1 := fun C => C.2.1.nonempty
    choose p hp using hpt
    obtain ⟨U, hU, hSU⟩ := havoid (Finset.univ.image fun C : irreducibleComponents Z => (p C : X))
    have hUo := hopen U hU
    let V : Set Z := Subtype.val ⁻¹' U
    have hVo : IsOpen V := hUo.preimage continuous_subtypeVal
    have hVd : Dense V := by
      rw [dense_iff_inter_open]
      rintro W hWo ⟨w, hw⟩
      let C : irreducibleComponents Z :=
        ⟨irreducibleComponent w, irreducibleComponent_mem_irreducibleComponents w⟩
      have hpV : p C ∈ V := hSU (Finset.mem_coe.2 (Finset.mem_image_of_mem
        (fun C : irreducibleComponents Z => (p C : X)) (Finset.mem_univ C)))
      obtain ⟨y, -, hyW, hyV⟩ := C.2.1.2 W V hWo hVo ⟨w, mem_irreducibleComponent, hw⟩
        ⟨p C, hp C, hpV⟩
      exact ⟨y, hyW, hyV⟩
    have hlt := IsOpen.topologicalKrullDim_compl_lt hVo hVd hdim.ne_top
    let g : ↥(Z \ U) → ↥(Vᶜ) := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
    have hg : Topology.IsInducing g := by
      have h1 : Topology.IsInducing ((Subtype.val : Z → X) ∘ (Subtype.val : ↥(Vᶜ) → Z)) :=
        Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
      exact (h1.of_comp_iff (f := g)).1 Topology.IsInducing.subtypeVal
    obtain ⟨u, hu, hcov⟩ := ih (Z \ U) (hZ.sdiff hUo)
      ((hg.topologicalKrullDim_le.trans_lt hlt).trans_le hle)
    refine ⟨Fin.cons (α := fun _ => Set X) U u, fun j => ?_, fun x hx => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) j
      · simpa using hU
      · simpa using hu i
    · by_cases hxU : x ∈ U
      · exact Set.mem_iUnion.2 ⟨0, by simpa using hxU⟩
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov ⟨hx, hxU⟩)
        exact Set.mem_iUnion.2 ⟨j.succ, by simpa using hj⟩

/-- Over an infinite field, any finite set of points of projective space lies in the complement of
some hyperplane. -/
theorem HodgeAtoms.exists_linear_form_avoiding {K : Type*} [Field K] [Infinite K] {N : ℕ}
    (S : Finset (Proj (homogeneousSubmodule (Fin (N + 1)) K))) :
    ∃ ℓ : MvPolynomial (Fin (N + 1)) K, ℓ ≠ 0 ∧ ℓ.IsHomogeneous 1 ∧
      ∀ x ∈ S, x ∈ Proj.basicOpen (homogeneousSubmodule (Fin (N + 1)) K) ℓ := by
  classical
  let V : Submodule K (MvPolynomial (Fin (N + 1)) K) := homogeneousSubmodule (Fin (N + 1)) K 1
  let W : Proj (homogeneousSubmodule (Fin (N + 1)) K) → Submodule K V := fun x =>
    (x.asHomogeneousIdeal.toIdeal.restrictScalars K).comap V.subtype
  have hXV : ∀ i, (X i : MvPolynomial (Fin (N + 1)) K) ∈ V := fun i =>
    (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X K i)
  have hW : ∀ x, W x ≠ ⊤ := by
    intro x hx
    have hX : ∀ i, (X i : MvPolynomial (Fin (N + 1)) K) ∈ x.asHomogeneousIdeal.toIdeal := by
      intro i
      have hmem : (⟨X i, hXV i⟩ : V) ∈ W x := by rw [hx]; trivial
      exact hmem
    apply x.not_irrelevant_le
    change (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (N + 1)) K)).toIdeal ≤
      x.asHomogeneousIdeal.toIdeal
    refine (Proj.irrelevant_le_span_range_X (Fin (N + 1)) K).trans ?_
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hX i
  have hbot : (⊥ : Submodule K V) ≠ ⊤ := by
    intro h
    have hmem : (⟨X 0, hXV 0⟩ : V) ∈ (⊥ : Submodule K V) := by rw [h]; trivial
    exact X_ne_zero (0 : Fin (N + 1)) (congrArg Subtype.val ((Submodule.mem_bot K).1 hmem))
  let s : Finset (Submodule K V) := insert ⊥ (S.image W)
  have htop : ⊤ ∉ s := by
    simp only [s, Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨hbot.symm, fun x _ => hW x⟩
  obtain ⟨v, hv⟩ : ∃ v : V, v ∉ ⋃ p ∈ s, (p : Set V) := by
    by_contra! h
    exact Subspace.biUnion_ne_univ_of_top_notMem htop (Set.eq_univ_of_forall h)
  have hv0 : (v : MvPolynomial (Fin (N + 1)) K) ≠ 0 := by
    intro h0
    exact hv (Set.mem_iUnion₂.2 ⟨⊥, Finset.mem_insert_self _ _,
      SetLike.mem_coe.2 ((Submodule.mem_bot K).2 (Subtype.ext h0))⟩)
  refine ⟨v.1, hv0, (mem_homogeneousSubmodule _ _).1 v.2, fun x hx => ?_⟩
  rw [Proj.mem_basicOpen]
  intro hmem
  exact hv (Set.mem_iUnion₂.2 ⟨W x, Finset.mem_insert_of_mem (Finset.mem_image_of_mem W hx),
    SetLike.mem_coe.2 hmem⟩)

/-- A projective complex scheme of dimension `d ≤ 2` has an affine cover by the
complements of `d + 1` hyperplanes in a projective embedding. Nonzero homogeneous
linear polynomials specify the hyperplanes; `Proj.basicOpen` is their complement. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.projective_coherent_cohomology_finite_dimensional_and_vanishing.vanishing_above_dimension.cover"]
theorem projective_hyperplane_affine_cover
    (X : Scheme) (f : X ⟶ Spec (CommRingCat.of ℂ)) [IsProjective f]
    (d : ℕ) (hd : d ≤ 2) (h_dim : topologicalKrullDim X = d) :
    ∃ (N : ℕ) (ι : X ⟶ Proj (homogeneousSubmodule (Fin (N + 1)) ℂ)),
      IsClosedImmersion ι ∧
      ι ≫ Proj.toSpecZero (homogeneousSubmodule (Fin (N + 1)) ℂ) ≫
        Scheme.Spec.map (CommRingCat.ofHom
          (ProjectiveSpace.degreeZeroEquiv (Fin (N + 1)) ℂ).symm.toRingHom).op = f ∧
      ∃ ℓ : Fin (d + 1) → MvPolynomial (Fin (N + 1)) ℂ,
        (∀ j, ℓ j ≠ 0 ∧ (ℓ j).IsHomogeneous 1) ∧
        (∀ j, IsAffineOpen (ι ⁻¹ᵁ Proj.basicOpen
          (homogeneousSubmodule (Fin (N + 1)) ℂ) (ℓ j))) ∧
        (⨆ j, ι ⁻¹ᵁ Proj.basicOpen
          (homogeneousSubmodule (Fin (N + 1)) ℂ) (ℓ j)) = ⊤ := by
  obtain ⟨P⟩ := (inferInstance : IsProjective f).nonempty_presentation
  have := P.isClosedImmersion
  let e : Proj (homogeneousSubmodule (Fin (P.ambientDimension + 1)) ℂ) ≅
      ProjectiveSpace.{0, 0} (Fin (P.ambientDimension + 1)) (Spec (CommRingCat.of ℂ)) :=
    HodgeAtoms.standardProjectiveComparison P.ambientDimension
  let ι : X ⟶ Proj (homogeneousSubmodule (Fin (P.ambientDimension + 1)) ℂ) := P.immersion ≫ e.inv
  have hι : IsClosedImmersion ι := by dsimp [ι]; infer_instance
  have hbase : ι ≫ Proj.toSpecZero (homogeneousSubmodule (Fin (P.ambientDimension + 1)) ℂ) ≫
      Scheme.Spec.map (CommRingCat.ofHom
        (ProjectiveSpace.degreeZeroEquiv (Fin (P.ambientDimension + 1)) ℂ).symm.toRingHom).op = f := by
    have he : e.hom ≫ ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) (Spec (CommRingCat.of ℂ)) =
        Proj.projToSpec (Fin (P.ambientDimension + 1)) ℂ :=
      IsPullback.isoPullback_hom_fst _
    have hr : algebraMap ℂ (homogeneousSubmodule (Fin (P.ambientDimension + 1)) ℂ 0) =
        (ProjectiveSpace.degreeZeroEquiv (Fin (P.ambientDimension + 1)) ℂ).symm.toRingHom :=
      RingHom.ext fun r => Subtype.ext rfl
    have hz : Proj.toSpecZero (homogeneousSubmodule (Fin (P.ambientDimension + 1)) ℂ) ≫
        Scheme.Spec.map (CommRingCat.ofHom
          (ProjectiveSpace.degreeZeroEquiv (Fin (P.ambientDimension + 1)) ℂ).symm.toRingHom).op =
        Proj.projToSpec (Fin (P.ambientDimension + 1)) ℂ := by
      rw [← hr]
      rfl
    dsimp only [ι]
    rw [Category.assoc, hz, ← he, Iso.inv_hom_id_assoc]
    exact P.immersion_toBase
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian X := {}
  have : TopologicalSpace.NoetherianSpace X := inferInstance
  let 𝓤 : Set (Set X) := {U | ∃ ℓ : MvPolynomial (Fin (P.ambientDimension + 1)) ℂ,
    ℓ ≠ 0 ∧ ℓ.IsHomogeneous 1 ∧
      U = (ι ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (Fin (P.ambientDimension + 1)) ℂ) ℓ : Set X)}
  have hopen : ∀ U ∈ 𝓤, IsOpen U := by
    rintro U ⟨ℓ, -, -, rfl⟩
    exact (ι ⁻¹ᵁ Proj.basicOpen _ ℓ).isOpen
  have havoid : ∀ S : Finset X, ∃ U ∈ 𝓤, (S : Set X) ⊆ U := by
    classical
    intro S
    obtain ⟨ℓ, h0, h1, hS⟩ := HodgeAtoms.exists_linear_form_avoiding (S.image ι)
    exact ⟨_, ⟨ℓ, h0, h1, rfl⟩, fun x hx => hS _ (Finset.mem_image_of_mem _ hx)⟩
  have hdim : topologicalKrullDim (Set.univ : Set X) < ((d + 1 : ℕ) : WithBot ℕ∞) := by
    have h1 := topologicalKrullDim_subspace_le X (Set.univ : Set X)
    rw [h_dim] at h1
    refine h1.trans_lt ?_
    exact_mod_cast Nat.lt_succ_self d
  obtain ⟨u, hu, hcover⟩ :=
    HodgeAtoms.exists_open_cover_of_finite_avoid 𝓤 hopen havoid (d + 1) Set.univ isClosed_univ hdim
  have hu' : ∀ j, ∃ ℓ : MvPolynomial (Fin (P.ambientDimension + 1)) ℂ, ℓ ≠ 0 ∧ ℓ.IsHomogeneous 1 ∧
      u j = (ι ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (Fin (P.ambientDimension + 1)) ℂ) ℓ :
        Set X) := hu
  choose ℓ hℓ0 hℓ1 hℓ using hu'
  refine ⟨P.ambientDimension, ι, hι, hbase, ℓ, fun j => ⟨hℓ0 j, hℓ1 j⟩, fun j => ?_, ?_⟩
  · exact (Proj.isAffineOpen_basicOpen _ (ℓ j)
      ((mem_homogeneousSubmodule _ _).2 (hℓ1 j)) one_pos).preimage ι
  · rw [eq_top_iff]
    intro x _
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcover (Set.mem_univ x))
    rw [hℓ j] at hj
    exact (TopologicalSpace.Opens.mem_iSup).2 ⟨j, hj⟩
