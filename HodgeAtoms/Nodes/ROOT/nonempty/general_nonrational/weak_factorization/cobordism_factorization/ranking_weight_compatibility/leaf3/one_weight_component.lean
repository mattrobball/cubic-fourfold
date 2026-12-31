module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Connected.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus.fixed_point_representability_alg_closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1_public.ofLinearization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_weights_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.pure_weight_fixed_points

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

/-- In a Jacobson space, if a continuous map sends every closed point into one of
finitely many pairwise disjoint closed sets, then it sends every point into one of
them (closed points are dense and a finite union of closed sets is closed), and
every connected component maps into a unique one of them (a preconnected set
covered by two closed sets disjoint on it lies in one of them). -/
private theorem connectedComponent_image_subset_unique_of_finite_cover
    {Z Y B : Type*} [TopologicalSpace Z] [TopologicalSpace Y] [JacobsonSpace Z]
    {g : Z → Y} (hg : Continuous g)
    {F : B → Set Y} (hFclosed : ∀ b, IsClosed (F b))
    (hFdisj : ∀ b c : B, b ≠ c → Disjoint (F b) (F c))
    {s : Finset B}
    (hcover : ∀ z : Z, IsClosed ({z} : Set Z) → ∃ b ∈ s, g z ∈ F b) :
    ∀ z : Z, ∃! b : B, g '' connectedComponent z ⊆ F b := by
  classical
  have hcoverAll : ∀ z : Z, ∃ b ∈ s, g z ∈ F b := by
    have hUclosed : IsClosed (⋃ b ∈ s, g ⁻¹' F b) :=
      isClosed_biUnion_finset fun b _ => (hFclosed b).preimage hg
    have hsub : closedPoints Z ⊆ ⋃ b ∈ s, g ⁻¹' F b := by
      intro z hz
      obtain ⟨b, hb, hgb⟩ := hcover z hz
      exact Set.mem_biUnion hb hgb
    have huniv : (Set.univ : Set Z) ⊆ ⋃ b ∈ s, g ⁻¹' F b := by
      have h := closure_minimal hsub hUclosed
      rwa [closure_closedPoints] at h
    intro z
    obtain ⟨b, hb, hmem⟩ := Set.mem_iUnion₂.mp (huniv (Set.mem_univ z))
    exact ⟨b, hb, hmem⟩
  intro z
  obtain ⟨b₀, hb₀s, hb₀⟩ := hcoverAll z
  have hzmem : z ∈ connectedComponent z :=
    isConnected_singleton.subset_connectedComponent (Set.mem_singleton z)
      (Set.mem_singleton z)
  refine ⟨b₀, ?_, ?_⟩
  · have hcovercomp : connectedComponent z ⊆
        (g ⁻¹' F b₀) ∪ ⋃ b ∈ s.erase b₀, g ⁻¹' F b := by
      intro x _
      obtain ⟨b, hbs, hgb⟩ := hcoverAll x
      by_cases hb0 : b = b₀
      · subst hb0
        exact Or.inl hgb
      · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hb0, hbs⟩) hgb)
    have hdisjcomp : connectedComponent z ∩
        ((g ⁻¹' F b₀) ∩ ⋃ b ∈ s.erase b₀, g ⁻¹' F b) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨_, hx0, hxU⟩
      obtain ⟨b, hb, hgb⟩ := Set.mem_iUnion₂.mp hxU
      have hbne : b ≠ b₀ := (Finset.mem_erase.mp hb).1
      exact Set.disjoint_left.mp (hFdisj b b₀ hbne) hgb hx0
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp
        isPreconnected_connectedComponent) _ _ ((hFclosed b₀).preimage hg)
        (isClosed_biUnion_finset fun b _ => (hFclosed b).preimage hg)
        hcovercomp hdisjcomp with h | h
    · exact Set.image_subset_iff.mpr h
    · exfalso
      have hz2 := h hzmem
      obtain ⟨b, hb, hgb⟩ := Set.mem_iUnion₂.mp hz2
      have hbne : b ≠ b₀ := (Finset.mem_erase.mp hb).1
      exact Set.disjoint_left.mp (hFdisj b b₀ hbne) hgb hb₀
  · intro b hb
    by_contra hne
    have hgz : g z ∈ g '' connectedComponent z := ⟨z, hzmem, rfl⟩
    exact Set.disjoint_left.mp (hFdisj b b₀ hne) (hb hgz) hb₀

/-- In a compact Jacobson space, if every closed point maps into some `F b`, and at
such an incidence membership in the open set `U c` holds exactly for `c = b`, then
finitely many of the `F b` already cover every closed point: the preimages of the
`U b` are open and cover every closed point, hence (the complement of their union
being closed in a Jacobson space) every point, and compactness gives a finite
subcover; the singleton property turns membership in a member of the finite
subcover back into membership in the corresponding `F b`. -/
private theorem finiteSubcover_closedPoints_open_singleton
    {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    [CompactSpace Z] [JacobsonSpace Z]
    {g : Z → Y} (hg : Continuous g)
    {F U : ℤ → Set Y} (hUopen : ∀ b, IsOpen (U b))
    (hcover : ∀ z : Z, IsClosed ({z} : Set Z) → ∃ b, g z ∈ F b)
    (hsingle : ∀ (z : Z) (b c : ℤ), IsClosed ({z} : Set Z) → g z ∈ F b →
      (g z ∈ U c ↔ c = b)) :
    ∃ s : Finset ℤ, ∀ z : Z, IsClosed ({z} : Set Z) → ∃ b ∈ s, g z ∈ F b := by
  classical
  have hopen : ∀ b, IsOpen (g ⁻¹' U b) := fun b => (hUopen b).preimage hg
  have hclosedmem : ∀ z : Z, IsClosed ({z} : Set Z) → ∃ b, z ∈ g ⁻¹' U b := by
    intro z hz
    obtain ⟨b, hb⟩ := hcover z hz
    exact ⟨b, (hsingle z b b hz hb).mpr rfl⟩
  have hunion : (⋃ b, g ⁻¹' U b) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    by_contra hz
    have hWclosed : IsClosed (⋃ b, g ⁻¹' U b)ᶜ :=
      isClosed_compl_iff.mpr (isOpen_iUnion hopen)
    have hclosure := JacobsonSpace.closure_inter_closedPoints hWclosed
    have hinter : ((⋃ b, g ⁻¹' U b)ᶜ ∩ closedPoints Z).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, closure_empty] at hclosure
      have hzW : z ∈ (⋃ b, g ⁻¹' U b)ᶜ := hz
      rw [← hclosure] at hzW
      exact Set.notMem_empty z hzW
    obtain ⟨w, hwW, hwcp⟩ := hinter
    obtain ⟨b, hb⟩ := hclosedmem w (mem_closedPoints_iff.mp hwcp)
    exact hwW (Set.mem_iUnion_of_mem b hb)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun b => g ⁻¹' U b) hopen
    (by rw [hunion])
  refine ⟨s, fun z hz => ?_⟩
  obtain ⟨b, hbs, hb⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ z))
  obtain ⟨b₀, hb₀⟩ := hcover z hz
  have hbb₀ : b = b₀ := (hsingle z b₀ b hz hb₀).mp hb
  exact ⟨b, hbs, hbb₀ ▸ hb₀⟩

section
variable {K : Type} [Field K] [IsAlgClosed K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- For every compactified-cobordism datum `data`, every connected component of the scheme-theoretic
fixed locus of its open cobordism `B` maps via the compactification open immersion and the given
equivariant closed immersion into `P_{X₂}(Sym E)` into the image of a unique canonical closed
immersion `P_{X₂}(Sym E_b) ↪ P_{X₂}(Sym E)` for a character `b ∈ ℤ` of the `G_m` character
lattice. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.one_weight_component"]
theorem oneWeightComponent
    {V : Scheme} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (data : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B) :
    let C := data.nativeCompactification
    letI := C.actionX₂
    letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
    letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
    let rep : ∃ (F : Over 𝐒) (i : F ⟶ Over.mk v),
      IsClosedImmersion i.left ∧
      ∀ (T : Over 𝐒) (f : T ⟶ Over.mk v),
        f ∈ (fixedPointFunctor 𝐆 (Over.mk v)).obj (Opposite.op T) ↔
          ∃ g : T ⟶ F, g ≫ i = f := by
      obtain ⟨F, i, hclosed, _, _, _, _, hpoints⟩ :=
        @fixedPointFunctor_representable_algClosed K _ _ (Over.mk v) _
          ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
      exact ⟨F, i, hclosed, fun T => (hpoints T).2⟩
    let D : CharacterWeightDecomposition x₂ C.E C.linearization C.actionX₂_trivial :=
      CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization C.actionX₂_trivial
    let Z : Over 𝐒 := schemeFixedLocus 𝐆 (Over.mk v) rep
    let i : Z ⟶ Over.mk v := rep.choose_spec.choose
    let Eb : ℤ → X₂.Modules := fun b => (D.summand b).toSheafOfModules
    letI : ∀ b : ℤ, (Eb b).IsQuasicoherent :=
      (characterWeightSummand_projectiveBundle_closedImmersions x₂ C.E C.linearization
        C.actionX₂_trivial D).choose
    letI : ∀ b : ℤ, Epi ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ D.projection b) := fun b =>
      have : Epi (D.projection b) :=
        SplitEpi.epi ⟨(D.summand b).ι, D.inclusion_projection b⟩
      epi_comp _ _
    let emb : (b : ℤ) → (Eb b).projectiveBundle ⟶ C.E.projectiveBundle := fun b =>
      Scheme.Modules.projectiveBundleMap (𝟙 X₂) C.E (Eb b)
        ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ D.projection b)
    ∀ z : Z.left,
      ∃! b : ℤ,
        (i.left ≫ C.compactification.j ≫ C.projectiveEmbedding.left) '' connectedComponent z ⊆
          Set.range (emb b) := by
  intro C rep D Z i Eb emb
  letI : ModObj 𝐆 (Over.mk x₂) := C.actionX₂
  letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
  letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  have qc : ∀ b : ℤ, (Eb b).IsQuasicoherent :=
    (characterWeightSummand_projectiveBundle_closedImmersions x₂ C.E C.linearization
      C.actionX₂_trivial D).choose
  have epi : ∀ b : ℤ, Epi ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ D.projection b) :=
    fun b =>
      have : Epi (D.projection b) :=
        SplitEpi.epi ⟨(D.summand b).ι, D.inclusion_projection b⟩
      epi_comp _ _
  letI : ∀ b : ℤ, (Eb b).IsQuasicoherent := qc
  letI : ∀ b : ℤ, Epi ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ D.projection b) := epi
  haveI : IsClosedImmersion i.left := rep.choose_spec.choose_spec.1
  have hg : Continuous ⇑(i.left ≫ C.compactification.j ≫ C.projectiveEmbedding.left) :=
    (i.left ≫ C.compactification.j ≫ C.projectiveEmbedding.left).continuous
  haveI : CompactSpace ↥(Over.mk v).left := QuasiCompact.compactSpace_of_compactSpace v
  haveI : CompactSpace Z.left := QuasiCompact.compactSpace_of_compactSpace i.left
  haveI : JacobsonSpace Z.left :=
    AlgebraicGeometry.LocallyOfFiniteType.jacobsonSpace (i.left ≫ v)
  have hleaf2 := characterWeightSummand_projectiveBundle_closedImmersions x₂ C.E
    C.linearization C.actionX₂_trivial D
  have hclosedEmb : ∀ b : ℤ, IsClosedImmersion (emb b) := hleaf2.choose_spec.2.1
  have hdisj : ∀ b c : ℤ, b ≠ c →
      Disjoint (Set.range ⇑(emb b)) (Set.range ⇑(emb c)) := hleaf2.choose_spec.2.2.2
  have hpure : ∀ z : Z.left, IsClosed ({z} : Set Z.left) →
      ∃! b : ℤ, (i.left ≫ C.compactification.j ≫ C.projectiveEmbedding.left) z ∈
        Set.range ⇑(emb b) := by
    intro z hz
    exact pureWeightFixedPoints v normal x₁ x₂ φ hφ B data z hz
  have hcover : ∀ z : Z.left, IsClosed ({z} : Set Z.left) →
      ∃ b : ℤ, (i.left ≫ C.compactification.j ≫ C.projectiveEmbedding.left) z ∈
        Set.range ⇑(emb b) :=
    fun z hz => (hpure z hz).exists
  have hsingle : ∀ (z : Z.left) (b c : ℤ), IsClosed ({z} : Set Z.left) →
      (i.left ≫ C.compactification.j ≫ C.projectiveEmbedding.left) z ∈
        Set.range ⇑(emb b) →
      ((i.left ≫ C.compactification.j ≫ C.projectiveEmbedding.left) z ∈
        {pt : C.E.projectiveBundle |
          c ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial D pt} ↔
        c = b) := by
    intro z b c _hz hb
    have hocc := occurringCharacterWeights_of_summand_point x₂ C.E C.linearization
      C.actionX₂_trivial D b qc
      ((i.left ≫ C.compactification.j ≫ C.projectiveEmbedding.left) z) hb
    show c ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial D
        ((i.left ≫ C.compactification.j ≫ C.projectiveEmbedding.left) z) ↔ c = b
    rw [hocc]
    exact Set.mem_singleton_iff
  have hUopen : ∀ b : ℤ, IsOpen {pt : C.E.projectiveBundle |
      b ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial D pt} :=
    fun b => occurringWeightSet_isOpen x₂ C.E C.linearization C.actionX₂_trivial D b
  obtain ⟨s, hs⟩ := finiteSubcover_closedPoints_open_singleton hg hUopen hcover hsingle
  intro z
  exact connectedComponent_image_subset_unique_of_finite_cover hg
    (fun b => (IsClosedImmersion.iff_isPreimmersion.mp (hclosedEmb b)).2) hdisj hs z

end

end HodgeAtoms
