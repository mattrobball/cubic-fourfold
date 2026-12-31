module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_weight_square_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_nonvanishing_bounds

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

/-- Monomial in two degree-one elements of weights `2b` and `2b'` outside a prime ideal:
when `2b ≤ r ≤ 2b'`, some positive-degree monomial `u ^ (2b' - r) * v ^ (r - 2b)`
(with `u` alone when `b = b'`) lies in degree `d`, has weight `d * r`, and stays
outside the prime. Weights are given by an abstract predicate closed under
multiplication, and degrees by a graded ring structure. -/
private lemma exists_pow_mul_pow_weight_notMem_prime {S : Type*} [CommRing S]
    {σ : Type*} [SetLike σ S] [AddSubmonoidClass σ S] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (Wgt : ℕ → ℤ → S → Prop)
    (hWone : Wgt 0 0 1)
    (hWmul : ∀ (d e : ℕ) (k l : ℤ) (x y : S), Wgt d k x → Wgt e l y →
      Wgt (d + e) (k + l) (x * y))
    (𝔭 : Ideal S) [𝔭.IsPrime]
    {b b' r : ℤ} (h1 : 2 * b ≤ r) (h2 : r ≤ 2 * b')
    {u v : S} (hu𝒜 : u ∈ 𝒜 1) (hv𝒜 : v ∈ 𝒜 1)
    (huW : Wgt 1 (2 * b) u) (hvW : Wgt 1 (2 * b') v)
    (hu𝔭 : u ∉ 𝔭) (hv𝔭 : v ∉ 𝔭) :
    ∃ (d : ℕ) (t : S), 0 < d ∧ t ∈ 𝒜 d ∧ Wgt d ((d : ℤ) * r) t ∧ t ∉ 𝔭 := by
  have hWpow : ∀ (n : ℕ) (k : ℤ) (x : S), Wgt 1 k x → Wgt n ((n : ℤ) * k) (x ^ n) := by
    intro n
    induction n with
    | zero =>
      intro k x _
      simpa using hWone
    | succ n ih =>
      intro k x hx
      have hw : ((n + 1 : ℕ) : ℤ) * k = (n : ℤ) * k + k := by push_cast; ring
      rw [hw, pow_succ]
      exact hWmul n 1 _ _ _ _ (ih k x hx) hx
  have h𝒜pow : ∀ (n : ℕ) (x : S), x ∈ 𝒜 1 → x ^ n ∈ 𝒜 n := by
    intro n x hx
    simpa using SetLike.pow_mem_graded n hx
  have hpow𝔭 : ∀ (n : ℕ) (x : S), x ∉ 𝔭 → x ^ n ∉ 𝔭 := by
    intro n x hx
    exact Ideal.mem_primeCompl_iff.mp (pow_mem (Ideal.mem_primeCompl_iff.mpr hx) n)
  have hmul𝔭 : ∀ {x y : S}, x ∉ 𝔭 → y ∉ 𝔭 → x * y ∉ 𝔭 := by
    intro x y hx hy
    exact Ideal.mem_primeCompl_iff.mp
      (mul_mem (Ideal.mem_primeCompl_iff.mpr hx) (Ideal.mem_primeCompl_iff.mpr hy))
  by_cases hbb : b = b'
  · have hr : r = 2 * b := by omega
    refine ⟨1, u, one_pos, hu𝒜, ?_, hu𝔭⟩
    have hw : ((1 : ℕ) : ℤ) * r = 2 * b := by simp [hr]
    rw [hw]
    exact huW
  · set m := (2 * b' - r).toNat with hmdef
    set n := (r - 2 * b).toNat with hndef
    have hm : (m : ℤ) = 2 * b' - r := Int.toNat_of_nonneg (by omega)
    have hn : (n : ℤ) = r - 2 * b := Int.toNat_of_nonneg (by omega)
    have hdpos : 0 < m + n := by
      have h : (0 : ℤ) < ((m + n : ℕ) : ℤ) := by
        push_cast
        rw [hm, hn]
        omega
      exact_mod_cast h
    refine ⟨m + n, u ^ m * v ^ n, hdpos, ?_, ?_, ?_⟩
    · exact SetLike.GradedMul.mul_mem (h𝒜pow m u hu𝒜) (h𝒜pow n v hv𝒜)
    · have hw := hWmul m n _ _ _ _ (hWpow m (2 * b) u huW) (hWpow n (2 * b') v hvW)
      have hweq : ((m + n : ℕ) : ℤ) * r = (m : ℤ) * (2 * b) + (n : ℤ) * (2 * b') := by
        push_cast
        rw [hm, hn]
        ring
      rw [hweq]
      exact hw
    · exact hmul𝔭 (hpow𝔭 m u hu𝔭) (hpow𝔭 n v hv𝔭)

section

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

set_option linter.style.haveILetI false in
/-- Forward direction of `chamberSemistable_iff_occurringWeights`: a semistable point has
occurring character weights `b` and `b'` with `2 * b ≤ r ≤ 2 * b'`. -/
private theorem chamberSemistable_imp_occurringWeights
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (data : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ)
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B data m a) :
    let C := data.nativeCompactification
    letI := C.actionVbar
    letI := C.actionX₂
    let e : splitTorusOver 𝐒 (Fin 1) ≅ TauCeti.SplitTorus.groupScheme ℂ (Fin 1) :=
      splitTorusOverSpecIso ℂ (Fin 1)
    let eX : (splitTorusOver 𝐒 (Fin 1)).X ≅ 𝐆 := (Grp.forget _).mapIso e
    letI : IsMonHom eX.hom := show IsMonHom e.hom.hom.hom from inferInstance
    letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk C.compactification.p) :=
      Mod.scalarRestriction eX.hom (Over.mk C.compactification.p)
    letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk x₂) :=
      Mod.scalarRestriction eX.hom (Over.mk x₂)
    letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
    letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
    let D₀ : QuasicoherentSheaf X₂ := ⟨C.E, inferInstance⟩
    let E₂ : X₂.Modules := (SheafOfModules.symmetricPower X₂.sheaf 2).obj C.E
    let D₂ : QuasicoherentSheaf X₂ := ⟨E₂, inferInstance⟩
    letI : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian x₂
    letI : SheafOfModules.IsCoherent (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X₂.sheaf)) :=
      AlgebraicGeometry.Scheme.isCoherent_unit X₂
    let A := ((gradedSymmetricAlgebra X₂).obj D₂).obj
    let i₂ : C.compactification.Xbar ⟶ Scheme.Modules.projectiveBundle (D₂.obj : X₂.Modules) :=
      C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀
    let i : C.compactification.Xbar ⟶ A.relativeProj :=
      i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom
    letI : IsClosedImmersion C.projectiveEmbedding.left :=
      C.projectiveEmbedding_closedImmersion
    letI : IsClosedImmersion (quadraticVeroneseMap D₀) :=
      quadraticVeroneseMap_isClosedImmersion D₀
    letI : IsClosedImmersion i₂ :=
      inferInstanceAs (IsClosedImmersion
        (C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀))
    letI : IsClosedImmersion i :=
      inferInstanceAs (IsClosedImmersion
        (i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom))
    let W := CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization
      C.actionX₂_trivial
    ∀ (r : ℤ) (hr : r ∈ c.1.2.chamber.twists) (ξ : C.compactification.Xbar),
      ξ ∈ c.1.2.chamber.semistableLocus r hr →
        ∃ b ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
            (C.projectiveEmbedding.left ξ),
          ∃ b' ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
            (C.projectiveEmbedding.left ξ),
            2 * b ≤ r ∧ r ≤ 2 * b' := by
  intro C e eX D₀ E₂ D₂ A i₂ i Wd r hr ξ
  letI := C.actionVbar
  letI := C.actionX₂
  letI : IsMonHom eX.hom := show IsMonHom e.hom.hom.hom from inferInstance
  letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk C.compactification.p) :=
    Mod.scalarRestriction eX.hom (Over.mk C.compactification.p)
  letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk x₂) :=
    Mod.scalarRestriction eX.hom (Over.mk x₂)
  letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
  letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  letI : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian x₂
  letI : SheafOfModules.IsCoherent
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X₂.sheaf)) :=
    AlgebraicGeometry.Scheme.isCoherent_unit X₂
  letI : IsClosedImmersion C.projectiveEmbedding.left :=
    C.projectiveEmbedding_closedImmersion
  letI : IsClosedImmersion (quadraticVeroneseMap D₀) :=
    quadraticVeroneseMap_isClosedImmersion D₀
  letI : IsClosedImmersion i₂ :=
    inferInstanceAs (IsClosedImmersion
      (C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀))
  letI : IsClosedImmersion i :=
    inferInstanceAs (IsClosedImmersion
      (i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom))
  have hiξ : i ξ = (Stack.projectiveBundleIsoRelativeProj D₂).hom
      (quadraticVeroneseMap D₀ (C.projectiveEmbedding.left ξ)) := by
    simp only [i, i₂, Scheme.Hom.comp_apply]
  rw [EmbeddedRelativeGitChamberData.mem_semistableLocus_iff D₂ c.1.2 r hr ξ]
  rintro ⟨V, z, hz, d, hd, t, ht, hnot⟩
  exact weightSection_nonvanishing_bounds x₂ C.E C.linearization C.actionX₂_trivial Wd
    (C.projectiveEmbedding.left ξ) V z (hz.trans hiξ) r d hd t ht hnot

set_option linter.style.haveILetI false in
/-- A point of the compactification is semistable for a selected twist `r` exactly when `r` lies
between twice an occurring character weight and twice another: the doubling comes from the
quadratic Veronese embedding. -/
@[blueprint "chamber_semistable_weight_criterion"]
theorem chamberSemistable_iff_occurringWeights
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (data : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ)
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B data m a) :
    let C := data.nativeCompactification
    letI := C.actionVbar
    letI := C.actionX₂
    let e : splitTorusOver 𝐒 (Fin 1) ≅ TauCeti.SplitTorus.groupScheme ℂ (Fin 1) :=
      splitTorusOverSpecIso ℂ (Fin 1)
    let eX : (splitTorusOver 𝐒 (Fin 1)).X ≅ 𝐆 := (Grp.forget _).mapIso e
    letI : IsMonHom eX.hom := show IsMonHom e.hom.hom.hom from inferInstance
    letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk C.compactification.p) :=
      Mod.scalarRestriction eX.hom (Over.mk C.compactification.p)
    letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk x₂) :=
      Mod.scalarRestriction eX.hom (Over.mk x₂)
    letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
    letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
    let D₀ : QuasicoherentSheaf X₂ := ⟨C.E, inferInstance⟩
    let E₂ : X₂.Modules := (SheafOfModules.symmetricPower X₂.sheaf 2).obj C.E
    let D₂ : QuasicoherentSheaf X₂ := ⟨E₂, inferInstance⟩
    letI : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian x₂
    letI : SheafOfModules.IsCoherent (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X₂.sheaf)) :=
      AlgebraicGeometry.Scheme.isCoherent_unit X₂
    let A := ((gradedSymmetricAlgebra X₂).obj D₂).obj
    let i₂ : C.compactification.Xbar ⟶ Scheme.Modules.projectiveBundle (D₂.obj : X₂.Modules) :=
      C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀
    let i : C.compactification.Xbar ⟶ A.relativeProj :=
      i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom
    letI : IsClosedImmersion C.projectiveEmbedding.left :=
      C.projectiveEmbedding_closedImmersion
    letI : IsClosedImmersion (quadraticVeroneseMap D₀) :=
      quadraticVeroneseMap_isClosedImmersion D₀
    letI : IsClosedImmersion i₂ :=
      inferInstanceAs (IsClosedImmersion
        (C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀))
    letI : IsClosedImmersion i :=
      inferInstanceAs (IsClosedImmersion
        (i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom))
    let W := CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization
      C.actionX₂_trivial
    ∀ (r : ℤ) (hr : r ∈ c.1.2.chamber.twists) (ξ : C.compactification.Xbar),
      ξ ∈ c.1.2.chamber.semistableLocus r hr ↔
        ∃ b ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
            (C.projectiveEmbedding.left ξ),
          ∃ b' ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
            (C.projectiveEmbedding.left ξ),
            2 * b ≤ r ∧ r ≤ 2 * b' := by
  intro C e eX D₀ E₂ D₂ A i₂ i Wd r hr ξ
  letI := C.actionVbar
  letI := C.actionX₂
  letI : IsMonHom eX.hom := show IsMonHom e.hom.hom.hom from inferInstance
  letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk C.compactification.p) :=
    Mod.scalarRestriction eX.hom (Over.mk C.compactification.p)
  letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk x₂) :=
    Mod.scalarRestriction eX.hom (Over.mk x₂)
  letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
  letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  letI : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian x₂
  letI : SheafOfModules.IsCoherent
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X₂.sheaf)) :=
    AlgebraicGeometry.Scheme.isCoherent_unit X₂
  letI : IsClosedImmersion C.projectiveEmbedding.left :=
    C.projectiveEmbedding_closedImmersion
  letI : IsClosedImmersion (quadraticVeroneseMap D₀) :=
    quadraticVeroneseMap_isClosedImmersion D₀
  letI : IsClosedImmersion i₂ :=
    inferInstanceAs (IsClosedImmersion
      (C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀))
  letI : IsClosedImmersion i :=
    inferInstanceAs (IsClosedImmersion
      (i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom))
  let L₂ := sym2Linearization (G := 𝐆) x₂ C.E C.linearization
  have hiξ : i ξ = (Stack.projectiveBundleIsoRelativeProj D₂).hom
      (quadraticVeroneseMap D₀ (C.projectiveEmbedding.left ξ)) := by
    simp only [i, i₂, Scheme.Hom.comp_apply]
  refine ⟨chamberSemistable_imp_occurringWeights v normal x₁ x₂ φ hφ B data m a c r hr ξ,
    fun h ↦ ?_⟩
  rw [EmbeddedRelativeGitChamberData.mem_semistableLocus_iff D₂ c.1.2 r hr ξ]
  obtain ⟨b, hb, b', hb', h1, h2⟩ := h
  obtain ⟨V, z, hz⟩ := A.relativeProjCover.exists_eq (i ξ)
  have hz' := hz.trans hiξ
  obtain ⟨u, hu, hu𝔭⟩ := occurringWeight_square_section x₂ C.E C.linearization
    C.actionX₂_trivial Wd (C.projectiveEmbedding.left ξ) b hb V z hz'
  obtain ⟨v, hv, hv𝔭⟩ := occurringWeight_square_section x₂ C.E C.linearization
    C.actionX₂_trivial Wd (C.projectiveEmbedding.left ξ) b' hb' V z hz'
  have : z.asHomogeneousIdeal.toIdeal.IsPrime := z.isPrime
  let Wgt : ℕ → ℤ → (DirectSum ℕ (fun n ↦ Γ(A.X n, V.toOpens))) → Prop := fun d k x ↦
    ∃ s ∈ symmetricCoordinateWeight x₂ D₂ L₂ V.toOpens d
        (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ k),
      DirectSum.of (fun n ↦ Γ(A.X n, V.toOpens)) d s = x
  have hle : ((Over.forget 𝐒).map (snd 𝐆 (Over.mk x₂))) ⁻¹ᵁ V.toOpens ≤
      ((Over.forget 𝐒).map (ModObj.smul (M := 𝐆) (X := Over.mk x₂))) ⁻¹ᵁ V.toOpens := by
    rw [C.actionX₂_trivial]
  have hWone : Wgt 0 0 1 :=
    ⟨_, symmetricCoordinateWeight_one_mem_rankOne x₂ D₂ L₂ V.toOpens hle,
      DirectSum.of_zero_one (A := fun n ↦ Γ(A.X n, V.toOpens))⟩
  have hWmul : ∀ (d e : ℕ) (k l : ℤ) (x y : DirectSum ℕ (fun n ↦ Γ(A.X n, V.toOpens))),
      Wgt d k x → Wgt e l y → Wgt (d + e) (k + l) (x * y) := by
    rintro d e k l _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨_, symmetricCoordinateWeight_mul_mem_rankOne x₂ D₂ L₂ V.toOpens V.property hs ht,
      (DirectSum.of_mul_of (A := fun n ↦ Γ(A.X n, V.toOpens)) s t).symm⟩
  obtain ⟨d, _, hd, -, ⟨t, ht, rfl⟩, ht𝔭⟩ :=
    exists_pow_mul_pow_weight_notMem_prime (A.gradedSectionsGrading V.toOpens) Wgt hWone
      hWmul z.asHomogeneousIdeal.toIdeal h1 h2 (A.of_mem_gradedSectionsGrading 1 u)
      (A.of_mem_gradedSectionsGrading 1 v) ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hu𝔭 hv𝔭
  exact ⟨V, z, hz, d, hd, t, ht, ht𝔭⟩


end

end HodgeAtoms
