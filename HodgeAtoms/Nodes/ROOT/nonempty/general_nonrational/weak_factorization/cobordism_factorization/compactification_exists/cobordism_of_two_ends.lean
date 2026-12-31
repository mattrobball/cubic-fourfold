module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits.representative_stable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.of_geometric_quotients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.end_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.end_no_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.open_piece_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.translation_weight
import TauCeti.AlgebraicGeometry.Scheme.IntegrallyClosed

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒

/-- A unit whose translation is the identity is `1`, if there is an invertible function of weight one
on a nonempty open. -/
theorem eq_one_of_translation_eq_id {V : Scheme} (v : V ⟶ 𝐒) [ModObj 𝐆 (Over.mk v)]
    (A : V.Opens) (hA : (A : Set V).Nonempty) (h : Γ(V, A)) (hbas : A ≤ V.basicOpen h)
    (hle : (snd 𝐆 (Over.mk v)).left ⁻¹ᵁ A ≤ (γ[𝐆, Over.mk v]).left ⁻¹ᵁ A)
    (hh : (γ[𝐆, Over.mk v]).left.appLE A ((snd 𝐆 (Over.mk v)).left ⁻¹ᵁ A) hle h =
      (fst 𝐆 (Over.mk v)).left.appLE ⊤ ((snd 𝐆 (Over.mk v)).left ⁻¹ᵁ A) le_top
          (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
        (snd 𝐆 (Over.mk v)).left.appLE A ((snd 𝐆 (Over.mk v)).left ⁻¹ᵁ A) le_rfl h) (u : Kˣ)
    (hu : (translation v u).hom = 𝟙 _) : u = 1 := by
  have h1 : ∀ (t : Over.mk v ⟶ Over.mk v), t = 𝟙 _ → ∀ e : A ≤ t.left ⁻¹ᵁ A,
      t.left.appLE A A e h = h := by
    rintro _ rfl e
    have h2 : (𝟙 V : V ⟶ V).appLE A A e = 𝟙 _ := by
      simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
      exact (Category.id_comp _).trans (V.presheaf.map_id _)
    exact ConcreteCategory.congr_hom h2 h
  have hle' : A ≤ (translation v u).hom.left ⁻¹ᵁ A := by rw [hu]; exact le_rfl
  have h3 := translation_appLE_of_weight_one v A h hle hh u hle'
  rw [h1 _ hu] at h3
  have hunit : IsUnit h := by
    have h4 := Scheme.isUnit_res_of_le_basicOpen V h hbas
    have h5 : V.presheaf.map (homOfLE (hbas.trans (V.basicOpen_le h))).op h = h :=
      ConcreteCategory.congr_hom (V.presheaf.map_id _) h
    rwa [h5] at h4
  have : Nonempty A := hA.to_subtype
  have : Nontrivial Γ(V, A) := inferInstance
  let r : K →+* Γ(V, A) := (V.presheaf.map (homOfLE (le_top : A ≤ ⊤)).op).hom.comp
    (v.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)
  have h6 : r (u : K) = 1 := by
    have h7 : r (u : K) * h = 1 * h := h3.symm.trans (one_mul h).symm
    exact hunit.mul_right_cancel h7
  exact Units.ext (r.injective (h6.trans (map_one r).symm))

variable [IsAlgClosed K] [CharZero K]

/-- Let a proper normal variety `Z` with an action of the rank-one torus contain, for each of the two
ends, an equivariant open piece `L e` that the torus contracts onto a fixed section over a variety
`X e`, such that the piece without its section is a good quotient onto `X e` with local invertible
functions of weight one. If a morphism `f : X₁ ⟶ X₂` is compatible with the two projections where the
pieces meet, then the complement of the two sections is a birational cobordism for `f`. -/
@[blueprint "birational_cobordism_of_two_ends"]
theorem exists_birationalCobordism_of_twoEnds {Z : Scheme} (z : Z ⟶ 𝐒) [IsIntegral Z] [IsProper z]
    (normal : ∀ x : Z, IsIntegrallyClosed (Z.presheaf.stalk x)) [ModObj 𝐆 (Over.mk z)]
    (O : Z.Opens) [IsIntegral O.toScheme] [QuasiCompact (O.ι ≫ z)]
    (normalO : ∀ x : O.toScheme, IsIntegrallyClosed (O.toScheme.presheaf.stalk x))
    (X : Bool → Scheme) (x : ∀ e, X e ⟶ 𝐒) [∀ e, IsIntegral (X e)] [∀ e, IsSeparated (x e)]
    [∀ e, LocallyOfFiniteType (x e)] [∀ e, QuasiCompact (x e)]
    (L : Bool → Over 𝐒) [∀ e, ModObj 𝐆 (L e)] (P : Bool → Scheme) (w : ∀ e, P e ⟶ 𝐒)
    [∀ e, ModObj 𝐆 (Over.mk (w e))]
    (k : ∀ e, L e ⟶ Over.mk z) [∀ e, IsModHom 𝐆 (k e)] [∀ e, IsOpenImmersion (k e).left]
    (p : ∀ e, L e ⟶ Over.mk (x e)) [∀ e, IsAffineHom (p e).left]
    (hp : ∀ e, γ[𝐆, L e] ≫ p e = snd 𝐆 (L e) ≫ p e)
    (s : ∀ e, Over.mk (x e) ⟶ L e)
    (hs : ∀ e, (𝐆 ◁ s e) ≫ γ[𝐆, L e] = snd 𝐆 (Over.mk (x e)) ≫ s e)
    (c : ∀ e, 𝐀 ⊗ L e ⟶ L e)
    (hc : ∀ e, (OrbitLimits.construction z normal).val.1 e ▷ L e ≫ c e = γ[𝐆, L e])
    (h0 : ∀ e, ((λ_ (L e)).inv ≫ (OrbitLimits.construction z normal).val.2.1 ▷ L e) ≫ c e =
      p e ≫ s e)
    (hO : ∀ t : Z, t ∈ O ↔ ∀ e, t ∉ Set.range (s e ≫ k e).left)
    (hdis : ∀ e e', e ≠ e' → Disjoint (Set.range (k e).left) (Set.range (s e' ≫ k e').left))
    (m : ∀ e, Over.mk (w e) ⟶ L e) [∀ e, IsModHom 𝐆 (m e)] [∀ e, IsOpenImmersion (m e).left]
    (hm : ∀ e, Set.range (m e).left = (Set.range (s e).left)ᶜ)
    (hq0 : ∀ e, γ[𝐆, Over.mk (w e)] ≫ m e ≫ p e = snd 𝐆 (Over.mk (w e)) ≫ m e ≫ p e)
    (hgood : ∀ e, affineGoodQuotient 𝐆 (Over.mk (w e)) (Over.mk (x e)) inferInstance (m e ≫ p e) (hq0 e))
    (H : ∀ e (y : X e), ∃ (A : (X e).Opens) (h : Γ(P e, (m e ≫ p e).left ⁻¹ᵁ A))
      (hle : (snd 𝐆 (Over.mk (w e))).left ⁻¹ᵁ ((m e ≫ p e).left ⁻¹ᵁ A) ≤
        (γ[𝐆, Over.mk (w e)]).left ⁻¹ᵁ ((m e ≫ p e).left ⁻¹ᵁ A)), y ∈ A ∧ IsAffineOpen A ∧
      (m e ≫ p e).left ⁻¹ᵁ A ≤ (P e).basicOpen h ∧
      (γ[𝐆, Over.mk (w e)]).left.appLE ((m e ≫ p e).left ⁻¹ᵁ A)
          ((snd 𝐆 (Over.mk (w e))).left ⁻¹ᵁ ((m e ≫ p e).left ⁻¹ᵁ A)) hle h =
        (fst 𝐆 (Over.mk (w e))).left.appLE ⊤ ((snd 𝐆 (Over.mk (w e))).left ⁻¹ᵁ ((m e ≫ p e).left ⁻¹ᵁ A)) le_top
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
          (snd 𝐆 (Over.mk (w e))).left.appLE ((m e ≫ p e).left ⁻¹ᵁ A)
            ((snd 𝐆 (Over.mk (w e))).left ⁻¹ᵁ ((m e ≫ p e).left ⁻¹ᵁ A)) le_rfl h)
    (φ : (X false).PartialIso (X true)) (hφ : φ.IsOver (x false) (x true)) (f : X false ⟶ X true)
    (hf : f.toRationalMap = φ.toRationalMap)
    (hcomp : ∀ {T : Scheme} (a : T ⟶ (L false).left) (b : T ⟶ (L true).left),
      a ≫ (k false).left = b ≫ (k true).left → a ≫ (p false).left ≫ f = b ≫ (p true).left) :
    ∃ stableO : (letI := action z
        ∀ (u : Kˣ) (x : closedPoints Z), x.val ∈ O → (u • x).val ∈ O),
      letI := openAction z O stableO
      ∃ B : BirationalCobordism (O.ι ≫ z) normalO (x false) (x true) φ hφ,
        B.sourceOpen = O.ι ⁻¹ᵁ (k false).left.opensRange ∧
        B.targetOpen = O.ι ⁻¹ᵁ (k true).left.opensRange ∧
        (∀ {T : Scheme} (a : T ⟶ B.sourceOpen.toScheme) (b : T ⟶ (L false).left),
          a ≫ B.sourceOpen.ι ≫ O.ι = b ≫ (k false).left →
            a ≫ B.piMinus.left ≫ B.kappa1.hom = b ≫ (p false).left) ∧
        ∀ {T : Scheme} (a : T ⟶ B.targetOpen.toScheme) (b : T ⟶ (L true).left),
          a ≫ B.targetOpen.ι ≫ O.ι = b ≫ (k true).left →
            a ≫ B.piPlus.left ≫ B.kappa2.hom = b ≫ (p true).left := by
  have hsk : ∀ e, Set.range (s e ≫ k e).left ⊆ Set.range (k e).left := by
    rintro e _ ⟨t, rfl⟩
    exact ⟨(s e).left t, (Scheme.Hom.comp_apply _ _ _).symm⟩
  -- stability of the complement of the sections
  have hfix : ∀ e (u : Kˣ) (t : closedPoints Z), letI := action z
      t.val ∈ Set.range (s e ≫ k e).left ↔ (u • t).val ∈ Set.range (s e ≫ k e).left := by
    intro e u t
    let act : ModObj 𝐆 (Over.mk (x e)) := ModObj.trivialAction 𝐆 (Over.mk (x e))
    have hk : γ[𝐆, L e] ≫ k e = (𝐆 ◁ k e) ≫ γ[𝐆, Over.mk z] := IsModHom.smul_hom
    have h1 : IsModHom 𝐆 (s e ≫ k e) := ⟨by
      change snd 𝐆 (Over.mk (x e)) ≫ s e ≫ k e = (𝐆 ◁ (s e ≫ k e)) ≫ γ[𝐆, Over.mk z]
      rw [← Category.assoc, ← hs, Category.assoc, hk, MonoidalCategory.whiskerLeft_comp,
        Category.assoc]⟩
    exact smul_mem_range_of_isModHom z (s e ≫ k e) u t
  have stableO : (letI := action z
      ∀ (u : Kˣ) (x : closedPoints Z), x.val ∈ O → (u • x).val ∈ O) := by
    intro u t ht
    exact (hO _).mpr fun e h => (hO _).mp ht e ((hfix e u t).mpr h)
  refine ⟨stableO, ?_⟩
  let actO := openAction z O stableO
  let iO : Over.mk (O.ι ≫ z) ⟶ Over.mk z := Over.homMk O.ι rfl
  have hiO : IsModHom 𝐆 iO := openAction_equivariant z O stableO
  have hmonoO : Mono iO := Over.mono_of_mono_left iO
  -- the pieces as opens of `Z`
  let D : Bool → Z.Opens := fun e => (k e).left.opensRange
  have stableD : ∀ e, (letI := action z
      ∀ (u : Kˣ) (x : closedPoints Z), x.val ∈ D e → (u • x).val ∈ D e) := fun e u t ht =>
    (smul_mem_range_of_isModHom z (k e) u t).mp ht
  have hxs : ∀ e, IsSeparated (Over.mk (x e)).hom := fun e => (inferInstance : IsSeparated (x e))
  have hXne : ∀ e, Nonempty (X e) := fun e => inferInstance
  have hDne : ∀ e, Nonempty (D e).toScheme := fun e =>
    ⟨⟨(k e).left ((s e).left (hXne e).some), ⟨_, rfl⟩⟩⟩
  have hDint : ∀ e, IsIntegral (D e).toScheme := fun e => inferInstance
  have hZn : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian z
  have hZc : CompactSpace Z := (quasiCompact_iff_compactSpace (f := z)).mp inferInstance
  have hZN : IsNoetherian Z := {}
  have hDqc : ∀ e, QuasiCompact ((D e).ι ≫ z) := fun e => inferInstance
  have normalD : ∀ e, ∀ t : (D e).toScheme,
      IsIntegrallyClosed ((D e).toScheme.presheaf.stalk t) := fun e t =>
    ((Scheme.Hom.isDomain_and_isIntegrallyClosed_stalk_iff_of_isOpenImmersion (D e).ι t).mp
      ⟨inferInstance, normal _⟩).2
  have hrep := representative_complement_of_ends z normal O D normalO stableO normalD stableD
    (fun e => quasiElementary_range z (k e) (p e) (hp e) (D e) rfl (normalD e) (stableD e))
    (fun e t ht => by
      obtain ⟨y, hy, hy'⟩ := exists_limit_of_contraction z normal (k e) (p e) (s e) (c e) e (hc e)
        (h0 e) t ht
      exact ⟨y, hy, hsk e hy', fun h => (hO _).mp h e hy'⟩)
    (fun y hy => by
      by_contra hno
      exact hy ((hO _).mpr fun e h => hno ⟨e, hsk e h⟩))
  let U : Bool → O.toScheme.Opens := fun e => O.ι ⁻¹ᵁ D e
  -- the punctured pieces
  have hmem : ∀ e (t : (L e).left), (k e).left t ∈ O ↔ t ∉ Set.range (s e).left := by
    intro e t
    rw [hO]
    constructor
    · rintro h ⟨y, rfl⟩
      exact h e ⟨y, Scheme.Hom.comp_apply _ _ _⟩
    · rintro h e' ⟨y, hy⟩
      by_cases hee : e = e'
      · subst hee
        exact h ⟨y, (k e).left.isOpenEmbedding.injective
          ((Scheme.Hom.comp_apply _ _ _).symm.trans hy)⟩
      · exact Set.disjoint_left.mp (hdis e e' hee) ⟨t, rfl⟩ ⟨y, hy⟩
  have hmO : ∀ e, Set.range (m e ≫ k e).left ⊆ (O : Set Z) := by
    rintro e _ ⟨t, rfl⟩
    have h1 : (m e).left t ∉ Set.range (s e).left := by
      have h2 : (m e).left t ∈ Set.range (m e).left := ⟨t, rfl⟩
      rwa [hm e] at h2
    exact (congrArg (· ∈ O) (Scheme.Hom.comp_apply (m e).left (k e).left t)).mpr
      ((hmem e _).mpr h1)
  have key : ∀ e, ∃ m' : Over.mk (w e) ⟶ Over.mk (O.ι ≫ z), IsModHom 𝐆 m' ∧ IsOpenImmersion m'.left ∧
      m' ≫ iO = m e ≫ k e ∧ ((U e : Set O.toScheme) = Set.range m'.left) := by
    intro e
    let l : P e ⟶ O.toScheme := IsOpenImmersion.lift O.ι (m e ≫ k e).left (by
      rw [Scheme.Opens.range_ι]
      exact hmO e)
    have hl : l ≫ O.ι = (m e ≫ k e).left := IsOpenImmersion.lift_fac _ _ _
    let m' : Over.mk (w e) ⟶ Over.mk (O.ι ≫ z) := Over.homMk l (by
      change l ≫ O.ι ≫ z = w e
      rw [← Category.assoc, hl]
      exact Over.w (m e ≫ k e))
    have hm' : m' ≫ iO = m e ≫ k e := by ext1; exact hl
    have h1 : γ[𝐆, Over.mk (w e)] ≫ m e = (𝐆 ◁ m e) ≫ γ[𝐆, L e] := IsModHom.smul_hom
    have h2 : γ[𝐆, L e] ≫ k e = (𝐆 ◁ k e) ≫ γ[𝐆, Over.mk z] := IsModHom.smul_hom
    have h3 : γ[𝐆, Over.mk (O.ι ≫ z)] ≫ iO = (𝐆 ◁ iO) ≫ γ[𝐆, Over.mk z] := IsModHom.smul_hom
    have hopen : IsOpenImmersion (l ≫ O.ι) := by
      rw [hl, Over.comp_left]
      infer_instance
    refine ⟨m', ⟨?_⟩, IsOpenImmersion.of_comp l O.ι, hm', ?_⟩
    · rw [← cancel_mono iO]
      refine (Category.assoc _ _ _).trans ?_
      rw [hm', ← Category.assoc, h1, Category.assoc, h2]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg ((𝐆 ◁ m') ≫ ·) h3.symm)
      rw [← Category.assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← MonoidalCategory.whiskerLeft_comp, hm']
    · have hlk : ∀ t : P e, (O.ι (l t) : Z) = (k e).left ((m e).left t) := fun t =>
        (Scheme.Hom.comp_apply _ _ _).symm.trans
          ((congrArg (fun g : P e ⟶ Z => g t) hl).trans (Scheme.Hom.comp_apply _ _ _))
      ext t
      constructor
      · rintro ⟨q, hq⟩
        have h4 : q ∉ Set.range (s e).left := (hmem e q).mp (by
          rw [hq]
          exact t.2)
        have h5 : q ∈ Set.range (m e).left := by rw [hm e]; exact h4
        obtain ⟨r, rfl⟩ := h5
        exact ⟨r, O.ι.isOpenEmbedding.injective ((hlk r).trans hq)⟩
      · rintro ⟨r, rfl⟩
        exact ⟨(m e).left r, (hlk r).symm⟩
  choose m' hm'1 hm'2 hm'3 hm'4 using key
  have hPne : ∀ e, Nonempty (P e) := by
    intro e
    have h1 : Surjective (m e ≫ p e).left := (hgood e).2.1
    obtain ⟨t, -⟩ := (m e ≫ p e).left.surjective (hXne e).some
    exact ⟨t⟩
  have hUne : ∀ e, (U e : Set O.toScheme).Nonempty := fun e =>
    ⟨(m' e).left (hPne e).some, by rw [hm'4 e]; exact ⟨_, rfl⟩⟩
  have stableU := fun e => OrbitLimits.representative_stable (O.ι ≫ z) normalO e (U e) (hrep e)
  have hquot := fun e => exists_geometricQuotient_of_openImmersion (O.ι ≫ z) normalO (w e) (m' e)
    (U e) (hm'4 e) (hUne e) (stableU e) (x e) (m e ≫ p e) (hq0 e) (hgood e) (H e)
  choose q hq hqP using hquot
  have effective : ∀ u : Kˣ, (translation (O.ι ≫ z) u).hom = 𝟙 _ → u = 1 := by
    intro u hu
    obtain ⟨A, h, hle, hyA, -, hbas, hh⟩ := H false (hXne false).some
    have h1 : Surjective (m false ≫ p false).left := (hgood false).2.1
    obtain ⟨t, ht⟩ := (m false ≫ p false).left.surjective (hXne false).some
    have h2 : (translation (w false) u).hom = 𝟙 _ := by
      have h3 : Mono (m' false) := Over.mono_of_mono_left (m' false)
      have h4 : (translation (w false) u).hom ≫ m' false =
          m' false ≫ (translation (O.ι ≫ z) u).hom := by
        rw [translation_eq, translation_eq]
        exact TauCeti.translation_hom_comp _ _
      rw [← cancel_mono (m' false), h4, hu, Category.comp_id, Category.id_comp]
    exact eq_one_of_translation_eq_id (w false) _ ⟨t, by
      change (m false ≫ p false).left t ∈ A
      rw [ht]; exact hyA⟩ h hbas hle hh u h2
  -- points of the pieces in `O` lift to the punctured pieces
  have hlift : ∀ e {T : Scheme} (a : T ⟶ O.toScheme) (b : T ⟶ (L e).left),
      a ≫ O.ι = b ≫ (k e).left →
        ∃ b' : T ⟶ P e, b' ≫ (m e).left = b ∧ b' ≫ (m' e).left = a := by
    intro e T a b hab
    let b' : T ⟶ P e := IsOpenImmersion.lift (m e).left b (by
      rw [hm e]
      rintro _ ⟨t, rfl⟩
      refine (hmem e _).mp ?_
      have h1 : (k e).left (b t) = O.ι (a t) :=
        (Scheme.Hom.comp_apply _ _ _).symm.trans
          ((congrArg (fun g : T ⟶ Z => g t) hab.symm).trans (Scheme.Hom.comp_apply _ _ _))
      rw [h1]
      exact (a t).2)
    have hb' : b' ≫ (m e).left = b := IsOpenImmersion.lift_fac _ _ _
    refine ⟨b', hb', ?_⟩
    have h2 : (m' e).left ≫ O.ι = (m e).left ≫ (k e).left := congrArg Over.Hom.left (hm'3 e)
    rw [← cancel_mono O.ι, Category.assoc, h2, ← Category.assoc, hb', hab]
  obtain ⟨B, h₁, h₂, hB₁, hB₂⟩ := exists_birationalCobordism_of_geometricQuotients (O.ι ≫ z) normalO
    effective (x false) (x true) φ hφ f hf (hrep false) (hrep true) (hUne false) (hUne true)
    (stableU false) (stableU true) (q false) (q true) (hq false) (hq true) (by
      have hr : ∀ e, U false ⊓ U true ≤ U e := by
        intro e
        cases e
        · exact inf_le_left
        · exact inf_le_right
      let T : Scheme := (U false ⊓ U true).toScheme
      let a : T ⟶ O.toScheme := (U false ⊓ U true).ι
      have hb : ∀ e, ∃ b : T ⟶ (L e).left, b ≫ (k e).left = a ≫ O.ι := fun e =>
        ⟨IsOpenImmersion.lift (k e).left (a ≫ O.ι) (by
          rintro _ ⟨t, rfl⟩
          exact hr e t.2), IsOpenImmersion.lift_fac _ _ _⟩
      choose b hb using hb
      have h1 : ∀ e, O.toScheme.homOfLE (hr e) ≫ (q e).left = b e ≫ (p e).left := by
        intro e
        obtain ⟨b', hb', hb'2⟩ := hlift e a (b e) (hb e).symm
        refine (hqP e (O.toScheme.homOfLE (hr e)) b' ?_).trans ?_
        · rw [Scheme.homOfLE_ι, hb'2]
        · rw [Over.comp_left, ← Category.assoc, hb']
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) (h1 false)).trans ?_)
      exact (Category.assoc _ _ _).trans
        ((hcomp (b false) (b true) ((hb false).trans (hb true).symm)).trans (h1 true).symm))
  refine ⟨B, h₁, h₂, fun {T} a b hab => ?_, fun {T} a b hab => ?_⟩
  · obtain ⟨b', hb', hb'2⟩ := hlift false (a ≫ B.sourceOpen.ι) b ((Category.assoc _ _ _).trans hab)
    rw [hB₁, ← Category.assoc]
    refine (hqP false (a ≫ (O.toScheme.isoOfEq h₁).hom) b' ?_).trans ?_
    · rw [Category.assoc, Scheme.isoOfEq_hom_ι, hb'2]
    · rw [Over.comp_left, ← Category.assoc, hb']
  · obtain ⟨b', hb', hb'2⟩ := hlift true (a ≫ B.targetOpen.ι) b ((Category.assoc _ _ _).trans hab)
    rw [hB₂, ← Category.assoc]
    refine (hqP true (a ≫ (O.toScheme.isoOfEq h₂).hom) b' ?_).trans ?_
    · rw [Category.assoc, Scheme.isoOfEq_hom_ι, hb'2]
    · rw [Over.comp_left, ← Category.assoc, hb']

end HodgeAtoms
