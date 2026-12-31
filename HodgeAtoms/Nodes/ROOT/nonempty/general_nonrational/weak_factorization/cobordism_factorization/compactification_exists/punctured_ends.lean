module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.modObjRestrict_invariantOpen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.punctured_line_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.second_chart_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.unit_coordinate_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.zero_section_chart
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.RootsOfUnityConstant

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

variable {K : Type} [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
/-- Let the rank-one torus act on the affine line `L` over `Y` with weight `-1`. The complement of
the zero section is a good quotient onto `Y`, with an invertible function of weight one. -/
@[blueprint "punctured_end_affine_line"]
theorem exists_puncturedEnd_affineLine {Y : Scheme} (y : Y ⟶ 𝐒) {L : Over 𝐒} [ModObj 𝐆 L]
    (i : L.left ≅ AffineSpace PUnit Y) (p : L ⟶ Over.mk y) (s : Over.mk y ⟶ L)
    (hpi : p.left = i.hom ≫ (AffineSpace PUnit Y ↘ Y))
    (hsi : s.left ≫ i.hom = AffineSpace.homOfVector (𝟙 Y) (fun _ => 0))
    (hp : γ[𝐆, L] ≫ p = snd 𝐆 L ≫ p)
    (hcoord : (γ[𝐆, L]).left.appTop (i.hom.appTop (AffineSpace.coord Y PUnit.unit)) *
        (fst 𝐆 L).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) =
      (snd 𝐆 L).left.appTop (i.hom.appTop (AffineSpace.coord Y PUnit.unit))) :
    ∃ (P : Scheme) (w : P ⟶ 𝐒) (_ : ModObj 𝐆 (Over.mk w)) (m : Over.mk w ⟶ L),
      IsModHom 𝐆 m ∧ IsOpenImmersion m.left ∧ Set.range m.left = (Set.range s.left)ᶜ ∧
      ∃ hq0 : γ[𝐆, Over.mk w] ≫ m ≫ p = snd 𝐆 (Over.mk w) ≫ m ≫ p,
        affineGoodQuotient 𝐆 (Over.mk w) (Over.mk y) inferInstance (m ≫ p) hq0 ∧
        ∀ t : Y, ∃ (A : Y.Opens) (h : Γ(P, (m ≫ p).left ⁻¹ᵁ A))
          (hle : (snd 𝐆 (Over.mk w)).left ⁻¹ᵁ ((m ≫ p).left ⁻¹ᵁ A) ≤
            (γ[𝐆, Over.mk w]).left ⁻¹ᵁ ((m ≫ p).left ⁻¹ᵁ A)), t ∈ A ∧ IsAffineOpen A ∧
          (m ≫ p).left ⁻¹ᵁ A ≤ P.basicOpen h ∧
          (γ[𝐆, Over.mk w]).left.appLE ((m ≫ p).left ⁻¹ᵁ A)
              ((snd 𝐆 (Over.mk w)).left ⁻¹ᵁ ((m ≫ p).left ⁻¹ᵁ A)) hle h =
            (fst 𝐆 (Over.mk w)).left.appLE ⊤
                ((snd 𝐆 (Over.mk w)).left ⁻¹ᵁ ((m ≫ p).left ⁻¹ᵁ A)) le_top (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
              (snd 𝐆 (Over.mk w)).left.appLE ((m ≫ p).left ⁻¹ᵁ A)
                ((snd 𝐆 (Over.mk w)).left ⁻¹ᵁ ((m ≫ p).left ⁻¹ᵁ A)) le_rfl h := by
  have hcomp : ∀ {A B C : Over 𝐒} (f : A ⟶ B) (g : B ⟶ C) (t : Γ(C.left, ⊤)),
      (f ≫ g).left.appTop t = f.left.appTop (g.left.appTop t) := by
    intro A B C f g t
    rw [Over.comp_left, Scheme.Hom.comp_appTop]
    rfl
  have happ : ∀ {A B C : Scheme} (f : A ⟶ B) (g : B ⟶ C) (t : Γ(C, ⊤)),
      (f ≫ g).appTop t = f.appTop (g.appTop t) := by
    intro A B C f g t
    rw [Scheme.Hom.comp_appTop]
    rfl
  let t0 : Γ(L.left, ⊤) := i.hom.appTop (AffineSpace.coord Y PUnit.unit)
  have hχprod : rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1 *
      rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ (-1) = 1 := by
    have h := rankOneTorusCharacterOnOpen_add (𝟙 𝐆.left) ⊤ (1 : ℤ) (-1 : ℤ)
    rw [show (1 : ℤ) + (-1) = 0 from by norm_num, rankOneTorusCharacterOnOpen_zero] at h
    exact h.symm
  -- the complement of the zero section is where the coordinate is invertible
  have hrange : Set.range s.left = {q : L.left | q ∉ L.left.basicOpen t0} := by
    have hpre : i.hom ⁻¹ᵁ (AffineSpace PUnit Y).basicOpen (AffineSpace.coord Y PUnit.unit) =
        L.left.basicOpen t0 := Scheme.preimage_basicOpen _ _
    have hsi' : ∀ y' : Y, i.hom (s.left y') =
        AffineSpace.homOfVector (𝟙 Y) (fun _ : PUnit => (0 : Γ(Y, ⊤))) y' := fun y' =>
      (Scheme.Hom.comp_apply _ _ _).symm.trans
        (congrArg (fun g : Y ⟶ AffineSpace PUnit Y => g y') hsi)
    ext q
    have h1 := mem_range_zeroSection_iff Y (i.hom q)
    have h2 : q ∈ L.left.basicOpen t0 ↔ i.hom q ∈
        (AffineSpace PUnit Y).basicOpen (AffineSpace.coord Y PUnit.unit) := by
      rw [← hpre]
      exact Iff.rfl
    change q ∈ Set.range s.left ↔ ¬q ∈ L.left.basicOpen t0
    refine Iff.trans ?_ (h1.trans (not_congr h2.symm))
    constructor
    · rintro ⟨y', rfl⟩
      exact ⟨y', (hsi' y').symm⟩
    · rintro ⟨y', hy'⟩
      exact ⟨y', i.hom.isOpenEmbedding.injective ((hsi' y').trans hy')⟩
  let O : L.left.Opens := L.left.basicOpen t0
  have hUeq : (snd 𝐆 L).left ⁻¹ᵁ O ≤ (γ[𝐆, L]).left ⁻¹ᵁ O := by
    have h1 : (snd 𝐆 L).left ⁻¹ᵁ O = (𝐆 ⊗ L).left.basicOpen ((snd 𝐆 L).left.appTop t0) :=
      Scheme.preimage_basicOpen _ _
    have h2 : (γ[𝐆, L]).left ⁻¹ᵁ O = (𝐆 ⊗ L).left.basicOpen ((γ[𝐆, L]).left.appTop t0) :=
      Scheme.preimage_basicOpen _ _
    rw [h1, h2, ← hcoord, Scheme.basicOpen_mul]
    exact inf_le_left
  obtain ⟨act, m, hml, hmm, hmγ⟩ := modObjRestrict_invariantOpen 𝐆 L O hUeq
  have hmo : IsOpenImmersion m.left := by rw [hml]; infer_instance
  have hunit : IsUnit (m.left.appTop t0) := by
    rw [hml]
    exact Stacks.Kummer.isUnit_ι_appTop_basicOpen L.left t0
  let W : Γ((Over.mk (O.ι ≫ L.hom)).left, ⊤)ˣ := hunit.unit⁻¹
  have hWt : m.left.appTop t0 * (W : Γ((Over.mk (O.ι ≫ L.hom)).left, ⊤)) = 1 := hunit.mul_val_inv
  have hq0 : γ[𝐆, Over.mk (O.ι ≫ L.hom)] ≫ m ≫ p = snd 𝐆 (Over.mk (O.ι ≫ L.hom)) ≫ m ≫ p := by
    rw [← Category.assoc, hmγ, Category.assoc, hp, whiskerLeft_snd_assoc]
  have hW : (γ[𝐆, Over.mk (O.ι ≫ L.hom)]).left.appTop (W : Γ((Over.mk (O.ι ≫ L.hom)).left, ⊤)) =
      (fst 𝐆 (Over.mk (O.ι ≫ L.hom))).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
        (snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left.appTop (W : Γ((Over.mk (O.ι ≫ L.hom)).left, ⊤)) := by
    have h1 : (γ[𝐆, Over.mk (O.ι ≫ L.hom)]).left.appTop (m.left.appTop t0) *
        (fst 𝐆 (Over.mk (O.ι ≫ L.hom))).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) =
          (snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left.appTop (m.left.appTop t0) := by
      have h2 := congrArg (𝐆 ◁ m).left.appTop hcoord
      rw [map_mul, ← hcomp, ← hcomp, ← hcomp, whiskerLeft_fst, whiskerLeft_snd] at h2
      rw [← hcomp, ← hcomp, hmγ]
      exact h2
    have ha := congrArg (γ[𝐆, Over.mk (O.ι ≫ L.hom)]).left.appTop hWt
    have hb := congrArg (snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left.appTop hWt
    rw [map_mul, map_one] at ha hb
    rw [← h1] at hb
    linear_combination (-(γ[𝐆, Over.mk (O.ι ≫ L.hom)]).left.appTop
        (W : Γ((Over.mk (O.ι ≫ L.hom)).left, ⊤))) * hb +
      ((fst 𝐆 (Over.mk (O.ι ≫ L.hom))).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
        (snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left.appTop
          (W : Γ((Over.mk (O.ι ≫ L.hom)).left, ⊤))) * ha
  obtain ⟨σ, hσm⟩ : ∃ σ : Over.mk y ⟶ Over.mk (O.ι ≫ L.hom),
      σ.left ≫ m.left ≫ i.hom = AffineSpace.homOfVector (𝟙 Y) (fun _ => 1) := by
    let σL : Y ⟶ L.left := AffineSpace.homOfVector (𝟙 Y) (fun _ => 1) ≫ i.inv
    have h1 : σL ≫ i.hom = AffineSpace.homOfVector (𝟙 Y) (fun _ => 1) := by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h2 : σL.appTop t0 = 1 := by
      rw [← happ, h1]
      exact AffineSpace.homOfVector_appTop_coord _ _ _
    have h3 : σL ⁻¹ᵁ O = ⊤ := by
      have h4 : σL ⁻¹ᵁ O = Y.basicOpen (σL.appTop t0) := Scheme.preimage_basicOpen _ _
      rw [h4, h2]
      exact Scheme.basicOpen_one _
    have h5 : Set.range σL ⊆ Set.range m.left := by
      rw [hml, Scheme.Opens.range_ι]
      rintro _ ⟨y', rfl⟩
      have h6 : y' ∈ σL ⁻¹ᵁ O := by rw [h3]; trivial
      exact h6
    let l := IsOpenImmersion.lift m.left σL h5
    have hl : l ≫ m.left = σL := IsOpenImmersion.lift_fac _ _ _
    have h7 : σL ≫ L.hom = y := by
      have h8 : p.left ≫ y = L.hom := Over.w p
      rw [← h8, hpi, ← Category.assoc, ← Category.assoc, h1]
      exact (congrArg (· ≫ y) (AffineSpace.homOfVector_over (𝟙 Y)
        (fun _ : PUnit => (1 : Γ(Y, ⊤))))).trans (Category.id_comp y)
    refine ⟨Over.homMk l ?_, ?_⟩
    · have h9 : m.left ≫ L.hom = (Over.mk (O.ι ≫ L.hom)).hom := Over.w m
      rw [← h9, ← Category.assoc, hl]
      exact h7
    · change l ≫ m.left ≫ i.hom = _
      rw [← Category.assoc, hl, h1]
  have hpl : (m ≫ p).left = (m.left ≫ i.hom) ≫ (AffineSpace PUnit Y ↘ Y) := by
    rw [Over.comp_left, hpi, Category.assoc]
  have hσp : σ ≫ m ≫ p = 𝟙 _ := by
    ext1
    rw [Over.comp_left, hpl, ← Category.assoc, hσm]
    exact AffineSpace.homOfVector_over _ _
  have hσt : σ.left.appTop (m.left.appTop t0) = 1 := by
    rw [← happ, ← happ, Category.assoc, hσm]
    exact AffineSpace.homOfVector_appTop_coord _ _ _
  have hσW : σ.left.appTop (W : Γ((Over.mk (O.ι ≫ L.hom)).left, ⊤)) = 1 := by
    have h1 := congrArg σ.left.appTop hWt
    rw [map_mul, hσt, one_mul, map_one] at h1
    exact h1
  have hinj : ∀ (T : Over 𝐒) (a b : T ⟶ Over.mk (O.ι ≫ L.hom)), a ≫ m ≫ p = b ≫ m ≫ p →
      a.left.appTop (W : Γ((Over.mk (O.ι ≫ L.hom)).left, ⊤)) = b.left.appTop (W : Γ((Over.mk (O.ι ≫ L.hom)).left, ⊤)) → a = b := by
    intro T a b h1 h2
    have hmono : Mono m.left := inferInstance
    have h3 : a.left.appTop (m.left.appTop t0) = b.left.appTop (m.left.appTop t0) := by
      have ha := congrArg a.left.appTop hWt
      have hb := congrArg b.left.appTop hWt
      rw [map_mul, map_one] at ha hb
      rw [← h2] at hb
      have hu : IsUnit (a.left.appTop (W : Γ((Over.mk (O.ι ≫ L.hom)).left, ⊤))) := W.isUnit.map a.left.appTop.hom
      exact hu.mul_right_cancel (ha.trans hb.symm)
    ext1
    rw [← cancel_mono m.left, ← cancel_mono i.hom]
    refine AffineSpace.hom_ext ?_ fun j => ?_
    · have h4 := congrArg Over.Hom.left h1
      have h5 := (congrArg (a.left ≫ ·) hpl.symm).trans (h4.trans (congrArg (b.left ≫ ·) hpl))
      simpa only [Category.assoc] using h5
    · cases j
      rw [Category.assoc, Category.assoc, happ, happ, happ, happ]
      exact h3
  refine ⟨O.toScheme, O.ι ≫ L.hom, act, m, hmm, hmo, ?_, hq0,
    affineGoodQuotient_of_weight_one_unit (m ≫ p) hq0 σ hσp W hW hσW hinj, fun t => ?_⟩
  · rw [hml, Scheme.Opens.range_ι, hrange]
    ext q
    simp [O]
  · obtain ⟨_, ⟨A, hA, rfl⟩, htA, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ t) isOpen_univ
    let V : O.toScheme.Opens := (m ≫ p).left ⁻¹ᵁ A
    have hle : (snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left ⁻¹ᵁ V ≤
        (γ[𝐆, Over.mk (O.ι ≫ L.hom)]).left ⁻¹ᵁ V := by
      have h1 : (γ[𝐆, Over.mk (O.ι ≫ L.hom)]).left ≫ (m ≫ p).left =
          (snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left ≫ (m ≫ p).left := congrArg Over.Hom.left hq0
      exact le_of_eq (congrArg (fun g : (𝐆 ⊗ Over.mk (O.ι ≫ L.hom)).left ⟶ Y => g ⁻¹ᵁ A) h1.symm)
    refine ⟨A, O.toScheme.presheaf.map (homOfLE le_top).op
      (W : Γ((Over.mk (O.ι ≫ L.hom)).left, ⊤)), hle, htA, hA, ?_, ?_⟩
    · have h1 : IsUnit (O.toScheme.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
          (W : Γ((Over.mk (O.ι ≫ L.hom)).left, ⊤))) := W.isUnit.map (O.toScheme.presheaf.map _).hom
      exact (Scheme.basicOpen_of_isUnit _ h1).ge
    · have hres : ∀ {A' B' : Scheme} (g : A' ⟶ B') (V₁ : B'.Opens) (V₂ : A'.Opens)
          (e : V₂ ≤ g ⁻¹ᵁ V₁) (t : Γ(B', ⊤)),
          g.appLE V₁ V₂ e (B'.presheaf.map (homOfLE le_top).op t) =
            A'.presheaf.map (homOfLE le_top).op (g.appTop t) := by
        intro A' B' g V₁ V₂ e t
        have h1 := Scheme.Hom.map_appLE g e (homOfLE (le_top : V₁ ≤ ⊤)).op
        have h2 : g.appLE ⊤ V₂ le_top = g.appTop ≫ A'.presheaf.map (homOfLE le_top).op := by
          simp only [Scheme.Hom.appLE]
          rfl
        exact (ConcreteCategory.congr_hom h1 t).trans (ConcreteCategory.congr_hom h2 t)
      have hres' : ∀ {A' B' : Scheme} (g : A' ⟶ B') (V₂ : A'.Opens) (t : Γ(B', ⊤)),
          g.appLE ⊤ V₂ le_top t = A'.presheaf.map (homOfLE le_top).op (g.appTop t) := by
        intro A' B' g V₂ t
        have h2 : g.appLE ⊤ V₂ le_top = g.appTop ≫ A'.presheaf.map (homOfLE le_top).op := by
          simp only [Scheme.Hom.appLE]
          rfl
        exact ConcreteCategory.congr_hom h2 t
      have h3 := congrArg ((𝐆 ⊗ Over.mk (O.ι ≫ L.hom)).left.presheaf.map (homOfLE (le_top :
        (snd 𝐆 (Over.mk (O.ι ≫ L.hom))).left ⁻¹ᵁ V ≤ ⊤)).op) hW
      rw [map_mul] at h3
      refine (hres _ _ _ _ _).trans (h3.trans ?_)
      exact congrArg₂ (· * ·) (hres' _ _ _).symm (hres _ _ _ _ _).symm

variable [IsAlgClosed K]

/-- The complement of the zero section of a line bundle on which the rank-one torus acts with weight
one is a good quotient onto the base, with local invertible functions of weight one. -/
@[blueprint "punctured_end_line_bundle"]
theorem exists_puncturedEnd_lineBundle {L X : Over 𝐒} [ModObj 𝐆 L] (p : L ⟶ X)
    (hp : γ[𝐆, L] ≫ p = snd 𝐆 L ≫ p) (s : X ⟶ L) [IsClosedImmersion s.left] (hs : s ≫ p = 𝟙 X)
    (hfix : (𝐆 ◁ s) ≫ γ[𝐆, L] = snd 𝐆 X ≫ s)
    (charts : ∀ x : X.left, ∃ (D : X.left.Opens)
      (e : (p.left ⁻¹ᵁ D).toScheme ≅ AffineSpace PUnit D.toScheme),
      IsAffineOpen D ∧ x ∈ D ∧
      e.hom ≫ (AffineSpace PUnit D.toScheme ↘ D.toScheme) = p.left ∣_ D ∧
      (∃ (actD : ModObj 𝐆 (Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom)))
        (iD : Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom) ⟶ L),
        iD.left = (p.left ⁻¹ᵁ D).ι ∧
        (letI := actD;
          γ[𝐆, Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom)] ≫ iD
            = (𝐆 ◁ iD) ≫ γ[𝐆, L]) ∧
        (letI := actD;
          (γ[𝐆, Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom)]).left.appTop
              (e.hom.appTop (AffineSpace.coord D.toScheme PUnit.unit))
            = (fst 𝐆 (Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom))).left.appTop
                (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
              * (snd 𝐆 (Over.mk ((p.left ⁻¹ᵁ D).ι ≫ L.hom))).left.appTop
                (e.hom.appTop (AffineSpace.coord D.toScheme PUnit.unit)))) ∧
      ∀ (q : L.left) (hq : q ∈ p.left ⁻¹ᵁ D),
        q ∈ Set.range s.left ↔
          (⟨q, hq⟩ : (p.left ⁻¹ᵁ D).toScheme)
            ∉ (p.left ⁻¹ᵁ D).toScheme.basicOpen
              (e.hom.appTop (AffineSpace.coord D.toScheme PUnit.unit))) :
    ∃ (P : Scheme) (w : P ⟶ 𝐒) (_ : ModObj 𝐆 (Over.mk w)) (m : Over.mk w ⟶ L),
      IsModHom 𝐆 m ∧ IsOpenImmersion m.left ∧ Set.range m.left = (Set.range s.left)ᶜ ∧
      ∃ hq0 : γ[𝐆, Over.mk w] ≫ m ≫ p = snd 𝐆 (Over.mk w) ≫ m ≫ p,
        affineGoodQuotient 𝐆 (Over.mk w) X inferInstance (m ≫ p) hq0 ∧
        ∀ t : X.left, ∃ (A : X.left.Opens) (h : Γ(P, (m ≫ p).left ⁻¹ᵁ A))
          (hle : (snd 𝐆 (Over.mk w)).left ⁻¹ᵁ ((m ≫ p).left ⁻¹ᵁ A) ≤
            (γ[𝐆, Over.mk w]).left ⁻¹ᵁ ((m ≫ p).left ⁻¹ᵁ A)), t ∈ A ∧ IsAffineOpen A ∧
          (m ≫ p).left ⁻¹ᵁ A ≤ P.basicOpen h ∧
          (γ[𝐆, Over.mk w]).left.appLE ((m ≫ p).left ⁻¹ᵁ A)
              ((snd 𝐆 (Over.mk w)).left ⁻¹ᵁ ((m ≫ p).left ⁻¹ᵁ A)) hle h =
            (fst 𝐆 (Over.mk w)).left.appLE ⊤
                ((snd 𝐆 (Over.mk w)).left ⁻¹ᵁ ((m ≫ p).left ⁻¹ᵁ A)) le_top (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
              (snd 𝐆 (Over.mk w)).left.appLE ((m ≫ p).left ⁻¹ᵁ A)
                ((snd 𝐆 (Over.mk w)).left ⁻¹ᵁ ((m ≫ p).left ⁻¹ᵁ A)) le_rfl h := by
  let O : L.left.Opens := ⟨(Set.range s.left)ᶜ, s.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let m : Over.mk (O.ι ≫ L.hom) ⟶ L := Over.homMk O.ι rfl
  have hmo : IsOpenImmersion m.left := inferInstanceAs (IsOpenImmersion O.ι)
  have hr : Set.range m.left = (Set.range s.left)ᶜ := Scheme.Opens.range_ι O
  obtain ⟨act, hact⟩ := exists_modObj_of_openImmersion m
    (range_action_subset_of_compl_fixed m s hfix hr)
  obtain ⟨hq0, hgood, H⟩ := exists_unit_goodQuotient_puncturedLineBundle p hp s hs charts O rfl act
    hact
  refine ⟨O.toScheme, O.ι ≫ L.hom, act, m, hact, hmo, hr, hq0, hgood, fun t => ?_⟩
  obtain ⟨A, h, htA, hA, hbas, hh⟩ := H t
  exact ⟨A, h, _, htA, hA, hbas, hh⟩

end HodgeAtoms
