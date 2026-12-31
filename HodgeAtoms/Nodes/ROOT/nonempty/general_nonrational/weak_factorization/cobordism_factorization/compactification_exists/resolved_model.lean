module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.Basic.Complex.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.two_ended_blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.two_ends_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.two_ends_overlap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.resolution_open_pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.two_ends_resolve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.two_ends_assembly
import Hironaka.Scheme.ProjectiveBundle.Proper
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import Hironaka.Resolution.Algebraic.Kol07.Thm36.Lemma39
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limit_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.projective_line_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.scaling_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.punctured_ends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.punctured_line_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.zero_section_end
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.affine_line_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.projective_line_ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.zero_section_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.end_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.zero_section_stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.smooth_projection
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.SmoothSliceSeparablePoint
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Geometric.BirationalIsomorphismLocusCodimensionZero
import StacksFrontier.RingTheory.IntegrallyClosed.Stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_birational_blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme_finite_type.proper_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.affine_line_model

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial ℂ))) 𝐒

/-- For complete nonsingular integral `X₁`, `X₂` over `ℂ`, and a projective birational morphism
`f : X₁ ⟶ X₂`, a resolved two-ended model: a smooth proper scheme `Z` with a `G`-action, an open
`O` (the complement of two disjoint fixed closed sections), two invariant open pieces `L e`
(`e = false` over `X₁`, `e = true` over `X₂`), their punctured good quotients `P e`, and a
linearized line bundle on `Z` relatively ample for `Z ⟶ X₂`. -/
@[blueprint "HodgeAtoms.exists_resolved_twoEnds"]
theorem exists_resolved_twoEnds
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [QuasiCompact x₁] [IsProper x₁] [Smooth x₁]
    [IsIntegral X₂] [QuasiCompact x₂] [IsProper x₂] [Smooth x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (f : X₁ ⟶ X₂) (hf_over : f ≫ x₂ = x₁) [IsGrothendieckProjective f]
    (hf_rational : f.toRationalMap = φ.toRationalMap) :
    ∃ (Z : Scheme) (z : Z ⟶ 𝐒) (hInt : IsIntegral Z) (hProp : IsProper z) (_ : Smooth z)
      (normal : ∀ x : Z, IsIntegrallyClosed (Z.presheaf.stalk x))
      (hMod : ModObj 𝐆 (Over.mk z)),
      ∃ (O : Z.Opens) (_ : IsIntegral O.toScheme) (_ : QuasiCompact (O.ι ≫ z))
        (normalO : ∀ x : O.toScheme, IsIntegrallyClosed (O.toScheme.presheaf.stalk x)),
      letI : IsIntegral Z := hInt
      letI : IsSeparated z := inferInstance
      letI : IsProper z := hProp
      letI : ModObj 𝐆 (Over.mk z) := hMod
      let X : Bool → Scheme := fun e => Bool.rec X₁ X₂ e
      let x : ∀ e, X e ⟶ 𝐒 := fun e => Bool.rec (f ≫ x₂) x₂ e
      ∃ (L : Bool → Over 𝐒) (actL : ∀ e, ModObj 𝐆 (L e)) (P : Bool → Scheme)
        (w : ∀ e, P e ⟶ 𝐒) (actP : ∀ e, ModObj 𝐆 (Over.mk (w e)))
        (k : ∀ e, L e ⟶ Over.mk z) (hkHom : ∀ e, IsModHom 𝐆 (k e))
        (hkOpen : ∀ e, IsOpenImmersion (k e).left)
        (p : ∀ e, L e ⟶ Over.mk (x e))
        (hpaff : ∀ e, IsAffineHom (p e).left)
        (hp : ∀ e, γ[𝐆, L e] ≫ p e = snd 𝐆 (L e) ≫ p e)
        (s : ∀ e, Over.mk (x e) ⟶ L e)
        (hsp : ∀ e, s e ≫ p e = 𝟙 (Over.mk (x e)))
        (hscl : ∀ e, IsClosedImmersion (s e ≫ k e).left)
        (hs : ∀ e, (𝐆 ◁ s e) ≫ γ[𝐆, L e] = snd 𝐆 (Over.mk (x e)) ≫ s e)
        (c : ∀ e, 𝐀 ⊗ L e ⟶ L e)
        (hc : ∀ e, (OrbitLimits.construction z normal).val.1 e ▷ L e ≫ c e = γ[𝐆, L e])
        (h0 : ∀ e, ((λ_ (L e)).inv ≫ (OrbitLimits.construction z normal).val.2.1 ▷ L e) ≫ c e =
          p e ≫ s e)
        (hO : ∀ t : Z, t ∈ O ↔ ∀ e, t ∉ Set.range (s e ≫ k e).left)
        (hdis : ∀ e e', e ≠ e' → Disjoint (Set.range (k e).left) (Set.range (s e' ≫ k e').left))
        (m : ∀ e, Over.mk (w e) ⟶ L e)
        (hmHom : ∀ e, IsModHom 𝐆 (m e)) (hmOpen : ∀ e, IsOpenImmersion (m e).left)
        (hm : ∀ e, Set.range (m e).left = (Set.range (s e).left)ᶜ)
        (hq0 : ∀ e, γ[𝐆, Over.mk (w e)] ≫ m e ≫ p e = snd 𝐆 (Over.mk (w e)) ≫ m e ≫ p e)
        (hgood : ∀ e, affineGoodQuotient 𝐆 (Over.mk (w e)) (Over.mk (x e)) inferInstance (m e ≫ p e)
          (hq0 e))
        (H : ∀ e (y : X e), ∃ (A : (X e).Opens) (h : Γ(P e, (m e ≫ p e).left ⁻¹ᵁ A))
          (hle : (snd 𝐆 (Over.mk (w e))).left ⁻¹ᵁ ((m e ≫ p e).left ⁻¹ᵁ A) ≤
            (γ[𝐆, Over.mk (w e)]).left ⁻¹ᵁ ((m e ≫ p e).left ⁻¹ᵁ A)), y ∈ A ∧ IsAffineOpen A ∧
          (m e ≫ p e).left ⁻¹ᵁ A ≤ (P e).basicOpen h ∧
          (γ[𝐆, Over.mk (w e)]).left.appLE ((m e ≫ p e).left ⁻¹ᵁ A)
              ((snd 𝐆 (Over.mk (w e))).left ⁻¹ᵁ ((m e ≫ p e).left ⁻¹ᵁ A)) hle h =
            (fst 𝐆 (Over.mk (w e))).left.appLE ⊤
                ((snd 𝐆 (Over.mk (w e))).left ⁻¹ᵁ ((m e ≫ p e).left ⁻¹ᵁ A)) le_top
                (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
              (snd 𝐆 (Over.mk (w e))).left.appLE ((m e ≫ p e).left ⁻¹ᵁ A)
                ((snd 𝐆 (Over.mk (w e))).left ⁻¹ᵁ ((m e ≫ p e).left ⁻¹ᵁ A)) le_rfl h)
        (hcomp : ∀ {T : Scheme} (a : T ⟶ (L false).left) (b : T ⟶ (L true).left),
          a ≫ (k false).left = b ≫ (k true).left →
            a ≫ (p false).left ≫ f = b ≫ (p true).left),
      ∃ (π₂ : Over.mk z ⟶ Over.mk x₂),
        (ModObj.smul (M := 𝐆) (X := Over.mk z) ≫ π₂ = snd 𝐆 (Over.mk z) ≫ π₂) ∧
        (k false).left ≫ π₂.left = (p false).left ≫ f ∧
        (k true).left ≫ π₂.left = (p true).left ∧
        ∃ (M : InvertibleSheaf Z),
          (LineBundleClass.mk M).IsRelativelyAmple π₂.left ∧
          Nonempty (CoherentLinearizationGeneral (G := 𝐆) z M.obj) ∧
          ∀ u : X₁, u ∈ φ.source → ∃ (a : (L false).left) (b : (L true).left),
            (k false).left a = (k true).left b ∧ (p false).left a = (show X false from u) := by
  -- ## Step 0: basic instances
  haveI : IsSeparated x₁ := inferInstance
  haveI : LocallyOfFiniteType x₁ := inferInstance
  haveI : IsSeparated x₂ := inferInstance
  haveI : LocallyOfFiniteType x₂ := inferInstance
  have hfProper : IsProper f := by
    have h : IsProper (f ≫ x₂) := by rw [hf_over]; infer_instance
    exact IsProper.of_comp f x₂
  have hreg : ∀ x : X₂, IsRegularLocalRing (X₂.presheaf.stalk x) :=
    fun x => Stacks.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth_over_field x₂ x
  haveI : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian x₂
  haveI : CompactSpace X₂ := (quasiCompact_iff_compactSpace x₂).mp inferInstance
  haveI : AlgebraicGeometry.IsNoetherian X₂ := {}
  -- ## Step 1: the blow-up centre J
  have hres : φ.source.ι ≫ f = φ.iso.hom ≫ φ.target.ι :=
    source_ι_comp_eq_of_toRationalMap_eq x₁ x₂ φ hφ f hf_over hf_rational
  let V : X₂.Opens := φ.target
  haveI : IsIso (f ∣_ V) := isIso_morphismRestrict_target f φ hres
  have hVne : Nonempty V := by
    obtain ⟨x⟩ : Nonempty X₁ := inferInstance
    obtain ⟨y, -, hy⟩ := φ.dense_target.inter_open_nonempty Set.univ isOpen_univ ⟨f x, trivial⟩
    exact ⟨⟨y, hy⟩⟩
  obtain ⟨J, hJne, hJtop, hJblow⟩ := exists_isBlowUp_of_isGrothendieckProjective hreg f V
  -- ## Step 2: the projective line model over X₂
  obtain ⟨actA, hJact, hcoordA, hoverA⟩ := exists_scalingAction_affineSpace x₂
  obtain ⟨Pl, r, actPℓ, j0L, j1L, s0L, s1L, hrProper, hrSmooth, hintP, hj0o, hj1o, hj0r, hj1r,
    hs0c, hs1c, hs0v, hs1v, hrange0, hrange1, hinvP, hmodJ, hfixedS, hoverlap, hconv⟩ :=
    exists_projectiveLine_model x₂ actA hcoordA hoverA
  haveI : IsProper r := hrProper
  haveI : Smooth r := hrSmooth
  haveI : IsIntegral Pl := hintP inferInstance
  haveI : LocallyOfFiniteType (r ≫ x₂) := inferInstance
  haveI : IsLocallyNoetherian Pl := LocallyOfFiniteType.isLocallyNoetherian (r ≫ x₂)
  letI : ModObj 𝐆 (Over.mk ((AffineSpace PUnit X₂ ↘ X₂) ≫ x₂)) := actA
  letI : ModObj 𝐆 (Over.mk (r ≫ x₂)) := actPℓ
  let j0 : Over.mk ((AffineSpace PUnit X₂ ↘ X₂) ≫ x₂) ⟶ Over.mk (r ≫ x₂) :=
    Over.homMk j0L (by
      change j0L ≫ r ≫ x₂ = (AffineSpace PUnit X₂ ↘ X₂) ≫ x₂
      rw [← Category.assoc, hj0r])
  let j1 : Over.mk ((AffineSpace PUnit X₂ ↘ X₂) ≫ x₂) ⟶ Over.mk (r ≫ x₂) :=
    Over.homMk j1L (by
      change j1L ≫ r ≫ x₂ = (AffineSpace PUnit X₂ ↘ X₂) ≫ x₂
      rw [← Category.assoc, hj1r])
  haveI : IsModHom 𝐆 j0 := hmodJ j0 rfl
  haveI : IsOpenImmersion j0.left := hj0o
  haveI : IsOpenImmersion j1.left := hj1o
  have hs0r : s0L ≫ r = 𝟙 X₂ := by
    rw [hs0v, Category.assoc, hj0r, AffineSpace.homOfVector_over]
  have hs1r : s1L ≫ r = 𝟙 X₂ := by
    rw [hs1v, Category.assoc, hj1r, AffineSpace.homOfVector_over]
  let t0 : Over.mk x₂ ⟶ Over.mk (r ≫ x₂) := Over.homMk s0L (by
    change s0L ≫ r ≫ x₂ = x₂
    rw [← Category.assoc, hs0r, Category.id_comp])
  let t1 : Over.mk x₂ ⟶ Over.mk (r ≫ x₂) := Over.homMk s1L (by
    change s1L ≫ r ≫ x₂ = x₂
    rw [← Category.assoc, hs1r, Category.id_comp])
  have t0_left : t0.left = s0L := rfl
  have t1_left : t1.left = s1L := rfl
  haveI : IsClosedImmersion t0.left := hs0c
  haveI : IsClosedImmersion t1.left := hs1c
  have ht0 : t0.left = AffineSpace.homOfVector (𝟙 X₂) 0 ≫ j0.left := hs0v
  have ht1 : t1.left = AffineSpace.homOfVector (𝟙 X₂) 0 ≫ j1.left := hs1v
  have hfix0 : (𝐆 ◁ t0) ≫ γ[𝐆, Over.mk (r ≫ x₂)] = snd 𝐆 (Over.mk x₂) ≫ t0 :=
    hfixedS t0 (Or.inl rfl)
  have hfix1 : (𝐆 ◁ t1) ≫ γ[𝐆, Over.mk (r ≫ x₂)] = snd 𝐆 (Over.mk x₂) ≫ t1 :=
    hfixedS t1 (Or.inr rfl)
  have hr1 : Set.range j1.left = (Set.range t0.left)ᶜ := by
    rw [t0_left]; exact hrange1
  have hinvPP : (γ[𝐆, Over.mk (r ≫ x₂)]).left ≫ r =
      (snd 𝐆 (Over.mk (r ≫ x₂))).left ≫ r := hinvP
  -- ## Step 3: the affine line data (independent of the model)
  letI : ModObj 𝐆 (Over.mk x₂) := ModObj.trivialAction 𝐆 (Over.mk x₂)
  have hnormX₂ : ∀ x : X₂, IsIntegrallyClosed (X₂.presheaf.stalk x) :=
    fun x => @Stacks.isIntegrallyClosed_of_isRegularLocalRing (X₂.presheaf.stalk x) _ (hreg x)
  have ⟨hzA, hjfA, hjtA, hcovA⟩ := affineLine_model x₂ hnormX₂
  let OLx := OrbitLimits.construction x₂ hnormX₂
  let jA : Bool → (𝐆 ⟶ 𝐀) := OLx.val.1
  let zA : 𝟙_ (Over 𝐒) ⟶ 𝐀 := OLx.val.2.1
  let τA : Γ(𝐀.left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv Polynomial.X
  -- ## Step 4: the two-ended blow-up
  letI : IsIntegral (AffineSpace PUnit X₂) := AlgebraicGeometry.AffineSpace.instIsIntegral X₂
  letI : IsIntegral (Over.mk ((AffineSpace PUnit X₂ ↘ X₂) ≫ x₂)).left :=
    (inferInstance : IsIntegral (AffineSpace PUnit X₂))
  letI : IsIntegral (𝐆 ⊗ Over.mk ((AffineSpace PUnit X₂ ↘ X₂) ≫ x₂) : Over 𝐒).left :=
    isIntegral_torus_prod (Over.mk ((AffineSpace PUnit X₂ ↘ X₂) ≫ x₂))
  obtain ⟨W, actW, ρ, hWint, hWproj, hWmod,
      ⟨L0, actL0, k0, p0, σ0, c0, hk0o, hk0m, hp0sm, hp0f, hσ0k0, hσ0k0c, hσ0p0, hp0inv,
        hσ0fix, hc0, h0c0, hk0range, hchart0, hcover0⟩,
      ⟨L1, actL1, i1, k1, p1, σ1, c1, hk1o, hk1m, hp1eq, hσ1eq, hpb1, hσ1k1c, hσ1p1, hp1inv,
        hσ1fix, hc1, h0c1, hcoord1⟩⟩ :=
    exists_twoEnded_blowUp_covering (Y := X₂) (X₁ := X₁) (P := Pl) x₂ J f hJblow r hcoordA hoverA
      j0 j1 hj0r hj1r hinvPP t0 t1 ht0 ht1 hfix0 hfix1 hr1 hoverlap hconv jA zA τA hzA hjfA hjtA
      hcovA
  letI : ModObj 𝐆 L0 := actL0
  letI : ModObj 𝐆 L1 := actL1
  letI : IsModHom 𝐆 k0 := hk0m
  letI : IsModHom 𝐆 k1 := hk1m
  letI : IsOpenImmersion k0.left := hk0o
  letI : IsOpenImmersion k1.left := hk1o
  letI : Smooth L0.hom := by
    have h : p0.left ≫ x₁ = L0.hom := by
      rw [← hf_over]; exact Over.w p0
    rw [← h]; infer_instance
  letI : Smooth L1.hom := by
    haveI : Finite PUnit := inferInstance
    have h : i1.hom ≫ (AffineSpace PUnit X₂ ↘ X₂) ≫ x₂ = L1.hom := by
      rw [← Category.assoc, ← hp1eq]; exact Over.w p1
    rw [← h]; infer_instance
  -- ## Step 5: the resolution of W
  letI : IsIntegral W.left := hWint
  letI : IsModHom 𝐆 ρ := hWmod
  haveI : IsGrothendieckProjective ρ.left := hWproj
  haveI : IsClosedImmersion (σ0 ≫ k0).left := hσ0k0c
  haveI : IsClosedImmersion (σ1 ≫ k1).left := hσ1k1c
  have h0t : Set.range (σ0 ≫ k0 ≫ ρ).left ⊆ Set.range t0.left := by
    rintro _ ⟨a, rfl⟩
    exact ⟨f a, (congrArg (fun g : X₁ ⟶ Pl => g a) hσ0k0).symm⟩
  have h1t : Set.range (σ1 ≫ k1 ≫ ρ).left ⊆ Set.range s1L := by
    have h : (σ1 ≫ k1 ≫ ρ).left = s1L := by
      have h' : k1.left ≫ ρ.left = i1.hom ≫ j1.left := hpb1.w
      change σ1.left ≫ k1.left ≫ ρ.left = s1L
      rw [h', reassoc_of% hσ1eq]
      exact hs1v.symm
    rw [h]
  obtain ⟨Z, z, actZ, k0', k1', sg, hZint, hZproper, hZsmooth, hk0hom, hk1hom, hk0open, hk1open,
      hsgmod, e0, e1, hsc0, hsc1, hdis01, hdis10, hov, M, hMample, hMlin⟩ :=
    exists_resolution_twoEnds x₂ r j0.left j1.left hj0r hj1r t0 s1L ht0 hs1v hrange0 hr1 hoverlap
      hfix0 W ρ k0 k1 hk0range i1 hpb1 σ0 σ1 h0t h1t
  -- ## Step 6: the punctured ends
  haveI : IsClosedImmersion σ0.left := by
    haveI : IsClosedImmersion (σ0.left ≫ k0.left) := hσ0k0c
    exact IsClosedImmersion.of_comp σ0.left k0.left
  obtain ⟨P0, w0, actP0, m0, hm0mod, hm0open, hm0range, hq00, hgood0, H0⟩ :=
    exists_puncturedEnd_lineBundle (L := L0) (X := Over.mk (f ≫ x₂)) p0 hp0inv σ0 hσ0p0 hσ0fix
      hchart0
  obtain ⟨P1, w1, actP1, m1, hm1mod, hm1open, hm1range, hq01, hgood1, H1⟩ :=
    exists_puncturedEnd_affineLine x₂ i1 p1 σ1 hp1eq hσ1eq hp1inv hcoord1
  haveI : IsAffineHom p0.left := by
    refine isAffineHom_of_forall_exists_isAffineOpen p0.left fun a => ?_
    obtain ⟨D, e, hD, ha, -⟩ := hchart0 a
    refine ⟨D, ha, hD, ?_⟩
    haveI : IsAffine D.toScheme := hD
    exact IsAffine.of_isIso e.hom
  haveI : IsAffineHom p1.left := by
    rw [hp1eq]
    exact (inferInstance : IsAffineHom (i1.hom ≫ (AffineSpace PUnit X₂ ↘ X₂)))
  -- ## Step 7: the projection to X₂ and the assembly
  letI : ModObj 𝐆 (Over.mk z) := actZ
  haveI : IsIntegral Z := hZint
  haveI : IsProper z := hZproper
  haveI : Smooth z := hZsmooth
  haveI : IsModHom 𝐆 k0' := hk0hom
  haveI : IsModHom 𝐆 k1' := hk1hom
  haveI : IsOpenImmersion k0'.left := hk0open
  haveI : IsOpenImmersion k1'.left := hk1open
  haveI : IsModHom 𝐆 sg := hsgmod
  let π₂ : Over.mk z ⟶ Over.mk x₂ := sg ≫ Over.homMk r rfl
  have hπ₂inv : γ[𝐆, Over.mk z] ≫ π₂ = snd 𝐆 (Over.mk z) ≫ π₂ := by
    apply Over.OverMorphism.ext
    change γ[𝐆, Over.mk z].left ≫ sg.left ≫ r = (snd 𝐆 (Over.mk z)).left ≫ sg.left ≫ r
    have h0' : γ[𝐆, Over.mk z] ≫ sg = (𝐆 ◁ sg) ≫ γ[𝐆, Over.mk (r ≫ x₂)] := IsModHom.smul_hom
    have h1 : γ[𝐆, Over.mk z].left ≫ sg.left =
        (𝐆 ◁ sg).left ≫ γ[𝐆, Over.mk (r ≫ x₂)].left := congrArg CommaMorphism.left h0'
    have h2 : (𝐆 ◁ sg).left ≫ (snd 𝐆 (Over.mk (r ≫ x₂))).left =
        (snd 𝐆 (Over.mk z)).left ≫ sg.left :=
      congrArg CommaMorphism.left (whiskerLeft_snd 𝐆 sg)
    rw [reassoc_of% h1, hinvPP, reassoc_of% h2]
  have hπ0 : k0'.left ≫ π₂.left = p0.left ≫ f := by
    have h : k0'.left ≫ sg.left = (k0 ≫ ρ).left := congrArg CommaMorphism.left e0
    have h' : p0.left ≫ f = (k0 ≫ ρ).left ≫ r := hp0f
    change k0'.left ≫ sg.left ≫ r = p0.left ≫ f
    rw [reassoc_of% h, h']
  have hπ1 : k1'.left ≫ π₂.left = p1.left := by
    have h : k1'.left ≫ sg.left = k1.left ≫ ρ.left := congrArg CommaMorphism.left e1
    have h' : k1.left ≫ ρ.left = i1.hom ≫ j1.left := hpb1.w
    have h3 : j1.left ≫ r = AffineSpace PUnit X₂ ↘ X₂ := hj1r
    change k1'.left ≫ sg.left ≫ r = p1.left
    rw [reassoc_of% h, reassoc_of% h', h3, hp1eq]
  have hcomp : ∀ {T : Scheme.{0}} (a : T ⟶ L0.left) (b : T ⟶ L1.left),
      a ≫ k0'.left = b ≫ k1'.left → a ≫ p0.left ≫ f = b ≫ p1.left := by
    intro T a b hab
    rw [← hπ0, ← hπ1, reassoc_of% hab]
  have hover : ∀ u ∈ (φ.source : Set X₁), ∃ (a : L0.left) (b : L1.left),
      k0'.left a = k1'.left b ∧ p0.left a = u := by
    intro u hu
    have hfu : f u ∈ V := by
      have h : f u = φ.target.ι (φ.iso.hom ⟨u, hu⟩) :=
        congrArg (fun q : φ.source.toScheme ⟶ X₂ => q ⟨u, hu⟩) hres
      rw [h]
      exact (φ.iso.hom ⟨u, hu⟩).2
    obtain ⟨a, b, hab, ha⟩ := exists_common_point_of_two_ends f r j0.left j1.left hj0r t0.left ht0
      hr1 J V hJtop ρ.left k0.left k1.left p0.left hp0f i1.hom hpb1 hcover0 u hfu
    exact ⟨a, b, hov a b hab, ha⟩
  exact twoEnds_assembly x₂ f z k0' k1' p0 p1 hp0inv hp1inv σ0 σ1 hσ0fix hσ1fix hσ0p0 hσ1p1 hsc0
    hsc1 c0 c1 jA zA hzA hjfA hjtA hc0 hc1 h0c0 h0c1 hdis01 hdis10 w0 w1 m0 m1 hm0range hm1range
    hq00 hq01 hgood0 hgood1 H0 H1 hcomp π₂ hπ₂inv hπ0 hπ1 M hMample hMlin (φ.source : Set X₁) hover

end HodgeAtoms

end
