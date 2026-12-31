module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.Basic.Complex.Basic
import Hironaka.Scheme.ProjectiveBundle.Proper
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.SmoothSliceSeparablePoint
import StacksFrontier.RingTheory.IntegrallyClosed.Stability
import StacksFrontier.AlgebraicGeometry.RestrictIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_birational_blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.resolution_open_pieces_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.blowup_comp_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.two_ends_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.two_ends_ample

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- Resolve a model `W` of the two-ended degeneration over the projective line model: the two
smooth invariant open pieces and their closed sections lift to a smooth proper resolution `Z`,
the lifted ends avoid each other, and `Z` carries a linearized line bundle that is relatively
ample over the base. -/
theorem exists_resolution_twoEnds
    {Y Pl : Scheme.{0}} (y : Y ⟶ 𝐒) [AlgebraicGeometry.IsIntegral Y] [IsProper y] [Smooth y]
    (r : Pl ⟶ Y) [IsProper r] [Smooth r] [AlgebraicGeometry.IsIntegral Pl]
    [ModObj 𝐆 (Over.mk (r ≫ y))]
    (j0 j1 : AffineSpace PUnit Y ⟶ Pl) [IsOpenImmersion j0] [IsOpenImmersion j1]
    (hj0 : j0 ≫ r = AffineSpace PUnit Y ↘ Y) (hj1 : j1 ≫ r = AffineSpace PUnit Y ↘ Y)
    (t0 : Over.mk y ⟶ Over.mk (r ≫ y)) [IsClosedImmersion t0.left] (s1 : Y ⟶ Pl)
    [IsClosedImmersion s1]
    (hs0 : t0.left = AffineSpace.homOfVector (𝟙 Y) 0 ≫ j0)
    (hs1 : s1 = AffineSpace.homOfVector (𝟙 Y) 0 ≫ j1)
    (hr0 : Set.range j0 = (Set.range s1)ᶜ) (hr1 : Set.range j1 = (Set.range t0.left)ᶜ)
    (hoverlap : ∀ (T : Scheme.{0}) (a b : T ⟶ AffineSpace PUnit Y), a ≫ j0 = b ≫ j1 →
      a.appTop (AffineSpace.coord Y PUnit.unit) * b.appTop (AffineSpace.coord Y PUnit.unit) = 1)
    (hfix : (𝐆 ◁ t0) ≫ γ[𝐆, Over.mk (r ≫ y)] = snd 𝐆 (Over.mk y) ≫ t0)
    (W : Over 𝐒) [ModObj 𝐆 W] [AlgebraicGeometry.IsIntegral W.left]
    (ρ : W ⟶ Over.mk (r ≫ y)) [IsModHom 𝐆 ρ] [IsGrothendieckProjective ρ.left]
    {L0 L1 : Over 𝐒} [ModObj 𝐆 L0] [ModObj 𝐆 L1] (k0 : L0 ⟶ W) (k1 : L1 ⟶ W)
    [IsModHom 𝐆 k0] [IsModHom 𝐆 k1] [IsOpenImmersion k0.left] [IsOpenImmersion k1.left]
    [Smooth L0.hom] [Smooth L1.hom]
    (h0range : Set.range (k0 ≫ ρ).left ⊆ Set.range j0)
    (i1 : L1.left ≅ AffineSpace PUnit Y) (hpb1 : IsPullback k1.left i1.hom ρ.left j1)
    {X0 X1 : Over 𝐒} (σ0 : X0 ⟶ L0) (σ1 : X1 ⟶ L1) [IsClosedImmersion (σ0 ≫ k0).left]
    [IsClosedImmersion (σ1 ≫ k1).left]
    (h0t : Set.range (σ0 ≫ k0 ≫ ρ).left ⊆ Set.range t0.left)
    (h1t : Set.range (σ1 ≫ k1 ≫ ρ).left ⊆ Set.range s1) :
    ∃ (Z : Scheme.{0}) (z : Z ⟶ 𝐒) (_ : ModObj 𝐆 (Over.mk z)) (k0' : L0 ⟶ Over.mk z)
      (k1' : L1 ⟶ Over.mk z) (sg : Over.mk z ⟶ Over.mk (r ≫ y)),
      AlgebraicGeometry.IsIntegral Z ∧ IsProper z ∧ Smooth z ∧ IsModHom 𝐆 k0' ∧
      IsModHom 𝐆 k1' ∧ IsOpenImmersion k0'.left ∧ IsOpenImmersion k1'.left ∧ IsModHom 𝐆 sg ∧
      k0' ≫ sg = k0 ≫ ρ ∧ k1' ≫ sg = k1 ≫ ρ ∧
      IsClosedImmersion (σ0 ≫ k0').left ∧ IsClosedImmersion (σ1 ≫ k1').left ∧
      Disjoint (Set.range k0'.left) (Set.range (σ1 ≫ k1').left) ∧
      Disjoint (Set.range k1'.left) (Set.range (σ0 ≫ k0').left) ∧
      (∀ (a : L0.left) (b : L1.left), k0.left a = k1.left b → k0'.left a = k1'.left b) ∧
      ∃ (M : InvertibleSheaf Z), (LineBundleClass.mk M).IsRelativelyAmple (sg.left ≫ r) ∧
        Nonempty (CoherentLinearizationGeneral (G := 𝐆) z M.obj) := by
  have hWproper : IsProper W.hom := by
    have : IsProper ρ.left := inferInstance
    have h : IsProper (ρ.left ≫ (r ≫ y)) := inferInstance
    have h' : ρ.left ≫ r ≫ y = W.hom := Over.w ρ
    rwa [h'] at h
  have : LocallyOfFiniteType W.hom := inferInstance
  have : IsSeparated W.hom := inferInstance
  have : QuasiCompact W.hom := inferInstance
  obtain ⟨Z, actZ, π, hZint, hZsmooth, hπproj, hπmod, hπiso, ⟨K, hK⟩, hlift⟩ :=
    exists_resolution_lifting_open_pieces_iso W
  obtain ⟨k0', hk0fac, hk0open, hk0hom, -, -, hk0closed⟩ := hlift L0 k0
  obtain ⟨k1', hk1fac, hk1open, hk1hom, -, -, hk1closed⟩ := hlift L1 k1
  have hZproper : IsProper Z.hom := by
    have h : IsProper (π.left ≫ W.hom) := inferInstance
    have h' : π.left ≫ W.hom = Z.hom := Over.w π
    rwa [h'] at h
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian y
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace y
  have : IsLocallyNoetherian Pl := LocallyOfFiniteType.isLocallyNoetherian (r ≫ y)
  have : CompactSpace Pl := QuasiCompact.compactSpace_of_compactSpace (r ≫ y)
  have : AlgebraicGeometry.IsNoetherian Pl := {}
  have hPreg : ∀ x : Pl, IsRegularLocalRing (Pl.presheaf.stalk x) := fun x =>
    Stacks.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth_over_field (r ≫ y) x
  have hiso1 := isIso_morphismRestrict_opensRange_of_isPullback hpb1
  have := hiso1.1
  have : Nonempty j1.opensRange := by
    obtain ⟨a⟩ : Nonempty Y := inferInstance
    exact ⟨⟨_, ⟨AffineSpace.homOfVector (𝟙 Y) (fun _ => 0) a, rfl⟩⟩⟩
  obtain ⟨I, -, -, hI⟩ := exists_isBlowUp_of_isGrothendieckProjective hPreg ρ.left j1.opensRange
  have hproj : IsGrothendieckProjective (π.left ≫ ρ.left) :=
    isGrothendieckProjective_comp_of_isBlowUp hI hK
  have hsmooth : ρ.left ⁻¹ᵁ j1.opensRange ≤ W.hom.smoothLocus := by
    intro w hw
    obtain ⟨a, rfl⟩ := hiso1.2 hw
    have h6 := Scheme.Hom.preimage_smoothLocus_eq k1.left W.hom
    have h7 : (k1.left ≫ W.hom).smoothLocus = ⊤ := by
      have : Smooth (k1.left ≫ W.hom) := by rw [Over.w k1]; infer_instance
      exact Scheme.Hom.smoothLocus_eq_top _
    rw [h7] at h6
    change a ∈ k1.left ⁻¹ᵁ W.hom.smoothLocus
    rw [h6]
    trivial
  have hπres : IsIso (π.left ∣_ ρ.left ⁻¹ᵁ j1.opensRange) :=
    Stacks.RestrictIso.isIso_morphismRestrict_of_le π.left hsmooth hπiso
  have hsgiso : IsIso ((π.left ≫ ρ.left) ∣_ j1.opensRange) := by
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' hπres hiso1.1
  let : ModObj 𝐆 (Over.mk Z.hom) := actZ
  let sg : Over.mk Z.hom ⟶ Over.mk (r ≫ y) := π ≫ ρ
  have hsgmod : IsModHom 𝐆 sg := inferInstanceAs (IsModHom 𝐆 (π ≫ ρ))
  have : IsGrothendieckProjective sg.left := hproj
  have : AlgebraicGeometry.IsIntegral Z.left := hZint
  have : Smooth Z.hom := hZsmooth
  obtain ⟨M, hMample, hMlin⟩ := exists_linearized_ample_twoEnds (Y := Y) (P := Pl) y r Z.hom sg
    j0 j1 hj0 hj1 t0 s1 hs0 hs1 hr0 hr1 hoverlap hfix hsgiso
  have e0 : k0' ≫ π ≫ ρ = k0 ≫ ρ := by rw [← Category.assoc, hk0fac]
  have e1 : k1' ≫ π ≫ ρ = k1 ≫ ρ := by rw [← Category.assoc, hk1fac]
  have p0 : ∀ a : L0.left, (π.left ≫ ρ.left) (k0'.left a) = (k0 ≫ ρ).left a := fun a =>
    congrArg (fun g : L0 ⟶ Over.mk (r ≫ y) => g.left a) e0
  have p1 : ∀ a : L1.left, (π.left ≫ ρ.left) (k1'.left a) = (k1 ≫ ρ).left a := fun a =>
    congrArg (fun g : L1 ⟶ Over.mk (r ≫ y) => g.left a) e1
  have hdis01 : Disjoint (Set.range k0'.left) (Set.range (σ1 ≫ k1').left) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have hmem : (k0 ≫ ρ).left a ∈ Set.range j0 := h0range ⟨a, rfl⟩
    have hmem' : (k0 ≫ ρ).left a ∈ Set.range s1 := by
      have hb' : k1'.left (σ1.left b) = k0'.left a := hb
      have h : (σ1 ≫ k1 ≫ ρ).left b = (k0 ≫ ρ).left a := by
        rw [← p0 a, ← hb', p1]
        rfl
      exact h ▸ h1t ⟨b, rfl⟩
    rw [hr0] at hmem
    exact hmem hmem'
  have hdis10 : Disjoint (Set.range k1'.left) (Set.range (σ0 ≫ k0').left) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have hmem : (k1 ≫ ρ).left a ∈ Set.range j1 := by
      have h : (k1 ≫ ρ).left a = j1 (i1.hom a) :=
        congrArg (fun g : L1.left ⟶ Pl => g a) hpb1.w
      exact ⟨_, h.symm⟩
    have hmem' : (k1 ≫ ρ).left a ∈ Set.range t0.left := by
      have hb' : k0'.left (σ0.left b) = k1'.left a := hb
      have h : (σ0 ≫ k0 ≫ ρ).left b = (k1 ≫ ρ).left a := by
        rw [← p1 a, ← hb', p0]
        rfl
      exact h ▸ h0t ⟨b, rfl⟩
    rw [hr1] at hmem
    exact hmem hmem'
  have hov : ∀ (a : L0.left) (b : L1.left), k0.left a = k1.left b → k0'.left a = k1'.left b := by
    intro a b hab
    have hmem : k1.left b ∈ ρ.left ⁻¹ᵁ j1.opensRange := by
      have h : ρ.left (k1.left b) = j1 (i1.hom b) :=
        congrArg (fun g : L1.left ⟶ Pl => g b) hpb1.w
      exact ⟨_, h.symm⟩
    have q0 : π.left (k0'.left a) = k1.left b := by
      rw [← hab]
      exact congrArg (fun g : L0 ⟶ W => g.left a) hk0fac
    have q1 : π.left (k1'.left b) = k1.left b :=
      congrArg (fun g : L1 ⟶ W => g.left b) hk1fac
    have m0 : k0'.left a ∈ π.left ⁻¹ᵁ (ρ.left ⁻¹ᵁ j1.opensRange) := by
      change π.left (k0'.left a) ∈ ρ.left ⁻¹ᵁ j1.opensRange
      rw [q0]
      exact hmem
    have m1 : k1'.left b ∈ π.left ⁻¹ᵁ (ρ.left ⁻¹ᵁ j1.opensRange) := by
      change π.left (k1'.left b) ∈ ρ.left ⁻¹ᵁ j1.opensRange
      rw [q1]
      exact hmem
    have h : (π.left ∣_ ρ.left ⁻¹ᵁ j1.opensRange) ⟨k0'.left a, m0⟩ =
        (π.left ∣_ ρ.left ⁻¹ᵁ j1.opensRange) ⟨k1'.left b, m1⟩ := by
      apply Subtype.ext
      refine Eq.trans (morphismRestrict_base_coe π.left (ρ.left ⁻¹ᵁ j1.opensRange)
        ⟨k0'.left a, m0⟩) ?_
      refine Eq.trans ?_ (morphismRestrict_base_coe π.left (ρ.left ⁻¹ᵁ j1.opensRange)
        ⟨k1'.left b, m1⟩).symm
      exact q0.trans q1.symm
    exact congrArg Subtype.val
      ((π.left ∣_ ρ.left ⁻¹ᵁ j1.opensRange).isOpenEmbedding.injective h)
  exact ⟨Z.left, Z.hom, actZ, k0', k1', sg, hZint, hZproper, hZsmooth, hk0hom, hk1hom, hk0open,
    hk1open, hsgmod, e0, e1, hk0closed σ0 inferInstance, hk1closed σ1 inferInstance, hdis01,
    hdis10, hov, M, hMample, hMlin⟩

end HodgeAtoms
