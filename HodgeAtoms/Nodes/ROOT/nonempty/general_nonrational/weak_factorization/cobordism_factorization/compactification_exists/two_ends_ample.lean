module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Smooth
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.SmoothSliceSeparablePoint
import StacksFrontier.RingTheory.IntegrallyClosed.Stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.resolved_ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.projective_line_ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.projective_line_center
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.resolution_open_pieces

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- A smooth proper model `Z` with a torus action, mapping projectively and equivariantly to a
projective line model `P` over `Y` and isomorphically over the chart away from the fixed section
`t₀`, has a linearized line bundle that is relatively ample over `Y`. -/
theorem exists_linearized_ample_twoEnds {Y P Z : Scheme.{0}} (y : Y ⟶ 𝐒) [IsIntegral Y]
    [IsProper y] [Smooth y] (r : P ⟶ Y) [IsProper r] [Smooth r] [IsIntegral P]
    [ModObj 𝐆 (Over.mk (r ≫ y))] (z : Z ⟶ 𝐒) [IsIntegral Z] [IsProper z] [Smooth z]
    [ModObj 𝐆 (Over.mk z)] (sg : Over.mk z ⟶ Over.mk (r ≫ y)) [IsModHom 𝐆 sg]
    [IsGrothendieckProjective sg.left] (j0 j1 : AffineSpace PUnit Y ⟶ P) [IsOpenImmersion j0]
    [IsOpenImmersion j1] (hj0 : j0 ≫ r = AffineSpace PUnit Y ↘ Y)
    (hj1 : j1 ≫ r = AffineSpace PUnit Y ↘ Y) (t0 : Over.mk y ⟶ Over.mk (r ≫ y))
    [IsClosedImmersion t0.left] (s1 : Y ⟶ P) [IsClosedImmersion s1]
    (hs0 : t0.left = AffineSpace.homOfVector (𝟙 Y) 0 ≫ j0)
    (hs1 : s1 = AffineSpace.homOfVector (𝟙 Y) 0 ≫ j1)
    (hr0 : Set.range j0 = (Set.range s1)ᶜ) (hr1 : Set.range j1 = (Set.range t0.left)ᶜ)
    (hoverlap : ∀ (T : Scheme.{0}) (a b : T ⟶ AffineSpace PUnit Y), a ≫ j0 = b ≫ j1 →
      a.appTop (AffineSpace.coord Y PUnit.unit) * b.appTop (AffineSpace.coord Y PUnit.unit) = 1)
    (hfix : (𝐆 ◁ t0) ≫ γ[𝐆, Over.mk (r ≫ y)] = snd 𝐆 (Over.mk y) ≫ t0)
    (hiso : IsIso (sg.left ∣_ j1.opensRange)) :
    ∃ M : InvertibleSheaf Z, (LineBundleClass.mk M).IsRelativelyAmple (sg.left ≫ r) ∧
      Nonempty (CoherentLinearizationGeneral (G := 𝐆) z M.obj) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian y
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (r ≫ y)
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace y
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace (r ≫ y)
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian z
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace z
  have : AlgebraicGeometry.IsNoetherian Z := {}
  have : IsIntegral (Over.mk z).left := ‹IsIntegral Z›
  have : IsIntegral (𝐆 ⊗ Over.mk z).left := isIntegral_torus_prod (Over.mk z)
  have : Smooth 𝐆.hom :=
    (TauCeti.DiagonalizableGroup.smooth_groupScheme_iff ℂ 1 _).mpr fun g hg => by simpa using hg
  have : IsAffine 𝐆.left := by
    have hT : 𝐆.left = Spec (CommRingCat.of (MonoidAlgebra ℂ
        (TauCeti.SplitTorus.characterGroup (Fin 1)))) :=
      TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))
    rw [hT]
    infer_instance
  have : Smooth (Over.mk z).hom := ‹Smooth z›
  have : QuasiCompact (Over.mk z).hom := inferInstanceAs (QuasiCompact z)
  have : Smooth (𝐆 ⊗ Over.mk z).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  have : QuasiCompact (𝐆 ⊗ Over.mk z).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  have : IsLocallyNoetherian (𝐆 ⊗ Over.mk z).left :=
    LocallyOfFiniteType.isLocallyNoetherian (𝐆 ⊗ Over.mk z).hom
  have : CompactSpace (𝐆 ⊗ Over.mk z).left :=
    QuasiCompact.compactSpace_of_compactSpace (𝐆 ⊗ Over.mk z).hom
  have : AlgebraicGeometry.IsNoetherian (𝐆 ⊗ Over.mk z).left := {}
  have normal : ∀ x : (𝐆 ⊗ Over.mk z).left,
      IsIntegrallyClosed ((𝐆 ⊗ Over.mk z).left.presheaf.stalk x) := fun x => by
    have := Stacks.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth_over_field
      (𝐆 ⊗ Over.mk z).hom x
    exact Stacks.isIntegrallyClosed_of_isRegularLocalRing _
  have hP : ∀ x : P, IsRegularLocalRing (P.presheaf.stalk x) := fun x =>
    Stacks.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth_over_field (r ≫ y) x
  obtain ⟨hK0, hamp⟩ := exists_projectiveLine_ample r j0 j1 hj0 hj1 t0.left s1 hs0 hs1 hr0 hr1
    hoverlap
  let s0 : Y ⟶ P := t0.left
  let K0 : P.IdealSheafData := s0.ker
  have : IsClosedImmersion s0 := ‹IsClosedImmersion t0.left›
  have hsupp : (K0.support : Set P) = Set.range t0.left := by
    change (s0.ker.support : Set P) = Set.range s0
    rw [Scheme.Hom.support_ker]
    exact s0.isClosedEmbedding.isClosed_range.closure_eq
  have hcompl : K0.support.compl = j1.opensRange := by
    apply TopologicalSpace.Opens.ext
    change (K0.support : Set P)ᶜ = Set.range j1
    rw [hsupp, hr1]
  have hsg : IsIso (sg.left ∣_ K0.support.compl) := by
    rw [hcompl]
    exact hiso
  have hmem : ∀ x : (𝐆 ⊗ Over.mk z).left,
      γ[𝐆, Over.mk z].left x ∈ sg.left ⁻¹' (K0.support : Set P) ↔
        (snd 𝐆 (Over.mk z)).left x ∈ sg.left ⁻¹' (K0.support : Set P) := by
    intro x
    have h := comap_ker_smul_eq_of_fixed t0 hfix
    have hs : γ[𝐆, Over.mk (r ≫ y)].left ⁻¹' (K0.support : Set P) =
        (snd 𝐆 (Over.mk (r ≫ y))).left ⁻¹' (K0.support : Set P) := by
      have h' := congrArg (fun I => (I.support : Set (𝐆 ⊗ Over.mk (r ≫ y)).left)) h
      simpa only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]
        using h'
    have e0 : γ[𝐆, Over.mk z] ≫ sg = (𝐆 ◁ sg) ≫ γ[𝐆, Over.mk (r ≫ y)] :=
      IsModHom.smul_hom
    have e1 : γ[𝐆, Over.mk z].left ≫ sg.left =
        (𝐆 ◁ sg).left ≫ γ[𝐆, Over.mk (r ≫ y)].left :=
      congrArg CommaMorphism.left e0
    have e2 : (𝐆 ◁ sg).left ≫ (snd 𝐆 (Over.mk (r ≫ y))).left =
        (snd 𝐆 (Over.mk z)).left ≫ sg.left :=
      congrArg CommaMorphism.left (whiskerLeft_snd 𝐆 sg)
    change sg.left (γ[𝐆, Over.mk z].left x) ∈ (K0.support : Set P) ↔
      sg.left ((snd 𝐆 (Over.mk z)).left x) ∈ (K0.support : Set P)
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, e1, ← e2, Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply]
    exact Set.ext_iff.mp hs ((𝐆 ◁ sg).left x)
  have hne : (K0.support : Set P) ≠ Set.univ := by
    intro h
    obtain ⟨a⟩ : Nonempty Y := inferInstance
    have h1 : s1 a ∈ Set.range j1 := by
      rw [hs1, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    rw [hr1, ← hsupp, h] at h1
    exact h1 (Set.mem_univ _)
  exact exists_linearized_ample_of_projective_model z r sg.left normal hP K0 hK0 hsg hamp
    hmem hne

end HodgeAtoms
