module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Resolution.Defs
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Sections
import TauCeti.AlgebraicGeometry.Curves.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.component_map_model.map_resolved
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.component_map_model.markings_separated

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- **A regular model of one component map.** Let `R` be a discrete valuation ring whose fraction
field `K` has characteristic zero, `sY : Y ⟶ S` a proper morphism of schemes, `sR : Spec R ⟶ S`, and
`φ : ℙ¹_K ⟶ Y` a morphism over `S` (with `Spec K ⟶ Spec R ⟶ S`). Let `p 1, …, p s` be distinct
`K`-rational points of `ℙ¹_K`. Then there is a proper model `M` of `ℙ¹_K` over `R` (a flat finitely
presented `R`-scheme with an identification of its generic fibre with `ℙ¹_K`) such that the
special fibre of `M` is, as a set, the support of a simple normal crossings divisor (so `M` is
regular), `φ` extends to a morphism `g : M ⟶ Y` over `S`, and the sections of `M` over `R`
extending the `p i` have pairwise disjoint images. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.component_map_model"]
theorem componentMap_regularModel {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    {S Y : Scheme.{u}} (sY : Y ⟶ S) [IsProper sY] (sR : Spec (.of R) ⟶ S)
    (φ : projectiveLine K ⟶ Y)
    (hφ : φ ≫ sY = (projectiveLine K ↘ Spec (.of K)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)
    {s : ℕ} (p : Fin s → (Spec (.of K) ⟶ projectiveLine K))
    (hp : ∀ i, p i ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _) (hinj : Function.Injective p) :
    ∃ (M : TauCeti.Model R K (projectiveLine K) (projectiveLine K ↘ Spec (.of K)))
      (_ : M.IsProper),
      Scheme.IsSncDivisor (Set.range (TauCeti.specialFiberι R M.toBase)) ∧
      (∃ g : M.total ⟶ Y, g ≫ sY = M.toBase ≫ sR ∧ M.genericι ≫ g = φ) ∧
      Pairwise fun i j ↦ Disjoint (Set.range (M.extendSection (p i) (hp i)))
        (Set.range (M.extendSection (p j) (hp j))) := by
  obtain ⟨M, hMproper, hMsnc, ⟨g, hgbase, hgφ⟩⟩ :=
    componentMap_resolvedWithoutMarks sY sR φ hφ
  have : Scheme.IsCurveOver (X := projectiveLine K) K :=
    Scheme.IsCurveOver.of_smooth K (projectiveLine K)
  obtain ⟨N, hNproper, hNsnc, ⟨f, hdisjoint⟩⟩ :=
    separateMarkings_preservingSnc M hMproper hMsnc p hp hinj
  refine ⟨N, hNproper, hNsnc, ⟨f.hom ≫ g, ?_, ?_⟩, hdisjoint⟩
  · calc
      (f.hom ≫ g) ≫ sY = f.hom ≫ (g ≫ sY) := by simp
      _ = f.hom ≫ (M.toBase ≫ sR) := by rw [hgbase]
      _ = (f.hom ≫ M.toBase) ≫ sR := by simp
      _ = N.toBase ≫ sR := by rw [f.overBase]
  · calc
      N.genericι ≫ (f.hom ≫ g) = (N.genericι ≫ f.hom) ≫ g := by simp
      _ = M.genericι ≫ g := by rw [TauCeti.Model.genericι_hom]
      _ = φ := hgφ

end HodgeAtoms.Stack
