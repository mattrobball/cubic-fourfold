module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.DualClass.Basic
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.DualClass.Slice
public import SymplecticGeometry.Geometry.Manifold.TubularNeighborhood.Normalized
public import SymplecticGeometry.AlgebraicTopology.Cohomology.Local.Restrict
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import SymplecticGeometry.Topology.VectorBundle.Orientation.ThomClass

public section

open Bundle CategoryTheory Set
open scoped Manifold ContDiff Topology

namespace HodgeAtoms

local notation "ℤₗ" => ModuleCat.of ℤ (ULift ℤ)

/-- **Relative dual class pulls back along a fibre test map to the model Thom generator.**
For a smooth embedding with a normalized tube, a test map from the model fibre whose
derivative realizes a normal-space equivalence `m`, and an orientation `ν` of the model fibre
carried by `m` to the normal orientation at the point, the pullback of the relative dual class
along the test map of pairs equals `ν.modelThomGenerator`. -/
@[blueprint "oriented_tube_thom_poincare_dual_absolute_dual_class_rel_pull"]
theorem orientedTubeThomPoincareDual_absoluteDualClass_relPull
    {E V P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {H G : Type} [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
    [I.Boundaryless] [J.Boundaryless]
    {Z X : Type} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
    [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X]
    [T2Space X] [SecondCountableTopology X]
    (f : TauCeti.SmoothEmbedding I J ∞ Z X)
    (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    (hf : IsClosed (Set.range ⇑f))
    {W : TopologicalSpace.Opens X}
    {Φ : letI := f.normalSpaceFiberBundle hn hdim
      TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W}
    (hΦ : f.IsNormalizedTube hn hdim Φ)
    {r : ℕ}
    (o : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TauCeti.VectorBundleOrientation P (fun x ↦ f.isImmersion.NormalSpace x hn) (Fin r))
    (hr : Module.finrank ℝ P = r)
    (x : Z)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (ν : Orientation ℝ Q (Fin r))
    (hQ : Module.finrank ℝ Q = r)
    (m : Q ≃L[ℝ] f.isImmersion.NormalSpace x hn)
    (hm : ν.map (Fin r) m.toLinearEquiv = o x)
    (g : Q → X) (hg : Continuous g) (hg0 : g 0 = f x)
    (hgf : ∀ v : Q, g v ∈ Set.range ⇑f → v = 0)
    (A : Q →L[ℝ] V) (hAderiv : HasMFDerivAt 𝓘(ℝ, Q) J g 0 A)
    (hA : ∀ v : Q, f.isImmersion.normalClassL x hn (A v) = m v) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of Q) (Y := TopCat.of X)
          (TopCat.ofHom ⟨g, hg⟩)
          (B := {0}ᶜ) (B' := (Set.range ⇑f)ᶜ)
          (fun v hv h ↦ (Set.mem_compl_singleton_iff.1 hv) (hgf v h))) r
        (f.relDualClass hn hdim hf o hr) =
      ν.modelThomGenerator hQ := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  -- Local-degree on univ ⊆ Q.
  have hslice :=
    TauCeti.SmoothEmbedding.singularCohomologyMap_slice_eq_of_hasFDerivAt (R := ℤₗ) (k := ℤ)
      (M := ℤₗ) hΦ x m Filter.univ_mem hg.continuousOn hg0 (fun w _ ↦ hgf w) hAderiv hA
      (f.relDualClass hn hdim hf o hr)
  -- Normal slice of relDualClass is the model generator after m.
  have hnorm :=
    TauCeti.SmoothEmbedding.singularCohomologyMap_normalSlice_relDualClass f hn hdim hf o hr hΦ
      x ν hQ m hm
  -- Univ inclusion of pairs (univ, univ \ {0}) → (Q, Q \ {0}).
  let ι : TopPair.ofSubset
      ({⟨(0 : Q), mem_univ 0⟩}ᶜ : Set (TopCat.of (univ : Set Q))) ⟶
      TopPair.ofSubset ({0}ᶜ : Set (TopCat.of Q)) :=
    TopPair.ofSubsetMap (X := TopCat.of (univ : Set Q)) (Y := TopCat.of Q)
      (TopCat.ofHom (ContinuousMap.subtypeVal univ))
      (B := {⟨(0 : Q), mem_univ 0⟩}ᶜ) (B' := {0}ᶜ)
      (fun _ hw h ↦ hw (Subtype.ext (Set.mem_singleton_iff.1 h)))
  -- ι ≫ ofSubsetMap g = ofSubsetMap (univ.domRestrict g).
  have hcomp : ι ≫
      TopPair.ofSubsetMap (X := TopCat.of Q) (Y := TopCat.of X)
        (TopCat.ofHom ⟨g, hg⟩)
        (B := {0}ᶜ) (B' := (Set.range ⇑f)ᶜ)
        (fun v hv h ↦ (Set.mem_compl_singleton_iff.1 hv) (hgf v h)) =
    TopPair.ofSubsetMap (X := TopCat.of (univ : Set Q)) (Y := TopCat.of X)
      (TopCat.ofHom ⟨(univ : Set Q).domRestrict g, hg.continuousOn.domRestrict⟩)
      (B := {⟨(0 : Q), mem_univ 0⟩}ᶜ) (B' := (Set.range ⇑f)ᶜ)
      (fun w hw h ↦ hw (Subtype.ext (hgf w.val h))) := by
    refine TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ ?_
    ext w
    rfl
  -- After ι, both sides equal ι_* (modelThomGenerator).
  have hι :
      TopPair.singularCohomologyMap ι r
          (TopPair.singularCohomologyMap
            (TopPair.ofSubsetMap (X := TopCat.of Q) (Y := TopCat.of X)
              (TopCat.ofHom ⟨g, hg⟩)
              (B := {0}ᶜ) (B' := (Set.range ⇑f)ᶜ)
              (fun v hv h ↦ (Set.mem_compl_singleton_iff.1 hv) (hgf v h))) r
            (f.relDualClass hn hdim hf o hr)) =
        TopPair.singularCohomologyMap ι r (ν.modelThomGenerator hQ) := by
    rw [← TopPair.singularCohomologyMap_comp_apply, hcomp, hslice]
    -- LHS is now (ι ≫ m.complZeroPairIso.hom)_* (normalSlice_* relDual).
    rw [TopPair.singularCohomologyMap_comp_apply
      (f := ι) (g := m.complZeroPairIso.hom)]
    rw [← TopPair.singularCohomologyMap_comp_apply
      (f := m.complZeroPairIso.hom)
      (g := f.normalSlice hn hdim Φ hΦ.apply_zeroSection x)]
    rw [hnorm]
  -- Cancel ι by injectivity (Iso.refl on (Q, Q \ {0})).
  exact (TopPair.injective_singularCohomologyMap_ofSubsetMap_subtypeVal_univ_comp
    (R := ℤₗ) (k := ℤ) (M := ℤₗ) (0 : Q) (Iso.refl _) r hι)

end HodgeAtoms
