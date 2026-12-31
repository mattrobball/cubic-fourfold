module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.pullback_nonvanishing

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/-- Ampleness restricts along closed immersions. -/
@[blueprint "ample_pullback_closed_immersion"]
theorem HodgeAtoms.amplePullbackClosedImmersion
    {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    (H : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) (hH : HodgeAtoms.IsAmple Y H) :
    HodgeAtoms.IsAmple Z ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj H) := by
  open TauCeti.AlgebraicGeometry AlgebraicGeometry in
  have hH' : (TauCeti.AlgebraicGeometry.LineBundleClass.mk H).IsAmple := hH
  haveI : CompactSpace Y := hH'.compactSpace
  haveI : CompactSpace Z := i.isClosedEmbedding.compactSpace
  refine ⟨inferInstance, fun z ↦ ?_⟩
  obtain ⟨n, hn, L, hL, s, hx, hs⟩ :=
    hH'.exists_isAffineOpen_nonvanishingLocus (i z)
  let Lz : TauCeti.AlgebraicGeometry.InvertibleSheaf Z :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L
  have hLz :
      TauCeti.AlgebraicGeometry.LineBundleClass.mk Lz =
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj H)) ^ n := by
    have eL := TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk (f := i) (L := L)
    have eH := TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk (f := i) (L := H)
    have h1 : TauCeti.AlgebraicGeometry.LineBundleClass.mk Lz =
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback i
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) := eL.symm
    have h2 : TauCeti.AlgebraicGeometry.LineBundleClass.pullback i
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) =
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback i
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk H)) ^ n := by
      rw [hL, TauCeti.AlgebraicGeometry.LineBundleClass.pullback_pow]
    have h3 : (TauCeti.AlgebraicGeometry.LineBundleClass.pullback i
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk H)) ^ n =
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj H)) ^ n := by
      rw [eH]
    exact h1.trans (h2.trans h3)
  let sz : Γ(Lz.obj, ⊤) :=
    (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L.obj).app ⊤ s)
  have hmem : z ∈ Lz.obj.nonvanishingLocus sz := by
    have hle := HodgeAtoms.le_nonvanishingLocus_pullback_unit i L.obj s
    exact hle (show z ∈ i ⁻¹ᵁ L.obj.nonvanishingLocus s from hx)
  have haff : IsAffineOpen (Lz.obj.nonvanishingLocus sz) := by
    have heq : Lz.obj.nonvanishingLocus sz = i ⁻¹ᵁ L.obj.nonvanishingLocus s :=
      le_antisymm (HodgeAtoms.nonvanishingLocus_pullback_unit_le i L.obj s)
        (HodgeAtoms.le_nonvanishingLocus_pullback_unit i L.obj s)
    rw [heq]
    exact hs.preimage i
  exact ⟨n, hn, Lz, hLz, sz, hmem, haff⟩
