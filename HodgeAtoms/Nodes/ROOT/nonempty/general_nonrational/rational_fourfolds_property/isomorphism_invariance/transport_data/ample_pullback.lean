module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.pullback_nonvanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Pullback of an ample invertible sheaf along an isomorphism of schemes is ample. -/
@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.ample_pullback"]
theorem isAmple_pullback_of_iso {X Y : Scheme.{u}} (e : X ≅ Y)
    (L : InvertibleSheaf Y) (hL : IsAmple Y L) :
    IsAmple X ((InvertibleSheaf.pullback e.hom).obj L) := by
  have : CompactSpace Y := hL.compactSpace
  refine ⟨e.hom.homeomorph.symm.compactSpace, fun x => ?_⟩
  obtain ⟨n, hn, M, hM, s, hxs, haff⟩ := hL.exists_isAffineOpen_nonvanishingLocus (e.hom.base x)
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y M.obj := M.property
  let M' : InvertibleSheaf X := (InvertibleSheaf.pullback e.hom).obj M
  let s' : Γ(M'.obj, ⊤) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit.app M.obj).app ⊤ s
  have hM' : LineBundleClass.mk M' =
      (LineBundleClass.mk ((InvertibleSheaf.pullback e.hom).obj L)) ^ n := by
    calc
      LineBundleClass.mk M'
          = LineBundleClass.pullback e.hom (LineBundleClass.mk M) :=
        (LineBundleClass.pullback_mk e.hom M).symm
      _ = LineBundleClass.pullback e.hom ((LineBundleClass.mk L) ^ n) := by
        rw [hM]
      _ = (LineBundleClass.pullback e.hom (LineBundleClass.mk L)) ^ n :=
        LineBundleClass.pullback_pow e.hom (LineBundleClass.mk L) n
      _ = (LineBundleClass.mk ((InvertibleSheaf.pullback e.hom).obj L)) ^ n := by
        rw [LineBundleClass.pullback_mk]
  have hlocus : M'.obj.nonvanishingLocus s' = e.hom ⁻¹ᵁ M.obj.nonvanishingLocus s :=
    le_antisymm
      (nonvanishingLocus_pullback_unit_le e.hom M.obj s)
      (le_nonvanishingLocus_pullback_unit e.hom M.obj s)
  refine ⟨n, hn, M', hM', s', ?_, ?_⟩
  · rw [hlocus]
    exact hxs
  · rw [hlocus]
    exact haff.preimage_of_isIso e.hom

end HodgeAtoms
