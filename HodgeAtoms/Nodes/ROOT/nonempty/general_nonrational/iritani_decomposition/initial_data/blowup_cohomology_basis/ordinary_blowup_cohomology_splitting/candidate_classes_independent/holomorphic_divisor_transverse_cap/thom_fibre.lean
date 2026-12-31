module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Topology.VectorBundle.Orientation.ThomClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_thom_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_thom_transfer

public section

open CategoryTheory Bundle Module TauCeti

namespace HodgeAtoms

variable {B B' F : Type} [TopologicalSpace B] [TopologicalSpace B']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {E' : B' → Type} [TopologicalSpace (TotalSpace F E')] [∀ b, AddCommMonoid (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F E'] [VectorBundle ℝ F E']

/-- **Fibres of the canonical Thom classes.** A linear isomorphism `ψ` of a fibre `E_b` with a
fibre `E'_{b'}` which carries the orientation `o b` to `o' b'` pulls the restriction of the
canonical Thom class of `o'` back to that of the canonical Thom class of `o`. -/
theorem singularCohomologyMap_fiber_canonicalThomClass {r : ℕ}
    (o : VectorBundleOrientation F E (Fin r)) (o' : VectorBundleOrientation F E' (Fin r))
    (hr : finrank ℝ F = r) {b : B} {b' : B'} (ψ : E b ≃L[ℝ] E' b')
    (hψ : (o b).map (Fin r) ψ.toLinearEquiv = o' b') :
    TopPair.singularCohomologyMap (ψ.complZeroPairIso.hom ≫ fiberThomPairMap F E' b') r
        (o'.canonicalThomClass hr) =
      TopPair.singularCohomologyMap (fiberThomPairMap F E b) r (o.canonicalThomClass hr) := by
  set e := trivializationAt F E b
  have hb : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
  set e' := trivializationAt F E' b'
  have hb' : b' ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' b'
  rw [TopPair.singularCohomologyMap_comp_apply,
    o'.singularCohomologyMap_fiberThomPairMap_canonicalThomClass hr e' hb',
    o.singularCohomologyMap_fiberThomPairMap_canonicalThomClass hr e hb,
    ← TopPair.singularCohomologyMap_comp_apply, ← Iso.trans_hom,
    ← ContinuousLinearEquiv.complZeroPairIso_trans, ← hψ,
    Trivialization.mapOrientation_apply, Trivialization.mapOrientation_apply,
    ← Orientation.map_trans]
  exact Orientation.singularCohomologyMap_modelThomGenerator_map_eq (o b)
    (ψ.trans (e'.continuousLinearEquivAt ℝ b' hb')) _ hr hr

/-- **Fibres of the complex canonical Thom classes.** The complex images of the canonical Thom
classes restrict compatibly along an orientation preserving isomorphism of fibres. -/
theorem singularCohomologyMap_fiber_complexThomClass {r : ℕ}
    (o : VectorBundleOrientation F E (Fin r)) (o' : VectorBundleOrientation F E' (Fin r))
    (hr : finrank ℝ F = r) {b : B} {b' : B'} (ψ : E b ≃L[ℝ] E' b')
    (hψ : (o b).map (Fin r) ψ.toLinearEquiv = o' b') :
    TopPair.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (ψ.complZeroPairIso.hom ≫ fiberThomPairMap F E' b') r
        (((singularRelativeCoefficientChange (Int.castRingHom ℂ) (thomPair F E')).1.2 r).hom
          (TopPair.singularCohomologyLinearCongr
            (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
            _ _ _ _ (o'.canonicalThomClass hr))) =
      TopPair.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (fiberThomPairMap F E b) r
        (((singularRelativeCoefficientChange (Int.castRingHom ℂ) (thomPair F E)).1.2 r).hom
          (TopPair.singularCohomologyLinearCongr
            (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
            _ _ _ _ (o.canonicalThomClass hr))) := by
  rw [← singularRelativeCoefficientChange_singularCohomologyMap_apply,
    ← singularRelativeCoefficientChange_singularCohomologyMap_apply]
  congr 1
  have h := congrArg (TopPair.singularCohomologyLinearCongr
    (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear) _
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ)) r)
    (singularCohomologyMap_fiber_canonicalThomClass o o' hr ψ hψ)
  rw [TopPair.singularCohomologyLinearCongr_naturality,
    TopPair.singularCohomologyLinearCongr_naturality] at h
  exact h

end HodgeAtoms
