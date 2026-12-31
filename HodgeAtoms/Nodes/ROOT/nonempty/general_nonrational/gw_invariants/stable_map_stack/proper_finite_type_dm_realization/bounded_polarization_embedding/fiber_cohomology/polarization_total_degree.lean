module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.stable_map_polarization_dualizing_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.stable_map_polarization_marking_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.stable_map_polarization_euler_degree_tensor_add
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.stable_map_polarization_map_triple_degree

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- On a genus-zero pointed prestable curve over an algebraically closed field, with a map to
`Y` of degree `d` against `H`, the stable-map polarization has total degree `3 * d + n - 2`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.polarization_total_degree"]
theorem stableMapPolarization_eulerDegree_eq
    {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] (n d e : ℕ)
    (P : PointedPrestableFamily (Spec (.of K)) n)
    (f : P.total ⟶ Y)
    (hf : f ≫ (Y ↘ Spec (.of K)) = P.toBase) (H : InvertibleSheaf Y)
    (hdegree : PrestableMap.degree K ⟨P, f, hf⟩ (LineBundleClass.mk H) = (d : ℤ))
    (hformula : e + 2 = 3 * d + n)
    (hgenus : Stack.GenusZero P.toBase) :
    InvertibleSheaf.eulerDegree K (stableMapPolarization P f H) = (e : ℤ) := by
  classical
  let ω := (schemeNodalDualizingDescent (𝟙 (Spec (.of K))) P.toBase P.toBase
    (Category.comp_id P.toBase)).1
  let I := P.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf
  let H₃ := (H.tensorProduct H).tensorProduct H
  have hω : InvertibleSheaf.eulerDegree K ω = -2 := by
    simpa [ω] using stableMapPolarization_dualizingDegree K n P hgenus
  have hI : InvertibleSheaf.eulerDegree K (InvertibleSheaf.dual I) = (n : ℤ) := by
    simpa [I] using stableMapPolarization_markingDegree K n P
  have hH₃ : InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback f).obj H₃) =
      3 * (d : ℤ) := by
    calc
      InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback f).obj H₃) =
          3 * PrestableMap.degree K ⟨P, f, hf⟩ (LineBundleClass.mk H) := by
            simpa [H₃] using stableMapPolarization_mapTripleDegree K n P f hf H
      _ = 3 * (d : ℤ) := by rw [hdegree]
  have hAdd :
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.tensorProduct
          (InvertibleSheaf.tensorProduct ω (InvertibleSheaf.dual I))
          ((InvertibleSheaf.pullback f).obj H₃))) =
        InvertibleSheaf.eulerDegree K ω +
          InvertibleSheaf.eulerDegree K (InvertibleSheaf.dual I) +
          InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback f).obj H₃) := by
    rw [stableMapPolarization_eulerDegree_tensorAdd K n P]
    rw [stableMapPolarization_eulerDegree_tensorAdd K n P]
  have htotal : InvertibleSheaf.eulerDegree K (stableMapPolarization P f H) =
      -2 + (n : ℤ) + 3 * (d : ℤ) := by
    unfold stableMapPolarization
    change InvertibleSheaf.eulerDegree K ((InvertibleSheaf.tensorProduct
        (InvertibleSheaf.tensorProduct ω (InvertibleSheaf.dual I))
        ((InvertibleSheaf.pullback f).obj H₃))) = _
    rw [hAdd, hω, hI, hH₃]
  rw [htotal]
  have hformulaZ : (e : ℤ) + 2 = 3 * (d : ℤ) + (n : ℤ) := by
    exact_mod_cast hformula
  omega

end HodgeAtoms
