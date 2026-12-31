module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescent
import HodgeAtoms.Nodes.def.concept.stable_map_polarization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_euler_degree_sum_normalizations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.genus_zero_special_point_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.stable_map_polarization_component_degree_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.stable_map_polarization_marking_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.stable_map_polarization_euler_degree_tensor_add

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The relative nodal dualizing line on a genus-zero pointed prestable curve has Euler degree
`-2`. -/
@[blueprint "stable_map_polarization_dualizing_degree"]
theorem stableMapPolarization_dualizingDegree
    (K : Type u) [Field K] [IsAlgClosed K] (n : ℕ)
    (P : PointedPrestableFamily (Spec (.of K)) n)
    (hGenus : Stack.GenusZero P.toBase) :
    let ω := (schemeNodalDualizingDescent (𝟙 (Spec (.of K))) P.toBase P.toBase
      (Category.comp_id P.toBase)).1
    InvertibleSheaf.eulerDegree K ω = -2 := by
  classical
  letI : IsLocallyNoetherian (Spec (.of K)) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of K)))
  letI : IsLocallyNoetherian P.total := LocallyOfFiniteType.isLocallyNoetherian P.toBase
  letI : CompactSpace P.total := QuasiCompact.compactSpace_of_compactSpace P.toBase
  letI : IsNoetherian P.total := ⟨⟩
  letI : Finite (irreducibleComponents P.total) :=
    finite_irreducibleComponents_of_isNoetherian
  letI : Fintype (irreducibleComponents P.total) :=
    Fintype.ofFinite (irreducibleComponents P.total)
  let ω := (schemeNodalDualizingDescent (𝟙 (Spec (.of K))) P.toBase P.toBase
    (Category.comp_id P.toBase)).1
  let I := P.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf
  let H₃ := InvertibleSheaf.tensorProduct
    (InvertibleSheaf.tensorProduct (InvertibleSheaf.trivial P.total)
      (InvertibleSheaf.trivial P.total)) (InvertibleSheaf.trivial P.total)
  have htriv : ∀ {X Y : Scheme.{u}} [X.Over (Spec (.of K))] (f : X ⟶ Y),
      InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback f).obj
        (InvertibleSheaf.trivial Y)) = 0 := by
    intro X Y _ f
    rw [InvertibleSheaf.eulerDegree_congr K (InvertibleSheaf.pullbackTrivialObjIso f)]
    exact InvertibleSheaf.eulerDegree_trivial K
  have hI : InvertibleSheaf.eulerDegree K (InvertibleSheaf.dual I) = (n : ℤ) := by
    simpa [I] using stableMapPolarization_markingDegree K n P
  have hH₃ : InvertibleSheaf.eulerDegree K
      ((InvertibleSheaf.pullback (𝟙 P.total)).obj H₃) = 0 := by
    have hdeg : InvertibleSheaf.eulerDegree K H₃ = 0 := by
      rw [stableMapPolarization_eulerDegree_tensorAdd K n P,
        stableMapPolarization_eulerDegree_tensorAdd K n P]
      simp [InvertibleSheaf.eulerDegree_trivial]
    have hiso : ((InvertibleSheaf.pullback (𝟙 P.total)).obj H₃).obj ≅ H₃.obj :=
      (ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullbackId P.total).app H₃)
    rw [InvertibleSheaf.eulerDegree_congr K hiso]
    exact hdeg
  have hPol : InvertibleSheaf.eulerDegree K
      (stableMapPolarization P (𝟙 P.total) (InvertibleSheaf.trivial P.total)) =
      InvertibleSheaf.eulerDegree K ω + (n : ℤ) := by
    unfold stableMapPolarization
    change InvertibleSheaf.eulerDegree K ((InvertibleSheaf.tensorProduct
        (InvertibleSheaf.tensorProduct ω (InvertibleSheaf.dual I))
        ((InvertibleSheaf.pullback (𝟙 P.total)).obj H₃))) = _
    rw [stableMapPolarization_eulerDegree_tensorAdd K n P,
      stableMapPolarization_eulerDegree_tensorAdd K n P, hI, hH₃]
    ring
  have hsum := nodal_euler_degree_sum_normalizations K P.total P.toBase
    (stableMapPolarization P (𝟙 P.total) (InvertibleSheaf.trivial P.total))
  have hspecial : (∑ w : ↥(irreducibleComponents P.total),
      (specialPointCount P w.2.1.genericPoint : ℤ)) =
      2 * (Fintype.card ↥(irreducibleComponents P.total) : ℤ) - 2 + (n : ℤ) :=
    genus_zero_special_point_sum K n P hGenus
  have h1 : InvertibleSheaf.eulerDegree K
      (stableMapPolarization P (𝟙 P.total) (InvertibleSheaf.trivial P.total)) =
      (∑ w : ↥(irreducibleComponents P.total),
        ((-2 : ℤ) + (specialPointCount P w.2.1.genericPoint : ℤ))) := by
    refine hsum.trans (Finset.sum_congr rfl fun w _ => ?_)
    have hform := stableMapPolarization_componentDegree_formula n P (𝟙 P.total)
      (InvertibleSheaf.trivial P.total) hGenus w.1 w.2
    letI : (P.total.fromSpecResidueField
        w.2.1.genericPoint).normalization.Over (Spec (.of K)) :=
      ⟨(P.total.fromSpecResidueField w.2.1.genericPoint).fromNormalization ≫ P.toBase⟩
    dsimp only at hform ⊢
    rw [Category.comp_id] at hform
    rw [htriv] at hform
    simpa using hform
  have htotal : InvertibleSheaf.eulerDegree K
      (stableMapPolarization P (𝟙 P.total) (InvertibleSheaf.trivial P.total)) =
      (n : ℤ) - 2 := by
    rw [h1, Finset.sum_add_distrib]
    have hconst : (∑ _v : ↥(irreducibleComponents P.total), (-2 : ℤ)) =
        -2 * (Fintype.card ↥(irreducibleComponents P.total) : ℤ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    rw [hconst]
    linarith [hspecial]
  have hω : InvertibleSheaf.eulerDegree K ω = -2 := by linarith [hPol, htotal]
  exact hω

end HodgeAtoms
