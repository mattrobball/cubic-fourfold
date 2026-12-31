module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.CategoryTheory.Sites.Units
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
import Mathlib.Topology.Sheaves.LocallySurjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.picard_class_surjective.square_zero_units_H1_surjective"]
theorem square_zero_units_H1_surjective
    {X Z : Scheme.{u}} [IsNoetherian X]
    (i : Z ⟶ X) [hi : IsClosedImmersion i]
    (hdim : topologicalKrullDim X ≤ 1)
    (hsq : i.ker ^ 2 = 0) :
    Function.Surjective i.base ∧
      Function.Surjective
        (CategoryTheory.Sheaf.H.map
          ((CategoryTheory.Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology X.carrier)).map
            (⟨i.c⟩ : X.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} i.base).obj Z.sheaf)) 1) := by
  have hsurj : Function.Surjective i.base := by
    rw [← Set.range_eq_univ]
    have hsup : (i.ker.support : Set X) = Set.univ := by
      have h1 : i.ker.support = (i.ker ^ 2).support := (i.ker.support_pow 2 (by norm_num)).symm
      rw [h1, hsq]
      exact congrArg (fun c : TopologicalSpace.Closeds X => (c : Set X))
        (Scheme.IdealSheafData.support_bot (X := X))
    rw [Scheme.Hom.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq] at hsup
    exact hsup
  refine ⟨hsurj, ?_⟩
  let J := Opens.grothendieckTopology X.carrier
  let φ : (CategoryTheory.Sheaf.additiveUnitsFunctor J).obj X.sheaf ⟶
      (CategoryTheory.Sheaf.additiveUnitsFunctor J).obj
        ((TopCat.Sheaf.pushforward CommRingCat.{u} i.base).obj Z.sheaf) :=
    (CategoryTheory.Sheaf.additiveUnitsFunctor J).map
      (⟨i.c⟩ : X.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} i.base).obj Z.sheaf)
  have hloc : CategoryTheory.Sheaf.IsLocallySurjective φ := by
    change TopCat.Presheaf.IsLocallySurjective φ.hom
    rw [TopCat.Presheaf.isLocallySurjective_iff]
    intro U t x hxU
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
    let Va : X.affineOpens := ⟨V, hV⟩
    have happ_surj : Function.Surjective (i.app V) := i.app_surjective V hV
    have hker_sq : (RingHom.ker (i.app V).hom) ^ 2 = ⊥ := by
      have h1 : (i.ker ^ 2).ideal Va = ⊥ := by
        rw [hsq]
        rfl
      rw [Scheme.IdealSheafData.ideal_pow] at h1
      have h2 : i.ker.ideal Va = RingHom.ker (i.app V).hom := i.ker_apply Va
      rwa [← h2]
    refine ⟨V, hVU, ?_, hxV⟩
    let tV : ((CategoryTheory.Sheaf.additiveUnitsFunctor J).obj
        ((TopCat.Sheaf.pushforward CommRingCat.{u} i.base).obj Z.sheaf)).obj.obj
        (Opposite.op V) :=
      ((CategoryTheory.Sheaf.additiveUnitsFunctor J).obj
        ((TopCat.Sheaf.pushforward CommRingCat.{u} i.base).obj Z.sheaf)).obj.map
        (homOfLE hVU).op t
    let u : (Γ(Z, i ⁻¹ᵁ V))ˣ := Additive.toMul tV
    obtain ⟨a, ha⟩ := happ_surj u.val
    obtain ⟨b, hb⟩ := happ_surj u.inv
    have hab : a * b - 1 ∈ RingHom.ker (i.app V).hom := by
      rw [RingHom.mem_ker, map_sub, map_mul, map_one]
      change (i.app V) a * (i.app V) b - 1 = 0
      rw [ha, hb, Units.val_inv, sub_self]
    have h0 : (a * b - 1) ^ 2 = 0 :=
      Ideal.mem_bot.mp (hker_sq ▸ Ideal.pow_mem_pow hab 2)
    let v : (Γ(X, V))ˣ :=
      { val := a
        inv := b * (2 - a * b)
        val_inv := by
          have h1 : a * (b * (2 - a * b)) = 1 - (a * b - 1) ^ 2 := by ring
          rw [h1, h0, sub_zero]
        inv_val := by
          have h1 : b * (2 - a * b) * a = 1 - (a * b - 1) ^ 2 := by ring
          rw [h1, h0, sub_zero] }
    refine ⟨Additive.ofMul v, ?_⟩
    have hv : Units.map (i.app V).hom.toMonoidHom v = u := by
      ext
      exact ha
    change Additive.ofMul (Units.map (i.app V).hom.toMonoidHom v) = tV
    rw [hv]
    rfl
  have hepi : Epi φ := CategoryTheory.Sheaf.epi_of_isLocallySurjective φ
  let S : ShortComplex (CategoryTheory.Sheaf J AddCommGrpCat.{u}) :=
    ShortComplex.mk (Limits.kernel.ι φ) φ (Limits.kernel.condition φ)
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_f_is_kernel S (Limits.kernelIsKernel φ))
      (inferInstance : Mono (Limits.kernel.ι φ))
      hepi
  intro x₃
  have hsub : Subsingleton (CategoryTheory.Sheaf.H S.X₁ 2) :=
    HodgeAtoms.noetherian_dim_one_cohomology_vanishes X.carrier hdim S.X₁ 2 (le_refl 2)
  have hδ : CategoryTheory.Sheaf.H.δ hS 1 2 rfl x₃ = 0 := Subsingleton.elim _ _
  exact CategoryTheory.Sheaf.H.longSequence_exact₃ hS x₃ rfl hδ

end HodgeAtoms
