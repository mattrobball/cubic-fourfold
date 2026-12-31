module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.picard_class_surjective.square_zero_dim_one_picard_lifting

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.picard_class_surjective.nilpotent_picard_lifting_induction"]
theorem nilpotent_picard_lifting_induction
    {X Z : Scheme.{u} }
    [IsNoetherian X] [IsNoetherian Z]
    (i : Z ⟶ X) (hi : IsClosedImmersion i)
    (hdim : topologicalKrullDim X ≤ 1)
    (hnil : ∃ n : ℕ, 0 < n ∧ i.ker ^ n = 0) :
    ∀ (M : Z.Modules),
      TauCeti.SheafOfModules.IsInvertible (R := Z.ringCatSheaf) M →
      ∃ L : X.Modules,
        TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L ∧
        Nonempty ((Scheme.Modules.pullback i).obj L ≅ M) := by
  have hcover : ∀ {A B : Scheme.{u}} (k : B ⟶ A),
      ⨆ U : A.affineOpens, k ⁻¹ᵁ U.1 = ⊤ := by
    intro A B k
    rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
  have noeth : ∀ {A B : Scheme.{u}} (k : B ⟶ A) [IsClosedImmersion k] [IsNoetherian A],
      IsNoetherian B := by
    intro A B k _ _
    have : IsLocallyNoetherian B := by
      refine isLocallyNoetherian_of_affine_cover
        (S := fun U : A.affineOpens => ⟨k ⁻¹ᵁ U.1, U.2.preimage k⟩) (hcover k) ?_
      intro U
      have : IsNoetherianRing Γ(A, U.1) := IsLocallyNoetherian.component_noetherian U
      exact isNoetherianRing_of_surjective _ _ (k.app U.1).hom
        (k.app_surjective U.1 U.2)
    have : CompactSpace B := k.isClosedEmbedding.compactSpace
    exact {}
  have key : ∀ {A B C : Scheme.{u}} (k : B ⟶ A) (j : C ⟶ B) [IsClosedImmersion k]
      [IsClosedImmersion j] (m : ℕ), (j ≫ k).ker ^ m ≤ k.ker → j.ker ^ m = 0 := by
    intro A B C k j _ _ m hm
    refine le_bot_iff.mp (Scheme.IdealSheafData.le_of_iSup_eq_top
      (fun U : A.affineOpens => (⟨k ⁻¹ᵁ U.1, U.2.preimage k⟩ : B.affineOpens))
      (hcover k) fun U => ?_)
    have hsurj : Function.Surjective (k.app U.1).hom := k.app_surjective U.1 U.2
    have hker : j.ker.ideal ⟨k ⁻¹ᵁ U.1, U.2.preimage k⟩ =
        ((j ≫ k).ker.ideal U).map (k.app U.1).hom := by
      have hcomp : ((j ≫ k).app U.1).hom =
          (j.app (k ⁻¹ᵁ U.1)).hom.comp (k.app U.1).hom := by
        rw [Scheme.Hom.comp_app]
        rfl
      have hy : ∀ y, ((j ≫ k).app U.1).hom y =
          (j.app (k ⁻¹ᵁ U.1)).hom ((k.app U.1).hom y) := fun y => DFunLike.congr_fun hcomp y
      rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply]
      apply le_antisymm
      · intro x hx
        obtain ⟨y, rfl⟩ := hsurj x
        exact Ideal.mem_map_of_mem _ (by rw [RingHom.mem_ker, hy]; exact hx)
      · refine Ideal.map_le_iff_le_comap.mpr fun y hy' => ?_
        rw [RingHom.mem_ker, hy] at hy'
        exact hy'
    have hkU : ((k.ker.ideal U).map (k.app U.1).hom) = ⊥ := by
      rw [Scheme.Hom.ker_apply]
      exact (Ideal.map_le_iff_le_comap.mpr fun x hx => by simpa using hx).antisymm bot_le
    change (j.ker.ideal ⟨k ⁻¹ᵁ U.1, U.2.preimage k⟩) ^ m ≤ ⊥
    rw [hker, ← Ideal.map_pow, ← hkU]
    exact Ideal.map_mono (hm U)
  obtain ⟨n, hn, hI⟩ := hnil
  obtain ⟨n, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction n generalizing X Z with
  | zero =>
    have h0 : i.ker = 0 := by simpa using hI
    exact square_zero_dim_one_picard_lifting i hi hdim (by rw [h0]; exact zero_pow two_ne_zero)
  | succ n ih =>
    intro M hM
    have := hi
    let J : X.IdealSheafData := i.ker ^ (n + 1)
    let k : J.subscheme ⟶ X := J.subschemeι
    have hkker : k.ker = J := J.ker_subschemeι
    have hle : k.ker ≤ i.ker := by
      rw [hkker]
      intro U
      simpa [J] using Ideal.pow_le_self (I := i.ker.ideal U) (Nat.succ_ne_zero n)
    let j : Z ⟶ J.subscheme := IsClosedImmersion.lift k i hle
    have hfac : j ≫ k = i := IsClosedImmersion.lift_fac k i hle
    have : IsClosedImmersion j := by
      have : IsClosedImmersion (j ≫ k) := hfac ▸ hi
      exact IsClosedImmersion.of_comp_isClosedImmersion j k
    have : IsNoetherian J.subscheme := noeth k
    have hdimY : topologicalKrullDim J.subscheme ≤ 1 :=
      k.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans hdim
    have hjn : j.ker ^ (n + 1) = 0 :=
      key k j (n + 1) (by rw [hfac, hkker])
    obtain ⟨L', hL', ⟨eL'⟩⟩ := ih j inferInstance hdimY hjn M hM
    have hsq : k.ker ^ 2 = 0 := by
      rw [hkker, ← pow_mul, show (n + 1) * 2 = (n + 1 + 1) + n by ring, pow_add, hI, zero_mul]
    obtain ⟨L, hL, ⟨eL⟩⟩ :=
      square_zero_dim_one_picard_lifting k inferInstance hdim hsq L' hL'
    refine ⟨L, hL, ⟨?_⟩⟩
    exact ((Scheme.Modules.pullbackCongr hfac).symm.app L).trans
      (((Scheme.Modules.pullbackComp j k).symm.app L).trans
        (((Scheme.Modules.pullback j).mapIso eL).trans eL'))

end HodgeAtoms
