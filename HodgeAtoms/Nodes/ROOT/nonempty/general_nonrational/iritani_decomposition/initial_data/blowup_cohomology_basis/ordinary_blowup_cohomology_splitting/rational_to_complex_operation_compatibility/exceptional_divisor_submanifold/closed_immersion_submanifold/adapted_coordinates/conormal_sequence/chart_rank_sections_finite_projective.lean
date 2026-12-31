module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Topology.PureDimension
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.chart_exactness
import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

@[expose] public section

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "chart_rank_sections_finite_projective"]
theorem chart_rank_sections_finite_projective
    (W Y : Scheme.{0})
    (pY : Y ⟶ Spec (CommRingCat.of ℂ))
    (pW : W ⟶ Spec (CommRingCat.of ℂ))
    (i : W ⟶ Y)
    (hcomp : i ≫ pY = pW)
    [Smooth pY] [Smooth pW]
    [QuasiCompact pY] [LocallyOfFiniteType pY]
    [QuasiCompact pW] [LocallyOfFiniteType pW]
    [IsClosedImmersion i]
    (n c : ℕ)
    (hY : TauCeti.IsPureDimensional (n + c) Y)
    (hW : TauCeti.IsPureDimensional n W)
    (j : Y.affineOpens) :
    Module.Finite Γ(W, i ⁻¹ᵁ (j : Y.Opens))
      Γ(i.conormal.obj, i ⁻¹ᵁ (j : Y.Opens)) ∧
    Module.Projective Γ(W, i ⁻¹ᵁ (j : Y.Opens))
      Γ(i.conormal.obj, i ⁻¹ᵁ (j : Y.Opens)) := by
  letI : Y.Over (Spec (CommRingCat.of ℂ)) := ⟨pY⟩
  letI : W.Over (Spec (CommRingCat.of ℂ)) := ⟨pW⟩
  letI : Smooth (Y ↘ Spec (CommRingCat.of ℂ)) := by
    change Smooth pY
    infer_instance
  letI : Smooth (W ↘ Spec (CommRingCat.of ℂ)) := by
    change Smooth pW
    infer_instance
  let ΩY : Y.Modules := Y.relativeDifferentials ℂ
  let ΩW : W.Modules := W.relativeDifferentials ℂ
  let F : W.Modules := (Scheme.Modules.pullback i).obj ΩY
  have hΩY : Scheme.Modules.isFiniteLocallyFree Y ΩY :=
    TauCeti.AlgebraicGeometry.isFiniteLocallyFree_relativeDifferentials ℂ Y
  have hΩW : Scheme.Modules.isFiniteLocallyFree W ΩW :=
    TauCeti.AlgebraicGeometry.isFiniteLocallyFree_relativeDifferentials ℂ W
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Y := ⟨ΩY, hΩY⟩
  have hF : Scheme.Modules.isFiniteLocallyFree W F := by
    simpa only [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj] using
      ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback i).obj E).property
  let V : W.Opens := i ⁻¹ᵁ (j : Y.Opens)
  have hV : IsAffineOpen V := by
    dsimp [V]
    exact j.property.preimage i
  have hN :=
    (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen F).mp hF V hV
  have hP :=
    (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen ΩW).mp hΩW V hV
  have hseq := HodgeAtoms.conormal_sequence_chart_exactness W Y pY pW i hcomp j
  let R := Γ(W, V)
  let M := Γ(i.conormal.obj, V)
  let N := Γ(F, V)
  let P := Γ(ΩW, V)
  let f₀ := conormalToPullbackDifferentialsMap W Y pY i
  let f : M →ₗ[R] N :=
    { toFun := fun x ↦ (f₀.app V).hom x
      map_add' := (f₀.app V).hom.map_add
      map_smul' := by
        intro a x
        exact Scheme.Modules.Hom.app_smul f₀ a x }
  let g₀ := (letI : W.Over (Spec (CommRingCat.of ℂ)) := ⟨pW⟩;
    letI : Y.Over (Spec (CommRingCat.of ℂ)) := ⟨pY⟩;
    letI : i.IsOver (Spec (CommRingCat.of ℂ)) := ⟨hcomp⟩;
    TauCeti.AlgebraicGeometry.cotangentMap ℂ i)
  let g : N →ₗ[R] P :=
    { toFun := fun x ↦ (g₀.app V).hom x
      map_add' := (g₀.app V).hom.map_add
      map_smul' := by
        intro a x
        exact Scheme.Modules.Hom.app_smul g₀ a x }
  have hrange : LinearMap.ker g = LinearMap.range f :=
    (LinearMap.exact_iff).mp hseq.2.1
  letI : Module.Finite R N := hN.1
  letI : Module.Projective R N := hN.2
  letI : Module.Projective R P := hP.2
  have hgSurj : Function.Surjective g := hseq.2.2
  obtain ⟨s, hs⟩ := g.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hgSurj)
  let K : Submodule R N := LinearMap.ker g
  let q : N →ₗ[R] N := LinearMap.id - s.comp g
  let r : N →ₗ[R] K := q.codRestrict K (by
    intro x
    change g (q x) = 0
    simp only [q, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
    rw [show g (s (g x)) = g x by
      simpa using DFunLike.congr_fun hs (g x)]
    exact sub_self _)
  have hr : r.comp K.subtype = LinearMap.id := by
    ext x
    change q (K.subtype x) = K.subtype x
    simp [q, LinearMap.sub_apply, LinearMap.comp_apply]
  have hKfinite : Module.Finite R K := by
    apply Module.Finite.of_surjective r
    intro x
    refine ⟨K.subtype x, ?_⟩
    simpa using DFunLike.congr_fun hr x
  have hKprojective : Module.Projective R K :=
    Module.Projective.of_split K.subtype r hr
  have hf : Function.Injective f := hseq.1
  have hfToK : ∀ x : M, f x ∈ K := by
    intro x
    change f x ∈ LinearMap.ker g
    rw [hrange]
    exact LinearMap.mem_range_self f x
  let fK : M →ₗ[R] K := f.codRestrict K hfToK
  have hfK : Function.Bijective fK := by
    constructor
    · intro x y h
      apply hf
      exact congrArg K.subtype h
    · intro x
      have hx : K.subtype x ∈ LinearMap.range f := by
        rw [← hrange]
        exact x.2
      obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx
      refine ⟨y, ?_⟩
      apply Subtype.ext
      exact hy
  let e := LinearEquiv.ofBijective
    fK hfK
  have hMfinite : Module.Finite R M := by
    letI : Module.Finite R K := hKfinite
    exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have hMprojective : Module.Projective R M := by
    letI : Module.Projective R K := hKprojective
    apply Module.Projective.of_split e.toLinearMap e.symm.toLinearMap
    simp
  constructor
  · exact hMfinite
  · exact hMprojective

end HodgeAtoms
