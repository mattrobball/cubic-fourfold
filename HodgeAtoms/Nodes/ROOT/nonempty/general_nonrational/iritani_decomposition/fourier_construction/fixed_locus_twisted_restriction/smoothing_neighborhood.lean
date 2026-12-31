module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_unramified
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.LocalStructure

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
local notation "Ground" => Spec (CommRingCat.of ℂ)

/-- Around each node of the ambient chart the projection factors as
a closed immersion into an affine étale neighborhood of the base. -/
theorem bigJFixed_smoothing_neighborhood {C M : StackOver Ground} {π : StackOver.Hom C M}
    (A : GWSmoothingAmbient π) (x : A.locus) :
    ∃ (X Y : Scheme.{0}) (a : X ⟶ A.locus) (b : Y ⟶ A.chart.base) (i : X ⟶ Y),
      IsAffine X ∧ IsAffine Y ∧ IsOpenImmersion a ∧ Etale b ∧
      AlgebraicGeometry.IsClosedImmersion i ∧ i ≫ b = a ≫ A.inclusion ≫ A.chart.family ∧
      x ∈ Set.range a := by
  obtain ⟨_,⟨W,hW,rfl⟩,hx,_⟩ := A.chart.base.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (A.chart.family (A.inclusion x))) isOpen_univ
  let V := A.chart.family ⁻¹ᵁ W
  let U := A.inclusion ⁻¹ᵁ V
  let r := A.inclusion ∣_ V
  let s := A.chart.family ∣_ W
  let g := r ≫ s ≫ hW.isoSpec.hom
  have : Unramified g := bigJFixed_smoothing_unramified A ⟨W,hW⟩
  obtain ⟨E,_,_,_,X,a,i,y,ha,hi,he,hy⟩ :=
    Scheme.Hom.exists_isClosedImmersion_etale_of_unramified g (⟨x,hx⟩ : U)
  let k := Spec.algebraMap Γ(A.chart.base,W) E
  have : Etale k := by
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  refine ⟨X,_,a ≫ U.ι,k ≫ hW.isoSpec.inv ≫ Scheme.Opens.ι W,i,isAffine_of_isAffineHom i,
    inferInstance,inferInstance,inferInstance,hi,?_,y,?_⟩
  · rw [← Category.assoc, show i ≫ k = a ≫ g from he]
    simp only [g, s, r, U, V, Category.assoc, Iso.hom_inv_id_assoc,
      morphismRestrict_ι, morphismRestrict_ι_assoc]
  · change U.ι (a y) = x
    rw [hy]
    rfl

end HodgeAtoms.Stack
