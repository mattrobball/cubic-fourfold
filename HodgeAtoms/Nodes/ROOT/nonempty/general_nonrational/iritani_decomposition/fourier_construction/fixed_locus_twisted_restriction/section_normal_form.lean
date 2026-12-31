module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.retraction_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_residue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_retraction
import TauCeti.AlgebraicGeometry.Curves.Node.LocalNormalForm
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Smooth

public section
open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Every section of the relative singular scheme of a prestable
family over an affine Noetherian base has an unoriented split chart
at every base point, with both coordinates generating its ideal. -/
theorem bigJFixed_section_normal_form {A : Type} [CommRing A] [IsNoetherianRing A]
    {C : Scheme.{0}} [C.Over (Spec (.of A))] [PrestableFamily (C ↘ Spec (.of A))]
    (s : Spec (.of A) ⟶ (C.singularLocus A).subscheme)
    (hs : s ≫ (C.singularLocus A).subschemeι ≫ (C ↘ Spec (.of A)) = 𝟙 _)
    (y : Spec (.of A)) :
    bigJFixedSectionChart (C ↘ Spec (.of A)) (s ≫ (C.singularLocus A).subschemeι) y := by
  let σ := s ≫ (C.singularLocus A).subschemeι
  have sing : σ y ∉ (C ↘ Spec (.of A)).smoothLocus := by
    apply (C.mem_support_singularLocus_iff_notMem_smoothLocus (R := A) _).mp
    change σ y ∈ ((C.singularLocus A).support : Set C)
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨s y,rfl⟩
  obtain ⟨L,_,_,_,B,_,a,g,ψ,z,hg,hψ,gz,h,_,_⟩ :=
    C.exists_etale_nodeAlgebra_of_notMem_smoothLocus (R := A)
      PrestableFamily.atWorstNodalOfRelativeDimensionOne sing
  obtain ⟨φ,rfl⟩ := Spec.map_surjective ψ
  obtain ⟨R,_,ρ,hu,he,hit,eq,zero⟩ :=
    bigJFixed_section_residue a s hs g φ.hom h y ⟨z,gz⟩
  let u := Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map φ ≫ Spec.algebraMap L (NodeAlgebra L a)
  obtain ⟨c,hc⟩ := Spec.map_surjective (u ≫ Spec.algebraMap A L)
  let : Algebra A R := c.hom.toAlgebra
  have ac : Spec.algebraMap A R = u ≫ Spec.algebraMap A L := hc
  have ec : Etale (Spec.map c) := by rw [hc]; exact he
  have : Algebra.Etale A R :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp ec)
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing A R
  have : Etale u := hu
  obtain ⟨T,_,_,_,_,_,_,τ,k,hk,ht,kt,comm⟩ :=
    bigJFixed_split_retraction a φ.hom ρ zero u rfl
  refine bigJFixed_retraction_chart (R := R) s hs (k ≫ g) ?_ τ ht ?_ y ?_
  · rw [Category.assoc,h,ac]
    have ee := congrArg (fun m => m ≫ Spec.algebraMap A L) comm
    simp only [Category.assoc] at ee
    exact ee
  · rw [← Category.assoc,kt,ac]
    exact eq
  · rw [ac]
    exact hit

end HodgeAtoms
