module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_ideal
import TauCeti.AlgebraicGeometry.Sites.BigZariski
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import Mathlib.AlgebraicGeometry.PullbackCarrier

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry TauCeti.NodeAlgebra
open Scheme.IdealSheafData
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Pull a singular section back to an affine chart. On an affine
étale neighbourhood of the prescribed base point, its lift kills
the coordinates as elements of the ring, not only on residue fields. -/
theorem bigJFixed_section_residue {A L B : Type} [CommRing A] [CommRing L] [CommRing B]
    [Algebra A L] [Algebra.Etale A L] (a : L)
    {C : Scheme.{0}} [C.Over (Spec (.of A))] [PrestableFamily (C ↘ Spec (.of A))]
    (s : Spec (.of A) ⟶ (C.singularLocus A).subscheme)
    (hs : s ≫ (C.singularLocus A).subschemeι ≫ (C ↘ Spec (.of A)) = 𝟙 _)
    (g : Spec (.of B) ⟶ C) [Etale g] (φ : NodeAlgebra L a →+* B)
    [Etale (Spec.map (CommRingCat.ofHom φ))]
    (h : g ≫ (C ↘ Spec (.of A)) =
      Spec.map (CommRingCat.ofHom φ) ≫ Spec.algebraMap L (NodeAlgebra L a) ≫ Spec.algebraMap A L)
    (y : Spec (.of A)) (hy : (s ≫ (C.singularLocus A).subschemeι) y ∈ Set.range g) :
    ∃ (R : Type) (_ : CommRing R) (ρ : B →+* R),
      let v := Spec.map (CommRingCat.ofHom ρ)
      let u := v ≫ Spec.map (CommRingCat.ofHom φ) ≫ Spec.algebraMap L (NodeAlgebra L a)
      Etale u ∧ Etale (u ≫ Spec.algebraMap A L) ∧ y ∈ Set.range (u ≫ Spec.algebraMap A L) ∧
      v ≫ g = (u ≫ Spec.algebraMap A L) ≫ s ≫ (C.singularLocus A).subschemeι ∧
      ∀ i, ρ (φ (coord a i)) = 0 := by
  let σ := s ≫ (C.singularLocus A).subschemeι
  obtain ⟨x,hx⟩ := hy
  obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := σ) x y hx
  let D := pullback g σ
  obtain ⟨i,t,ht⟩ := D.affineCover.exists_eq z
  obtain ⟨R,hR⟩ := D.exists_spec_affineCover_X i
  let k := (eqToIso hR).inv ≫ D.affineCover.f i
  have : IsOpenImmersion k := by unfold k; infer_instance
  let d := k ≫ pullback.snd g σ
  obtain ⟨r,hr⟩ := Spec.map_surjective (k ≫ pullback.fst g σ)
  refine ⟨R,_,r.hom,?_⟩
  intro v u
  have vk : v = k ≫ pullback.fst g σ := hr
  have vg : v ≫ g = d ≫ σ := by
    unfold d
    rw [vk,Category.assoc k,pullback.condition,Category.assoc k]
  have ud : u ≫ Spec.algebraMap A L = d := by
    have sec : σ ≫ (C ↘ Spec (.of A)) = 𝟙 _ := (Category.assoc _ _ _).trans hs
    unfold u
    rw [Category.assoc,Category.assoc,← h,← Category.assoc,vg,Category.assoc,sec,Category.comp_id]
  have et : Etale (u ≫ Spec.algebraMap A L) := by rw [ud]; unfold d; infer_instance
  refine ⟨Etale.of_comp u (Spec.algebraMap A L),et,?_,by rw [ud]; exact vg,?_⟩
  · rw [ud]
    refine ⟨(eqToIso hR).hom t,?_⟩
    have kt : k ((eqToIso hR).hom t) = z := by
      have e : (eqToIso hR).hom ≫ k = D.affineCover.f i := Iso.hom_inv_id_assoc _ _
      exact (congrArg (fun m : D.affineCover.X i ⟶ D => m t) e).trans ht
    exact (congrArg (fun u => pullback.snd g σ u) kt).trans hz
  · have le : (C.singularLocus A).comap g ≤ v.ker := by
      apply le_map_iff_comap_le.mp
      rw [map_ker,vg]
      exact (ker_subschemeι _).symm.le.trans ((Scheme.Hom.le_ker_comp s _).trans
        (Scheme.Hom.le_ker_comp d σ))
    rw [bigJFixed_chart_ideal a g φ h,ofIdealTop_le_ker_iff,Ideal.map_le_iff_le_comap,
      RingHom.comap_ker,← CommRingCat.hom_comp] at le
    change _ ≤ RingHom.ker (((Scheme.ΓSpecIso (.of B)).inv ≫ (Spec.map r).appTop).hom) at le
    rw [← Scheme.ΓSpecIso_inv_naturality,CommRingCat.hom_comp] at le
    intro l
    have mem : φ (coord a l) ∈ Ideal.span {φ (coord a 0)} ⊔ Ideal.span {φ (coord a 1)} := by
      rw [← Ideal.span_insert]
      apply Ideal.subset_span
      fin_cases l <;> simp
    have zero := RingHom.mem_ker.mp (le mem)
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).injective
    exact zero.trans (map_zero _).symm

end HodgeAtoms
