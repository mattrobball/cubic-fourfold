module
public import TauCeti.RingTheory.Node.Branches
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.retraction_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.rigid_chart_represents.module_pullback_transport
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry TauCeti.NodeAlgebra
open Scheme.IdealSheafData
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A lift of a singular section to the origin of a split node chart
can be made the full preimage of the section by principal shrinking. -/
theorem bigJFixed_retraction_chart {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra.Etale A R] [IsNoetherianRing B]
    [Algebra (NodeAlgebra R 0) B] [Algebra.Etale (NodeAlgebra R 0) B]
    [Algebra R B] [IsScalarTower R (NodeAlgebra R 0) B]
    {C : Scheme.{0}} [C.Over (Spec (.of A))] [PrestableFamily (C ↘ Spec (.of A))]
    (s : Spec (.of A) ⟶ (C.singularLocus A).subscheme)
    (hs : s ≫ (C.singularLocus A).subschemeι ≫ (C ↘ Spec (.of A)) = 𝟙 _)
    (f : Spec (.of B) ⟶ C) [Etale f]
    (eq : f ≫ (C ↘ Spec (.of A)) =
      Spec.algebraMap (NodeAlgebra R 0) B ≫ Spec.algebraMap R (NodeAlgebra R 0) ≫ Spec.algebraMap A R)
    (τ : B →ₐ[R] R) (hτ : τ.comp (IsScalarTower.toAlgHom R (NodeAlgebra R 0) B) = origin R)
    (hf : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ f =
      Spec.algebraMap A R ≫ s ≫ (C.singularLocus A).subschemeι)
    (y : Spec (.of A)) (hy : y ∈ Set.range (Spec.algebraMap A R)) :
    bigJFixedSectionChart (C ↘ Spec (.of A)) (s ≫ (C.singularLocus A).subschemeι) y := by
  obtain ⟨r,_,ρ,hr,hk⟩ := bigJFixed_retraction_kernel τ hτ
  let L := Localization.Away r
  let k := Spec.algebraMap B L
  let a := Spec.algebraMap A R
  let σ := s ≫ (C.singularLocus A).subschemeι
  let t := Spec.map (CommRingCat.ofHom ρ.toRingHom)
  have st : σ ≫ (C ↘ Spec (.of A)) = 𝟙 _ := (Category.assoc _ _ _).trans hs
  have : IsClosedImmersion σ := σ.isClosedImmersion_of_comp_eq_id st
  have : IsClosedImmersion t := IsClosedImmersion.spec_of_surjective _
    (show Function.Surjective ρ.toRingHom from fun z => ⟨algebraMap R L z,ρ.commutes z⟩)
  have hk' : RingHom.ker ρ.toRingHom =
      Ideal.span {algebraMap (NodeAlgebra R 0) L (coord 0 0)} ⊔
      Ideal.span {algebraMap (NodeAlgebra R 0) L (coord 0 1)} := by
    rw [IsScalarTower.algebraMap_apply (NodeAlgebra R 0) B L,
      IsScalarTower.algebraMap_apply (NodeAlgebra R 0) B L]
    exact hk
  have commute : t ≫ k ≫ f = a ≫ σ := by
    have tk : t ≫ k = Spec.map (CommRingCat.ofHom τ.toRingHom) := by
      unfold t k Spec.algebraMap
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext hr)
    rw [← Category.assoc,tk]
    exact hf
  have eq' : (k ≫ f) ≫ (C ↘ Spec (.of A)) =
      Spec.algebraMap (NodeAlgebra R 0) L ≫ Spec.algebraMap R (NodeAlgebra R 0) ≫ a := by
    rw [Category.assoc,eq,Spec.algebraMap_comp_algebraMap_assoc]
  have sing : (C.singularLocus A).comap (k ≫ f) = t.ker := by
    rw [bigJFixed_chart_ideal (R := A) (0 : R) (k ≫ f) (algebraMap (NodeAlgebra R 0) L) eq']
    unfold t
    rw [Stacks.AlgebraicGeometry.Scheme.ker_SpecMap,CommRingCat.hom_ofHom,hk']
  have matchKer : t.ker = σ.ker.comap (k ≫ f) := by
    apply le_antisymm
    · rw [← sing]
      apply comap_mono
      exact (ker_subschemeι _).symm.le.trans (Scheme.Hom.le_ker_comp s _)
    · apply le_map_iff_comap_le.mp
      rw [map_ker,commute]
      exact Scheme.Hom.le_ker_comp _ _
  obtain ⟨u,pu⟩ := Stack.exists_isPullback_of_ker_eq_comap t (k ≫ f) σ matchKer
  have ua : u = a := (cancel_mono σ).mp (pu.w.symm.trans commute)
  subst u
  exact .mk R L inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance ρ a (k ≫ f) inferInstance inferInstance hy eq' pu.flip hk'

end HodgeAtoms
