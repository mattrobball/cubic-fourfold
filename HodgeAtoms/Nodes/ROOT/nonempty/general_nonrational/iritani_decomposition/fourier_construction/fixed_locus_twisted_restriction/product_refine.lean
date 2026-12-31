module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_presented
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_cover
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- Refine an amplitude presentation to affine étale charts covering all points. -/
theorem bigJFixed_product_refine {Q : StackInGroupoids.{0}} (hq : IsDeligneMumford Q)
    {A : D[Q]} (hA : PerfectAmplitudeComplex Q hq A) :
    ∃ (ι : Type) (V : ι → Scheme.{0}) (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) Q),
      (∀ i, IsAffine (V i)) ∧ (∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i)) ∧
      (∀ x : StackPoints Q, ∃ i, ∃ y : V i, StackPoints.ofScheme (v i) y = x) ∧
      ∀ i, HasLocalPresentation hq A (v i) := by
  obtain ⟨ι,U,u,et,cov,pres⟩ := hA
  let I := Σ i : ι, (U i).affineCover.I₀
  let V (k : I) := (U k.1).affineCover.X k.2
  let r (k : I) : V k ⟶ U k.1 := (U k.1).affineCover.f k.2
  let v (k : I) := (schemeStackMap (r k)).vcomp (u k.1)
  have he (k : I) : IsRepresentableWith (HoldsViaSome @Etale) (v k) := by
    unfold v
    rw [schemeStackMap_def]
    exact isRepresentableWith_etale_ofPresheafHom_vcomp (r k) (u k.1) (et k.1)
  refine ⟨I,V,v,fun k => by unfold V; infer_instance,he,?_,?_⟩
  · intro x
    obtain ⟨i,y,hy⟩ := stackPoints_cover_of_schemePoint_cover U u cov x
    obtain ⟨j,z,hz⟩ := (U i).affineCover.exists_eq y
    refine ⟨⟨i,j⟩,z,?_⟩
    exact (ofScheme_schemeStackMap_comp ((U i).affineCover.f j) (u i) z).trans
      (by rw [hz,hy])
  · intro k
    obtain ⟨hu,inst,P,hz,hf,⟨e⟩⟩ := pres k.1
    let : HasDerivedCategory.{1} (DifferentialStackModules (schemeStack (U k.1))) := inst
    have hw := schemeStack_isDeligneMumford (V k)
    obtain ⟨hz',hf',⟨i,hi⟩⟩ := localPresentation_restriction hq A (u k.1) (et k.1)
      hu P hz hf e.symm (v k) (he k) hw (r k) (Iso.refl _)
    exact ⟨hw,smallEtaleHasDerivedCategory _,_,hz',hf',⟨i.symm⟩⟩
end HodgeAtoms.Stack
