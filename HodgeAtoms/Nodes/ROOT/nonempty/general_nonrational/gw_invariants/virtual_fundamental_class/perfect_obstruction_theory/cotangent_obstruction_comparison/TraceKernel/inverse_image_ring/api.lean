module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.geometric_morphism_to_topos
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.site_cotangent_acyclicity_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_inverse
public section
open CategoryTheory CategoryTheory.Sheaf
namespace HodgeAtoms.Stack
universe u

/-- The Stacks inverse-image ring map is isomorphic as an arrow to the
inverse-image ring map of the given geometric morphism. -/
theorem traceKernel_inverse_image_ring
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (p : GeometricMorphism J K) {A B : Sheaf J CommRingCat.{u}} (ψ : A ⟶ B) :
    ∃ (f : Stacks.MorphismOfTopoi (Sheaf K (Type u)) (Sheaf J (Type u)))
      (a : (ringedInverseImage p).obj A ≅ f.inverseImageRing.obj A)
      (c : (ringedInverseImage p).obj B ≅ f.inverseImageRing.obj B),
      (ringedInverseImage p).map ψ ≫ c.hom = a.hom ≫ f.inverseImageRing.map ψ := by
  let : (𝟭 D).IsCoverDense K := ⟨fun U => K.superset_covering
    (fun V f _ => ⟨⟨V,𝟙 V,f,Category.id_comp f⟩⟩) (K.top_mem U)⟩
  let : (𝟭 D).IsDenseSubsite K K :=
    { functorPushforward_mem_iff := by intro X S; rw [Sieve.functorPushforward_id]; exact Iff.rfl }
  obtain ⟨t,_,⟨e⟩⟩ := denseRestriction_inverseImageRing p K (𝟭 D)
  exact ⟨t,e.app A,e.app B,e.hom.naturality ψ⟩

end HodgeAtoms.Stack
