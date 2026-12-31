module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_target
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.smooth_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_transitivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
/-- For the projection of an associated target over a smooth scheme base,
the fibre term in the change-of-base triangle is the pullback of the
ordinary differential sheaf in degree zero. -/
theorem verticalSmoothTargetTriangle
    {V B S : Scheme.{0}}
    (hX : IsDeligneMumford (schemeStack V)) (hB : IsDeligneMumford (schemeStack B))
    (hS : IsDeligneMumford (schemeStack S))
    (g : StackInGroupoids.Hom (schemeStack V) (schemeStack B))
    (b : B ⟶ S) [Smooth b]
    (f : StackInGroupoids.Hom (schemeStack V) (schemeStack S))
    (H : RelativeDmCotangentPresentation f) :
    let h : StackInGroupoids.Hom (schemeStack B) (schemeStack S) := ofPresheafHom (yoneda.map b)
    let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := g) hX hB.isAlgebraicStack
      (schemeStackSmoothAtlas B)
    let φ := inducedEtaleRingedToposMorphism h hS hB
    let L := (DerivedCategory.singleFunctor _ 0).obj (sheafDifferentialPair φ.structureMap).1
    ∀ (e : 𝟙 (schemeStack V).toSchPseudofunctor ≫ f ≅ g ≫ h),
    let q := (dmDerivedPullbackIdentityIso (schemeStack V) hX).inv.app
        (H.cotangentObject hX hS.isAlgebraicStack) ≫
      (RelativeDmCotangentDescent hX hX hS.isAlgebraicStack hB.isAlgebraicStack
        f g (𝟙 _) h e H P).val
    ∃ (a : (dmStackDerivedPullback g hB hX).obj L ⟶ H.cotangentObject hX hS.isAlgebraicStack)
      (w : P.cotangentObject hX hB.isAlgebraicStack ⟶
        ((dmStackDerivedPullback g hB hX).obj L)⟦(1 : ℤ)⟧),
      Triangle.mk a q w ∈ distTriang _ := by
  intro h P φ L e
  have hf : f = g.vcomp h := hom_schemeStack_eq_of_iso
    ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) f).symm ≪≫ e)
  subst f
  have he : e = Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp h) := by
    apply Iso.ext
    exact (subsingleton_strongTrans_hom_schemeStack _ _).elim _ _
  subst e
  obtain ⟨A, hs, ⟨t⟩⟩ := bigJFixed_evaluation_transitivity hX hB.isAlgebraicStack
    hS.isAlgebraicStack g h (schemeStackSmoothAtlas B)
  have hb : P.base = schemeStackSmoothAtlas B :=
    RelativeDmCotangentPresentation.ofSmoothAtlas_base (f := g) hX hB.isAlgebraicStack _
  have proj := smoothPullbackToCotangentPullback_isIso hX hB.isAlgebraicStack
    hS.isAlgebraicStack P A t.chartComparison t.atlasLift
  let α := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ.structureMap).choose
  have hα : IsIso α := (smoothEtaleCotangentComparison b hB hS).1
  exact verticalTargetCotangentTriangle hX hB hS g h P A H hb hs t proj (asIso α).symm

end HodgeAtoms.Stack
