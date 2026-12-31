module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_target
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.smooth_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_transitivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
/-- For arbitrary presentations on a DM stack over a smooth scheme base,
the fibre term in the change-of-base triangle is the pullback of the
ordinary differential sheaf in degree zero. -/
theorem verticalSmoothModuliTriangle
    {X : StackInGroupoids.{0}} {B S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hB : IsDeligneMumford (schemeStack B))
    (hS : IsDeligneMumford (schemeStack S))
    (g : StackInGroupoids.Hom X (schemeStack B))
    (b : B ⟶ S) [Smooth b]
    (f : StackInGroupoids.Hom X (schemeStack S))
    (H : RelativeDmCotangentPresentation f) (D : RelativeDmCotangentPresentation g) :
    let h : StackInGroupoids.Hom (schemeStack B) (schemeStack S) := ofPresheafHom (yoneda.map b)
    let φ := inducedEtaleRingedToposMorphism h hS hB
    let L := (DerivedCategory.singleFunctor _ 0).obj (sheafDifferentialPair φ.structureMap).1
    ∀ (e : 𝟙 X.toSchPseudofunctor ≫ f ≅ g ≫ h),
    let q := (dmDerivedPullbackIdentityIso X hX).inv.app
        (H.cotangentObject hX hS.isAlgebraicStack) ≫
      (RelativeDmCotangentDescent hX hX hS.isAlgebraicStack hB.isAlgebraicStack
        f g (𝟙 _) h e H D).val
    ∃ (a : (dmStackDerivedPullback g hB hX).obj L ⟶ H.cotangentObject hX hS.isAlgebraicStack)
      (w : D.cotangentObject hX hB.isAlgebraicStack ⟶
        ((dmStackDerivedPullback g hB hX).obj L)⟦(1 : ℤ)⟧),
      Triangle.mk a q w ∈ distTriang _ := by
  intro h φ L e
  let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := g) hX hB.isAlgebraicStack
    (schemeStackSmoothAtlas B)
  have hf : f = g.vcomp h := hom_schemeStack_eq_of_iso
    ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) f).symm ≪≫ e)
  subst f
  have he : e = Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp h) := by
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro c
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact HodgeAtoms.schemeStack_hom_subsingleton (S := S) c _ _
  subst e
  obtain ⟨A, hs, ⟨t⟩⟩ := bigJFixed_evaluation_transitivity hX hB.isAlgebraicStack
    hS.isAlgebraicStack g h (schemeStackSmoothAtlas B)
  have hb : P.base = schemeStackSmoothAtlas B :=
    RelativeDmCotangentPresentation.ofSmoothAtlas_base (f := g) hX hB.isAlgebraicStack _
  have proj := smoothPullbackToCotangentPullback_isIso hX hB.isAlgebraicStack
    hS.isAlgebraicStack P A t.chartComparison t.atlasLift
  let α := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ.structureMap).choose
  have hα : IsIso α := (smoothEtaleCotangentComparison b hB hS).1
  obtain ⟨a, w, tr⟩ := verticalTargetCotangentTriangle hX hB hS g h P A H hb hs t proj (asIso α).symm
  let i := dmCotangentIdentitySquareIso hX hB.isAlgebraicStack g P D
  refine ⟨a, i.inv ≫ w, isomorphic_distinguished _ tr _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) i.symm ?_ ?_ ?_)⟩
  · simp
  · have aux {J K M N : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))}
        (f : J ⟶ K) (r : K ⟶ M) (s : K ⟶ N) (j : M ≅ N)
        (hs : r ≫ j.hom = s) : (f ≫ s) ≫ j.inv = 𝟙 J ≫ f ≫ r := by
      rw [← hs, Category.assoc, Category.assoc, j.hom_inv_id, Category.comp_id, Category.id_comp]
    let e := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp h)
    exact aux ((dmDerivedPullbackIdentityIso X hX).inv.app (H.cotangentObject hX hS.isAlgebraicStack))
      _ _ i (relativeDmCotangentDescent_comp_identitySquareIso hX hX hS.isAlgebraicStack
        hB.isAlgebraicStack (g.vcomp h) g (𝟙 _) h e H P D)
  · simp

end HodgeAtoms.Stack
