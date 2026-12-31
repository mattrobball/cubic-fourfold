module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model_public.NormalSheafChartChange
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory AlgebraicGeometry Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false in
/-- Refining the target ambient presentation changes the intrinsic comparison into the
explicit cotangent map of any lift to the refinement. -/
theorem chartAmbientRefinement {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (mc : ∀ {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y),
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from schemeStackMap (f ≫ g)) ≅ schemeStackMap f ≫ schemeStackMap g)
    (u v : RelativeConeEmbeddingChart p) (k : NormalSheafChartChange p mc v u)
    (A : RelativeDmCotangentPresentation u.toTarget)
    (C : RelativeDmCotangentPresentation v.toTarget)
    (C' : RelativeDmCotangentPresentation v.toTarget)
    (hX : IsDeligneMumford (schemeStack u.P)) (hY : IsDeligneMumford (schemeStack v.P))
    (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack u.P).toSchPseudofunctor)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack v.P).toSchPseudofunctor)))] :
    let b := 𝟙 S.toSchPseudofunctor
    let m {Y Z : Scheme.{0}} (f : Y ⟶ Z) :
        (schemeStack Y).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor := schemeStackMap f
    let a := k.ambient
    let eg := a.overTarget ≪≫ (Bicategory.rightUnitor (a := (schemeStack v.P).toSchPseudofunctor)
      (b := S.toSchPseudofunctor) v.toTarget).symm
      ∀ (G : RelativeDmCotangentPresentationMap A C' (m a.ambientMap) b eg),
    (RelativeDmCotangentDescent hX hY hS hS u.toTarget v.toTarget (m a.ambientMap) b eg A C).val ≫
      (dmCotangentIdentitySquareIso hY hS v.toTarget C C').hom =
        G.cotangentMap hX hY hS hS := by
  intro b m a eg G
  exact (dmCotangentComparisonChangeTarget hX hY hS hS (m a.ambientMap) b eg A C C').trans
    ((relativeDmCotangent_pasting hX hY hY hS hS hS (m a.ambientMap) b (𝟙 _) (𝟙 _)
      eg ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) v.toTarget).trans
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) v.toTarget).symm) A C' C').2.2 G)

end HodgeAtoms.Stack.CotangentLocal
