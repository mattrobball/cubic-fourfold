module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translation_arrows
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.descent_raised

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory


/-- Over a scheme, the differential of a face over a varying base factors through
its differential over the original base, for any intermediate presentation. -/
theorem bigJFixed_face_factor {S : Scheme.{0}} {X Z T : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (hS : IsAlgebraicStack (schemeStack S)) (hT : IsAlgebraicStack T)
    {x : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor} {z : Z.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {t : Z.toSchPseudofunctor ⟶ T.toSchPseudofunctor} {p : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {k : T.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (c : p ≫ x ≅ z ≫ 𝟙 _) (a : (𝟙 (Z.toSchPseudofunctor)) ≫ z ≅ t ≫ k) (b : p ≫ x ≅ t ≫ k)
    (J : RelativeDmCotangentPresentation x) (P : RelativeDmCotangentPresentation z)
    (R : RelativeDmCotangentPresentation t) :
    (RelativeDmCotangentDescent hX hZ hS hS x z p (𝟙 _) c J P).val ≫
      (dmDerivedPullbackIdentityIso Z hZ).inv.app (P.cotangentObject hZ hS) ≫
      (RelativeDmCotangentDescent hZ hZ hS hT z t (𝟙 _) k a P R).val =
    (RelativeDmCotangentDescent hX hZ hS hT x t p k b J R).val :=
  (relativeDmCotangentDescent_comp_rightId hX hZ hS hS hT).trans
    (relativeDmCotangentDescent_val_transport hX hZ hS hT (Bicategory.leftUnitor p)
      (Bicategory.rightUnitor k) (schemeStack_cell_eq (X := Z) (S := S) _ _)).symm
end HodgeAtoms.Stack
