module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.hyperplane_restriction
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Restriction of the hyperplane line along a factorization over the standard
hyperplane. In the product case, e identifies the smaller product with the divisor. -/
theorem projProduct_hyperplane_restriction_iso {K : Type} [Field K] (n : ℕ)
    {P D Q : StackOver (Spec (CommRingCat.of K))}
    (hP : IsSeparatedDMFiniteType P) (hD : IsSeparatedDMFiniteType D)
    (hQ : IsSeparatedDMFiniteType Q)
    (e : StackInGroupoids.Hom Q.X D.X) (i : StackInGroupoids.Hom D.X P.X)
    (p : StackInGroupoids.Hom P.X (projStack K (n + 1)).X)
    (q : StackInGroupoids.Hom Q.X (projStack K n).X)
    (comm : e.vcomp (i.vcomp p) =
      q.vcomp (schemeStackMap (AlgebraicGeometry.ProjectiveSpace.hyperplane n K))) :
    Nonempty (rationalSectionPullbackTarget e hQ.1 hD.1
        (rationalSectionPullbackTarget i hD.1 hP.1
          (rationalSectionPullbackTarget p hP.1 (projStack_dm K (n + 1)).1
            (stackFiniteLocallyFree_toEtale (stackProjSpaceO1 K (n + 1))))) ≅
      rationalSectionPullbackTarget q hQ.1 (projStack_dm K n).1
        (stackFiniteLocallyFree_toEtale (stackProjSpaceO1 K n))) := by
  let L := stackProjSpaceO1 K (n + 1)
  let h := schemeStackMap (AlgebraicGeometry.ProjectiveSpace.hyperplane n K)
  obtain ⟨a⟩ := rationalSectionPullbackTarget_pullback_comp_iso hD hP
    (projStack_dm K (n + 1)) i p (i.vcomp p) ⟨Iso.refl _⟩ L
  obtain ⟨b⟩ := rationalSectionPullbackTarget_pullback_comp_iso hQ hD
    (projStack_dm K (n + 1)) e (i.vcomp p) (q.vcomp h) ⟨eqToIso comm⟩ L
  obtain ⟨c⟩ := rationalSectionPullbackTarget_pullback_comp_iso hQ (projStack_dm K n)
    (projStack_dm K (n + 1)) q h (q.vcomp h) ⟨Iso.refl _⟩ L
  obtain ⟨d⟩ := rationalSectionPullbackTarget_projStack_hyperplane_O1_iso (K := K) n
  exact ⟨rationalSectionPullbackTarget_mapIso e hQ.1 hD.1 a ≪≫ b ≪≫ c.symm ≪≫
    rationalSectionPullbackTarget_mapIso q hQ.1 (projStack_dm K n).1 d⟩

end HodgeAtoms.Stack
