module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_action.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Pulling the node action to a family conjugates the pulled operator by
the derived comparison for the actual evaluation triangle. -/
theorem bigJFixed_node_pull {S : Scheme.{0}} {W T J : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (hS : IsDeligneMumford (schemeStack S)) (hT : IsDeligneMumford T)
    (p a : StackInGroupoids.Hom T (schemeStack S))
    (group : StackInGroupoids.Hom T J) (point : StackInGroupoids.Hom W J)
    (K : D[schemeStack S])
    (α : (dmStackDerivedPullback a hS hT).obj K ⟶ (dmStackDerivedPullback p hS hT).obj K)
    (t : StackInGroupoids.Hom W (schemeStack S))
    (b : (dmStackDerivedPullback t hS hW).obj K ⟶ (dmStackDerivedPullback t hS hW).obj K)
    (hb : bigJFixed_node_action hW hS hT p a group point K α t b)
    {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (r : St Q ⟶ St W) (point' : St Q ⟶ St J) (hp : r ≫ point ≅ point')
    (t' : St Q ⟶ St (schemeStack S)) (c : r ≫ t ≅ t') :
    let e := (dmDerivedPullbackCompIso t r hS hW hQ).symm ≪≫ dmEtaleDerivedTwoMorphism hS hQ c
    bigJFixed_node_action hQ hS hT p a group point' K α t'
      (e.inv.app K ≫ (dmStackDerivedPullback r hW hQ).map b ≫ e.hom.app K) := by
  intro e
  obtain ⟨j,u,v,⟨hj⟩,hj'⟩ := (bigJFixed_node_action_iff ..).mp hb
  let i := r.vcomp j
  let u' := (α_ r j p) ≪≫ whiskerLeftIso r u ≪≫ c
  let v' := (α_ r j a) ≪≫ whiskerLeftIso r v ≪≫ c
  let χ := (dmEtaleDerivedTriangleComparison a i t' v' hT hS hQ).inv.app K ≫
    (dmStackDerivedPullback i hT hQ).map α ≫
    (dmEtaleDerivedTriangleComparison p i t' u' hT hS hQ).hom.app K
  have hχ : bigJFixed_target_coefficient hS hT hQ p a i u' v' K α χ :=
    (bigJFixed_target_coefficient_iff ..).mpr rfl
  have h := bigJFixed_target_restrict hS hT hW p a j u v K α b hj' hQ r i (Iso.refl _)
    u' v' χ hχ c c
  refine (bigJFixed_node_action_iff ..).mpr
    ⟨i,u',v',⟨(α_ r j group) ≪≫ whiskerLeftIso r hj ≪≫ hp⟩,?_⟩
  unfold e
  rw [← h]
  exact hχ

end HodgeAtoms.Stack
