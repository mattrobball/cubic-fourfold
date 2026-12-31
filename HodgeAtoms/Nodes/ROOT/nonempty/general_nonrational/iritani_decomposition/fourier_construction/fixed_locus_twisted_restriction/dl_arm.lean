module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_inverse
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.action_cell
public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
/-- The inverse point formula at a specified arm point follows from
the two face identities of a lift to the translation section. -/
theorem bigJFixed_dl_arm {M U V Q : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hQ : IsDeligneMumford Q)
    (hS : IsAlgebraicStack (schemeStack S)) (hV : IsAlgebraicStack V)
    {g : St M ⟶ St (schemeStack S)} {f : St U ⟶ St V}
    {p a : St U ⟶ St M} {P : St V ⟶ St (schemeStack S)} {σ : St M ⟶ St U}
    {i : St (schemeStack S) ⟶ St V} {k : St M ⟶ St M} {r : St Q ⟶ St M}
    (cp : p ≫ g ≅ f ≫ P) (ca : a ≫ g ≅ f ≫ P) (s : σ ≫ f ≅ g ≫ i)
    (ep : σ ≫ p ≅ 𝟙 _) (ea : σ ≫ a ≅ k) (β : i ≫ P ≅ 𝟙 _) (ck : k ≫ g ≅ g ≫ 𝟙 _)
    (b : r ≫ k ≅ r) {j : St Q ⟶ St U} (α : j ≅ r ≫ σ)
    (jp : j ≫ p ≅ r) (ja : j ≫ a ≅ r)
    (hp : jp = whiskerRightIso α p ≪≫ (α_ r σ p) ≪≫ whiskerLeftIso r ep ≪≫ (ρ_ r))
    (ha : ja = whiskerRightIso α a ≪≫ (α_ r σ a) ≪≫ whiskerLeftIso r ea ≪≫ b)
    (A : RelativeDmCotangentPresentation g) (R : RelativeDmCotangentPresentation f)
    (δ : (dmStackDerivedPullback p hM hU).obj (A.cotangentObject hM hS) ≅
      (dmStackDerivedPullback a hM hU).obj (A.cotangentObject hM hS))
    (hm : δ.hom ≫ (RelativeDmCotangentDescent hM hU hS hV g f a P ca A R).val =
      (RelativeDmCotangentDescent hM hU hS hV g f p P cp A R).val) :
    let K := A.cotangentObject hM hS
    (dmEtaleDerivedTriangleComparison k r r b hM hM hQ).inv.app K ≫
      (dmStackDerivedPullback r hM hQ).map
        (RelativeDmCotangentDescent hM hM hS hS g g k (𝟙 _) ck A A).val =
    (dmEtaleDerivedTriangleComparison a j r ja hU hM hQ).inv.app K ≫
      (dmStackDerivedPullback j hU hQ).map δ.inv ≫
      (dmEtaleDerivedTriangleComparison p j r jp hU hM hQ).hom.app K := by
  intro K
  exact (bigJFixed_dl_inverse hM hU hQ hS hV cp ca s ep ea β ck b A R δ hm).trans
    (bigJFixed_action_cell hM hU hQ a p j (r.vcomp σ) r α ja jp _ _ ha hp K δ.inv).symm
end HodgeAtoms.Stack
