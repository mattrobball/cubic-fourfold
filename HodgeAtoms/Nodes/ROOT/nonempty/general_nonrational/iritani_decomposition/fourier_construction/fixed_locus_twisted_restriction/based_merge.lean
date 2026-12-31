module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_domain.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_transitivity

public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X


local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- Combine two specified domain boundaries along the two factors of
a product of smooth bases. The source of the sum may be reindexed. -/
theorem bigJFixed_based_merge {a b c : ℤ} {Q A B D : StackOver S₀}
    (hQ : IsDeligneMumford Q.X) (hS : IsAlgebraicStack (schemeStack S₀))
    (H : RelativeDmCotangentPresentation Q.toBase)
    (hA : SmoothAlgebraicStackOfDimension A a) (hB : SmoothAlgebraicStackOfDimension B b)
    (hD : SmoothAlgebraicStackOfDimension D c) (dim : c = a+b)
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (cart : IsTwoCartesian u.left v.left A.toBase B.toBase)
    (p : St Q.X ⟶ St A.X) (q : St Q.X ⟶ St B.X) (k : St Q.X ⟶ St D.X)
    (hk : k ≫ D.toBase = Q.toBase) (e : p ≅ k ≫ u.left) (f : q ≅ k ≫ v.left)
    {X Y Z : D[Q.X]} (i : Z ≅ X ⊞ Y)
    {m : X ⟶ (H.cotangentObject hQ hS)⟦(1 : ℤ)⟧}
    {n : Y ⟶ (H.cotangentObject hQ hS)⟦(1 : ℤ)⟧}
    {r : Z ⟶ (H.cotangentObject hQ hS)⟦(1 : ℤ)⟧}
    (hr : r = i.hom ≫ biprod.desc m n)
    (hp : bigJFixed_based_domain (Q := Q) (B := A) hQ hS H hA.1 p m)
    (hq : bigJFixed_based_domain (Q := Q) (B := B) hQ hS H hB.1 q n) :
    bigJFixed_based_domain (Q := Q) (B := D) hQ hS H hD.1 k r := by
  obtain ⟨p',α,P,F,T,j,d,hF,hm⟩ := (bigJFixed_based_domain_iff (Q := Q) (B := A)
    hQ hS H hA.1 p m).mp hp
  obtain ⟨q',β,R,G,U,j',d',hG,hn⟩ := (bigJFixed_based_domain_iff (Q := Q) (B := B)
    hQ hS H hB.1 q n).mp hq
  obtain ⟨a₀⟩ := hD.1.nonempty_smoothAtlas
  let L := RelativeDmCotangentPresentation.ofSmoothAtlas (f := k) hQ hD.1 a₀
  obtain ⟨J,hJ,⟨V⟩⟩ := bigJFixed_evaluation_transitivity hQ hD.1 hS k D.toBase a₀
  let w := (λ_ (k ≫ D.toBase)) ≪≫ eqToIso hk ≪≫
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) Q.toBase).symm
  have hD' : SmoothAlgebraicStackOfDimension D (a+b) := by rw [← dim]; exact hD
  obtain ⟨s,_,hs⟩ := bigJFixed_based_sum hQ hA hB hD' u v cart p' q' k
    ((λ_ p') ≪≫ α ≪≫ e) ((λ_ q') ≪≫ β ≪≫ f) P R L hS F G J T U V hF hG hJ
    H d d' w j j' hm hn
  refine (bigJFixed_based_domain_iff (Q := Q) (B := D) hQ hS H hD.1 k r).mpr
    ⟨k,Iso.refl _,L,J,V,i ≪≫ s,w,hJ,?_⟩
  rw [Iso.trans_hom, Category.assoc, hs, hr]
end HodgeAtoms.Stack
