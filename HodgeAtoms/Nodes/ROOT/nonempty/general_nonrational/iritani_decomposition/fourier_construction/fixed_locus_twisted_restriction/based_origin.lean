module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_merge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_rebuild_seed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product.api

public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X


local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "cmp(" f "," g ")" => @CategoryStruct.comp (Over (schemeStack S₀)) inferInstance _ _ _ f g

/-- At the initial stage of the arm tower the product map is the seed
map. The seed boundary therefore gives the singleton domain. -/
theorem bigJFixed_based_origin {Q C X A D : StackOver S₀}
    (hQ : IsDeligneMumford Q.X) (hS : IsAlgebraicStack (schemeStack S₀))
    (H : RelativeDmCotangentPresentation Q.toBase)
    (hA : IsAlgebraicStack A.X) (hD : IsAlgebraicStack D.X)
    (r : StackOver.Hom X C) (f : StackOver.Hom C A) (k : StackOver.Hom X D)
    (hx : X = C) (hr : HEq r (@CategoryStruct.id (Over (schemeStack S₀)) inferInstance C.toOver))
    (hd : D = A) (hk : HEq k f)
    (g : St Q.X ⟶ St X.X) (P : Fin 1 → D[Q.X])
 :
    let Z := (H.cotangentObject hQ hS)⟦(1 : ℤ)⟧
    ∀ (m : ∀ i : Fin 1, P i ⟶ Z), bigJFixed_based_domain (Q := Q) (B := A) (P := P 0) hQ hS H hA
      (g ≫ r.left ≫ f.left) (m 0) →
    bigJFixed_based_domain (Q := Q) (B := D) (P := ⨁ P) hQ hS H hD (g ≫ k.left) (biproduct.desc (f := P) m) := by
  intro Z m hp
  subst X
  subst D
  cases eq_of_heq hk
  have hr' : r = @CategoryStruct.id (Over (schemeStack S₀)) inferInstance C.toOver :=
    eq_of_heq hr
  subst r
  obtain ⟨i,hi⟩ := bigJFixed_based_single P m
  exact bigJFixed_based_reindex hp (Bicategory.whiskerLeftIso g (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) f.left)) i hi
end HodgeAtoms.Stack
