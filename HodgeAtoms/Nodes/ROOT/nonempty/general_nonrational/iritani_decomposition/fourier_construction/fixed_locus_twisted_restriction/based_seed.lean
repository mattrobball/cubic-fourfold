module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_chain.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coupled.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.extension_seed

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)


open CategoryTheory.Pretriangulated


/-- With no arms, use the same one-summand map for the
domain chain and for the extension from the centre. -/
theorem bigJFixed_based_seed {Q : StackInGroupoids.{0}} {I : Type*}
    {X U G P : D[Q]} (src : Prop)
    (B Pi Gi : Fin 1 → D[Q]) (τ : ∀ i, Gi i ⟶ Pi i)
    (li : ∀ i, Gi i ⟶ Gi i) (ψi : ∀ i, complexDual (B i) ⟶ Gi i)
    (pi : ∀ i, X ⟶ Gi i) (mi : ∀ i, Pi i ⟶ X⟦(1 : ℤ)⟧)
    (p : X ⟶ G) (t : G ⟶ P) (l : G ⟶ G) (ψ : complexDual U ⟶ G)
    (s : I → ∀ X : D[Q], X ⟶ X) (L : Fin 0 → I → D[Q]) (res : ∀ i, U ⟶ B i)
    (hs : ∀ ι, ∀ {A B : D[Q]} (f : A ⟶ B), s ι A ≫ f = f ≫ s ι B)
    (j : P ≅ Pi 0) (a : G ≅ Gi 0)
    (hc : t ≫ j.hom = a.hom ≫ τ 0) (hl : l ≫ a.hom = a.hom ≫ li 0)
    (hp : complexDualMap (res 0) ≫ ψ ≫ a.hom = ψi 0) (ha : p ≫ a.hom = pi 0) :
    bigJFixed_based_chain src B Pi Gi τ li ψi pi mi p t l ψ s L res := by
  refine (bigJFixed_based_chain_iff ..).mpr fun ι => ?_
  refine ⟨j.hom ≫ biproduct.ι Pi 0,(bigJFixed_coupled_iff ..).mpr ⟨?_,?_⟩,fun _ => ?_⟩
  · simpa only [List.ofFn_zero, List.reverse_nil] using bigJFixed_domainComb_seed
      (fun X : D[Q] => X.IsGE (-1)) (s ι) (hs ι) t l Pi Gi τ li j a hc hl
  · intro i
    obtain rfl : i = 0 := Fin.eq_zero i
    rw [Category.assoc ψ, reassoc_of% hc, reassoc_of% hp, Category.assoc]
  · exact bigJFixed_extension_seed _ Pi mi (pi 0) (ψi 0) t a j ha ((Category.assoc _ _ _).trans hp)

end HodgeAtoms.Stack
