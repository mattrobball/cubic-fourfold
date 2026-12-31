module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_chain.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.extension_end
import StacksFrontier.Homology.DerivedCategory.HomFromSingleNonzero

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

open CategoryTheory.Pretriangulated

variable {Q : StackInGroupoids.{0}} {n : ℕ} {I : Type*}
    {X U G P : D[Q]} (src : Prop)
    (B Pi Gi : Fin (n+1) → D[Q]) (τ : ∀ i, Gi i ⟶ Pi i)
    (li : ∀ i, Gi i ⟶ Gi i) (ψi : ∀ i, complexDual (B i) ⟶ Gi i)
    (pi : ∀ i, X ⟶ Gi i) (mi : ∀ i, Pi i ⟶ X⟦(1 : ℤ)⟧)
    (p : X ⟶ G) (t : G ⟶ P) (l : G ⟶ G) (ψ : complexDual U ⟶ G)
    (s : I → ∀ X : D[Q], X ⟶ X) (L : Fin n → I → D[Q]) (res : ∀ i, U ⟶ B i)

/-- The end of a chain. Under the source hypothesis, for each character the
map on domains that carries the obstruction comparison also compares the
partial total object with every total triangle containing the centre. -/
theorem bigJFixed_based_end
    (h : bigJFixed_based_chain src B Pi Gi τ li ψi pi mi p t l ψ s L res) (hsrc : src) (ι : I)
    {m : P ⟶ X⟦(1 : ℤ)⟧} (hm : Triangle.mk p t m ∈ distTriang D[Q])
    {R Y : D[Q]} {pc : X ⟶ R} {tc : R ⟶ Y} {dc : Y ⟶ X⟦(1 : ℤ)⟧}
    (hc : Triangle.mk pc tc dc ∈ distTriang D[Q]) (c₀ : Gi 0 ⟶ R) (hc₀ : pi 0 ≫ c₀ = pc)
    {v : R ⟶ ⨁ fun j : Fin n => Pi j.succ}
    (hv : Triangle.mk c₀ v ((biproduct.desc fun j : Fin n => mi j.succ) ≫ (pi 0)⟦(1 : ℤ)⟧') ∈
      distTriang D[Q]) :
    ∃ d : P ⟶ ⨁ Pi, bigJFixed_coupled B Pi Gi τ li ψi t l ψ (s ι)
        (List.ofFn fun j => L j ι).reverse res d ∧
      ∃ (C' : G ⟶ R) (J : ⨁ Pi ≅ Y), p ≫ C' = pc ∧
        (complexDualMap (res 0) ≫ ψ) ≫ C' = ψi 0 ≫ c₀ ∧
        C' ≫ tc = t ≫ d ≫ J.hom ∧ (d ≫ J.hom) ≫ dc = m ∧
        ∀ j : Fin n, ∃ h : X⟦(1 : ℤ)⟧ ⟶ X⟦(1 : ℤ)⟧,
          biproduct.ι Pi j.succ ≫ J.hom ≫ dc = mi j.succ ≫ h := by
  obtain ⟨d, hd, hpath⟩ :=
    (bigJFixed_based_chain_iff src B Pi Gi τ li ψi pi mi p t l ψ s L res).1 h ι
  exact ⟨d, hd, bigJFixed_extension_end _ (isZero_zero D[Q])
    (Stacks.DerivedCategory.isGE_of_isZero (isZero_zero D[Q]) (-1)) Pi mi (hpath hsrc) hm hc c₀
    hc₀ hv⟩

end HodgeAtoms.Stack
