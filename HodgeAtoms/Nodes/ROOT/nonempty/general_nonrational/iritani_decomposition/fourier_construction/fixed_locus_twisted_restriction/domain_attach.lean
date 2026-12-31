module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_retract_split

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)


/-- Compose the two cotangent comparisons of one cut with those of its
prefix. The same restriction maps occur on sections and on their duals. -/
theorem bigJFixed_domain_attach {Q : StackInGroupoids.{0}} {n : ℕ}
    {A A₁ P P₁ V : D[Q]} {B : Fin (n+2) → D[Q]} (Pi : Fin (n+2) → D[Q])
    (f : complexDual A ⟶ P) (f₁ : complexDual A₁ ⟶ P₁)
    (g : ∀ i, complexDual (B i) ⟶ Pi i)
    {l : A ⟶ A₁} {b : A ⟶ B (Fin.last (n+1))}
    {s : ∀ i, A ⟶ B i} {s₁ : ∀ i : Fin (n+1), A₁ ⟶ B i.castSucc}
    (hs : ∀ i : Fin (n+1), s i.castSucc = l ≫ s₁ i) (hb : s (Fin.last (n+1)) = b)
    {d : P₁ ⟶ ⨁ fun i : Fin (n+1) => Pi i.castSucc}
    (ih : ∀ i : Fin (n+1), complexDualMap (s₁ i) ≫ f₁ ≫ d =
      g i.castSucc ≫ biproduct.ι (fun k : Fin (n+1) => Pi k.castSucc) i)
    {r : P ⟶ V} {j : P₁ ⊞ Pi (Fin.last (n+1)) ≅ V}
    (hl : complexDualMap l ≫ f ≫ r = f₁ ≫ biprod.inl ≫ j.hom)
    (hr : complexDualMap b ≫ f ≫ r = g (Fin.last (n+1)) ≫ biprod.inr ≫ j.hom)
    {Ξ : (⨁ fun i : Fin (n+1) => Pi i.castSucc) ⊞ Pi (Fin.last (n+1)) ≅ ⨁ Pi}
    (hΞ : ∀ i : Fin (n+1), biproduct.ι (fun k : Fin (n+1) => Pi k.castSucc) i ≫
      biprod.inl ≫ Ξ.hom = biproduct.ι Pi i.castSucc)
    (hL : biprod.inr ≫ Ξ.hom = biproduct.ι Pi (Fin.last (n+1))) :
    ∀ i, complexDualMap (s i) ≫ f ≫ ((r ≫ j.inv ≫ biprod.map d (𝟙 _)) ≫ Ξ.hom) =
      g i ≫ biproduct.ι Pi i := by
  refine Fin.lastCases ?_ fun i => ?_
  · rw [hb, Category.assoc, Category.assoc, reassoc_of% hr,
      j.hom_inv_id_assoc, biprod.inr_map_assoc, Category.id_comp, hL]
  · rw [hs, complexDualMap_comp, Category.assoc, Category.assoc r, Category.assoc j.inv,
      reassoc_of% hl, j.hom_inv_id_assoc, biprod.inl_map_assoc, reassoc_of% (ih i), hΞ]

end HodgeAtoms.Stack
