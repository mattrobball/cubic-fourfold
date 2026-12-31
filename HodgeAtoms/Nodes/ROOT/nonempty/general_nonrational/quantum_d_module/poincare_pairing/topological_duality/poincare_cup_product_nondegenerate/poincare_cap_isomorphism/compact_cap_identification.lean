module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Basic
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

/-!
# The compact-support cap map of a compact manifold

For a compact oriented manifold `M`, cohomology with compact supports is ordinary cohomology
(`TopCat.compactSupportCohomologyIsoOfCompactSpace`), and under this identification the
compact-support cap map is the cap product with the fundamental class
`TauCeti.HomologicalOrientation.fundamentalClass` (the whole space is the largest compact set,
and the fundamental class along it is the fundamental class; relative and absolute caps agree,
`TopPair.singularCap_singularCohomologyπ`).

Conventions as in `HodgeAtoms.existsUnique_compactSupportCap`: Tau Ceti singular (co)homology in `ModuleCat ℤ`,
chains with the coefficients `I = ULift ℤ` of Tau Ceti's local orientations, values in an abelian
group `L`; `D` is the compact-support cap map characterised there.
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HodgeAtoms

/-- For a compact `n`-manifold `M` with orientation `o` and coefficients `L`, and `p + q = n`:
every compact-support cap map `D : Hᵖ_c(M; L) ⟶ H_q(M; L)` characterised by `α ↦ α ⌢ μ_A` on
each `Hᵖ(M, M ∖ A; L)` sends the class corresponding to `β ∈ Hᵖ(M; L)` under
`Hᵖ_c(M; L) ≅ Hᵖ(M; L)` to the cap product `β ⌢ [M]` with the fundamental class. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.compact_cap_identification"]
theorem compactCapIdentification (n : ℕ)
    (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (Fin n → ℝ) M] [CompactSpace M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n) (L : ModuleCat.{0} ℤ) :
    let X := TopCat.of M
    let I := ModuleCat.of ℤ (ULift.{0} ℤ)
    let e : I ≅ 𝟙_ (ModuleCat.{0} ℤ) := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
    let u : I ⟶ I ⊗ I := TauCeti.integralCoeffComul
    let act : L ⊗ I ⟶ L := (L ◁ e.hom) ≫ (ρ_ L).hom
    have hn : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    ∀ (p q : ℕ) (h : p + q = n)
      (D : X.compactSupportCohomology I ℤ L p ⟶
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj X),
      (∀ (A : Compacts X) (α : (TopPair.ofSubset (A : Set X)ᶜ).singularCohomology I ℤ L p),
        D (TopCat.compactSupportCohomologyι p A α) =
          (TopPair.ofSubset (A : Set X)ᶜ).singularCap ℤ u act p q n h α
            (o.fundamentalClassOn hn A.isCompact)) →
      ∀ β : X.singularCohomology I ℤ L p,
        D ((TopCat.compactSupportCohomologyIsoOfCompactSpace (X := X) (R := I) (k := ℤ) (M := L) p).inv β) =
          X.singularCap ℤ u act p q n h β (o.fundamentalClass hn) := by
  intro X I e u act hn p q h D hD β
  obtain ⟨γ, hγ⟩ : ∃ γ, TopCat.compactSupportCohomologyι p ⊤ γ =
      (TopCat.compactSupportCohomologyIsoOfCompactSpace (X := X) (R := I) (k := ℤ) (M := L) p).inv β := by
    have htop : IsIso (TopCat.compactSupportCohomologyι p ⊤) :=
      TopCat.isIso_compactSupportCohomologyι_top (R := I) (k := ℤ) (M := L) (X := X) p
    refine ⟨(inv (TopCat.compactSupportCohomologyι p ⊤))
      ((TopCat.compactSupportCohomologyIsoOfCompactSpace (X := X) (R := I) (k := ℤ) (M := L) p).inv β), ?_⟩
    rw [← ConcreteCategory.comp_apply, IsIso.inv_hom_id, ConcreteCategory.id_apply]
  have hα := congrArg (TopCat.compactSupportCohomologyIsoOfCompactSpace (X := X) (R := I)
    (k := ℤ) (M := L) p).hom hγ
  rw [Iso.inv_hom_id_apply, ← ConcreteCategory.comp_apply,
    TopCat.compactSupportCohomologyι_compactSupportCohomologyIsoOfCompactSpace_hom] at hα
  rw [← hγ, hD ⊤ γ, ← hα]
  have hcap := ConcreteCategory.congr_hom (TopPair.singularCap_singularCohomologyπ
    (TopPair.ofSubset ((⊤ : Compacts X) : Set X)ᶜ) ℤ u act p q n h γ) (o.fundamentalClass hn)
  rw [← o.singularHomologyπ_fundamentalClass hn (A := ((⊤ : Compacts X) : Set X)) (⊤ : Compacts X).isCompact]
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans hcap.symm

end HodgeAtoms
