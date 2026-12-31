module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_scheme
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms.Stack
set_option quotPrecheck false
local notation "wt" => Fin 1 →₀ ℤ
local notation "idx" χ:max j:max => Finsupp.embDomain
  (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-((j : ℤ) • χ))

variable (F : SmoothProjectiveComplexVariety) {Wt : Finset ℤ}
    (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (χ : ULift.{0} (Fin 1) →₀ ℤ)
    {U : DifferentialStackModules (schemeStack F.scheme)} (α : U ≅ U)

/-- The nonzero spectral images of a node action at two, indexed by characters. -/
def BigJFixedNodeImages : Prop :=
    ∀ (R : wt → (U ⟶ U)) (_hp : ∀ b, R b ≫ R b = R b)
    (_hoP : ∀ b c, b ≠ c → R b ≫ R c = 0)
    (_hdP : ∀ f g : U ⟶ U, (∀ b, f ≫ R b = g ≫ R b) → f = g)
    (_he : ∀ b, (2 ^ (-b 0).toNat : ℕ) • (R b ≫ α.hom) = (2 ^ (b 0).toNat : ℕ) • R b),
    (∀ j : Wt, Nonempty (Limits.image (R (idx χ j)) ≅
      (normalChartEtaleModule F.scheme).obj (V j).dual.obj)) ∧
    ∀ b, b ≠ 0 → b ∉ Set.range (fun j : Wt => idx χ j) → Limits.IsZero (Limits.image (R b))

theorem bigJFixed_node_images_iff : BigJFixedNodeImages F V χ α ↔
    ∀ (R : wt → (U ⟶ U)) (_hp : ∀ b, R b ≫ R b = R b)
    (_hoP : ∀ b c, b ≠ c → R b ≫ R c = 0)
    (_hdP : ∀ f g : U ⟶ U, (∀ b, f ≫ R b = g ≫ R b) → f = g)
    (_he : ∀ b, (2 ^ (-b 0).toNat : ℕ) • (R b ≫ α.hom) = (2 ^ (b 0).toNat : ℕ) • R b),
    (∀ j : Wt, Nonempty (Limits.image (R (idx χ j)) ≅
      (normalChartEtaleModule F.scheme).obj (V j).dual.obj)) ∧
    ∀ b, b ≠ 0 → b ∉ Set.range (fun j : Wt => idx χ j) → Limits.IsZero (Limits.image (R b)) := Iff.rfl
end HodgeAtoms.Stack
