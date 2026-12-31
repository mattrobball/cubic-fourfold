module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.infinite_label
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.detect_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.line_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cell_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.realize_label
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option cleanup.letToHave false
set_option quotPrecheck false
variable {k : Type} [Field k]
local notation "S" => Spec (CommRingCat.of k)
local notation "G" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))
/-- A periodic loop detecting all nonzero characters forces a line
with a given weight decomposition to descend to the base. -/
theorem bigJFixed_scalar_descent (test : ∀ {A : StackInGroupoids.{0}} (L B : StackFiniteLocallyFreeModule A)
    (_e : L.carrier ≅ B.carrier) (x : A.toSchPseudofunctor.obj ⟨op S⟩),
    let z : A.toSchPseudofunctor.CoGrothendieck := ⟨S,x⟩
    ∀ (_ : ∀ t, (L.pullback z).rank t = 1) (a : z ⟶ z) (ha : a.base = 𝟙 S) (r : Γ(S, ⊤)) (m : ℕ),
    bigJFixed_scalar_action B a ha r →
    (∀ s, (fun t => L.carrier.val.map a.op t)^[m] s = s) → r ^ m = 1)
    {A D C : StackOver S}
    (L : StackFiniteLocallyFreeModule A.X)
    (hL : ∀ z, ∀ t : z.base, (L.pullback z).rank t = 1)
    (π : StackOver.Hom A D) (ρ : StackOver.Hom A C)
    (M : (ULift.{0} (Fin 1) →₀ ℤ) → StackFiniteLocallyFreeModule C.X)
    (dec : let p := π.left
           let q := ρ.left
           ∃ (B : StackFiniteLocallyFreeModule D.X) (χ : ULift.{0} (Fin 1) →₀ ℤ),
             (∀ z, ∀ t : z.base, (B.pullback z).rank t = 1) ∧
             (χ = 0 → Nonempty (L.carrier ≅ (stackFiniteLocallyFree_pullback p B).carrier)) ∧
             Nonempty (L.carrier ≅ (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p B)
               (stackFiniteLocallyFree_pullback q (M χ))).carrier))
    (t : StackInGroupoids.Hom D.X A.X) (b : D.X.toSchPseudofunctor.obj ⟨op S⟩)
    (a : (t.app ⟨op S⟩).toFunctor.obj b ⟶ (t.app ⟨op S⟩).toFunctor.obj b)
    (r : (ULift.{0} (Fin 1) →₀ ℤ) → Γ((Over.mk (𝟙 S)).left, ⊤)) (m : ℕ)
    (detect : ∀ χ, r χ ^ m = 1 → χ = 0)
    (scalar : ∀ B χ,
      let p : StackInGroupoids.Hom A.X D.X := π.left
      let q : StackInGroupoids.Hom A.X C.X := ρ.left
      ∃ h, bigJFixed_scalar_action (stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback p B) (stackFiniteLocallyFree_pullback q (M χ)))
        ((Pseudofunctor.CoGrothendieck.ι _ S).map a) h (r χ))
    (power : ∀ s, (fun t => L.carrier.val.map
      ((Pseudofunctor.CoGrothendieck.ι _ S).map a).op t)^[m] s = s) :
    ∃ B : StackFiniteLocallyFreeModule D.X, (∀ z, ∀ t : z.base, (B.pullback z).rank t = 1) ∧
      Nonempty (L.carrier ≅ (stackFiniteLocallyFree_pullback π.left B).carrier) := by
  obtain ⟨B,χ,rank,hzero,⟨e⟩⟩ := dec
  obtain ⟨ha,hs⟩ := scalar B χ
  exact ⟨B,rank,hzero (detect χ (test L _ e ((t.app ⟨op S⟩).toFunctor.obj b) (hL _) _ ha _ m hs power))⟩
end HodgeAtoms

