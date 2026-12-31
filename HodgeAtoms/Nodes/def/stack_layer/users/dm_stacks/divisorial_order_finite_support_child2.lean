module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_charts
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal

/-!
# Pullback to finitely many integral affine pieces and agreement of orders

Order-agreement step for the finite support: given a Noetherian etale atlas of the normalization
source, there are finitely many integral affine schemes with pullbacks of `g` whose scheme orders
agree with every stack order.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Given the data of `divisorialOrder_finite_support` and a Noetherian etale atlas
`U0` of `S = N.source`, there are finitely many integral affine Noetherian schemes `V j`
with units `h j` of their function fields and an injective map `ψ` assigning to each
divisor `D` of dimension `k` a piece `j` and a codimension-one point `x` of `V j` with
`ord_D(g) = orderAt x (h j)`. -/
@[blueprint "def.stack_layer.users.dm_stacks.divisorial_order_finite_support_child2"]
theorem divisorialOrderFiniteSupport_child2 (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (k : ℤ)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (N : normalizationDatum X W)
    (g : Additive (substackFunctionField X W)ˣ)
    (U0 : Scheme.{u}) (p0 : StackInGroupoids.Hom (schemeStack U0) N.source.X)
    (hEt0 : IsRepresentableWith (HoldsViaSome @Etale) p0)
    (hSurj0 : IsRepresentableWith (HoldsViaSome @Surjective) p0)
    (hNoeth0 : IsNoetherian U0) :
    ∃ (n : ℕ) (V : Fin n → Scheme.{u}) (hI : ∀ j, IsIntegral (V j))
      (hA : ∀ j, IsAffine (V j)) (hNo : ∀ j, IsNoetherian (V j)),
      letI : ∀ j, IsIntegral (V j) := hI
      letI : ∀ j, IsNoetherian (V j) := hNo
      ∃ (h : ∀ j, Additive ((V j).functionFieldˣ))
        (ψ : {D : IntegralClosedSubstack N.source //
            D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥} →
          Σ j : Fin n, TauCeti.AlgebraicGeometry.CodimensionOnePoint (V j)),
        Function.Injective ψ ∧
        ∀ D : {D : IntegralClosedSubstack N.source //
            D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥},
          divisorialOrder K X W k hW N D.1 D.2 g =
            TauCeti.AlgebraicGeometry.SchemeWeilDivisor.orderAt (ψ D).2 (h (ψ D).1) := by
  classical
  obtain ⟨n, V, hI, hA, hNo, hrest⟩ :=
    divisorialOrderFiniteSupport_child2_charts K X W k hW N U0 p0 hEt0 hSurj0 hNoeth0
  have : ∀ j, IsIntegral (V j) := hI
  have : ∀ j, IsNoetherian (V j) := hNo
  obtain ⟨σ, hσ⟩ := hrest
  -- The scheme order of every unit at a chart point.
  let F : (Σ j : Fin n, TauCeti.AlgebraicGeometry.CodimensionOnePoint (V j)) →
      (substackFunctionField X W)ˣ → ℤ := fun P f =>
    TauCeti.AlgebraicGeometry.SchemeWeilDivisor.orderAt P.2
      (Additive.ofMul (Units.map (σ P.1).toMonoidHom f))
  let ψ : {D : IntegralClosedSubstack N.source //
      D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥} →
      Σ j : Fin n, TauCeti.AlgebraicGeometry.CodimensionOnePoint (V j) :=
    fun D => ⟨(hσ D).choose, (hσ D).choose_spec.choose⟩
  have hψ : ∀ D f, divisorialOrder K X W k hW N D.1 D.2 (Additive.ofMul f) = F (ψ D) f :=
    fun D => (hσ D).choose_spec.choose_spec
  refine ⟨n, V, hI, hA, hNo,
    ⟨fun j => Additive.ofMul (Units.map (σ j).toMonoidHom g.toMul), ψ, ?_, ?_⟩⟩
  · intro D D' hDD'
    apply Subtype.ext
    apply divisorialOrderFiniteSupport_child2_separates K X W k hW N D.1 D'.1 D.2 D'.2
    ext f
    have h1 := hψ D f
    have h2 := hψ D' f
    rw [hDD'] at h1
    simpa using h1.trans h2.symm
  · intro D
    exact hψ D g.toMul

end HodgeAtoms.Stack.IntegralSubstack
