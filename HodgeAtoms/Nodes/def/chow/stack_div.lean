module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_function_field
public import HodgeAtoms.Nodes.«def».chow.stack_normalization_fiber_coefficient
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_exists
public import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlas

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

open Classical in
/-- The principal coefficient at a stack point. When the integral support is presented over
a field in the separated finite-type setting, use its normalization and the full fibres of
the reduced divisors over a field representative. The local length construction also
defines the coefficient for locally Noetherian charts outside this finite-type setting. -/
@[blueprint "def.chow.stack_div"]
noncomputable def div (X : StackInGroupoids.{u}) (ξ : StackPoints X)
    (f : (functionField X ξ)ˣ) (η : StackPoints X) : ℤ := by
  let Model :=
    Σ (K : Type u) (hK : Field K),
      letI := hK
      Σ (Y : StackOver (Spec (CommRingCat.of K))) (ζ : StackPoints Y.X),
        { data : ℤ × IntegralClosedSubstack Y //
          (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) = ⟨X, ξ⟩ ∧
          0 ≤ data.1 ∧
          data.2.dimension =
            (if 0 ≤ data.1 + 1 then ((data.1 + 1).toNat : WithBot ℕ∞) else ⊥) ∧
          ∃ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) data.2.W.toStack),
            IsRepresentableWith (HoldsViaSome @Etale) t ∧
            IsRepresentableWith (HoldsViaSome @Surjective) t ∧
            closure {ζ} = Set.range (StackPoints.ofScheme
              (t.vcomp (ClosedSubstack.inclusionOver Y data.2.W).left)) }
  by_cases hm : Nonempty Model
  · rcases Classical.choice hm with ⟨K, hK, Y, ζ, ⟨k, W⟩, hY, _, hW, hζ⟩
    letI : Field K := hK
    let a := (coarseGenericFunctionField Y W ζ hζ).exists.choose
    let ν := Classical.choice (private_decl% (dmStackNormalization_exists K Y W))
    let value (g : (functionField Y.X ζ)ˣ) (θ : StackPoints Y.X) : ℤ := by
      let Representative :=
        Σ (F : Type u) (hF : Field F),
          letI := hF
          {r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Y.X //
            StackPoints.ofScheme r (IsLocalRing.closedPoint F) = θ}
      by_cases hθ : (∃ m : ℕ, @height _ (specializationPreorder (StackPoints Y.X)) θ = m ∧
          (m : ℤ) = k) ∧ Nonempty Representative
      · rcases Classical.choice hθ.2 with ⟨F, hF, r, _⟩
        letI : Field F := hF
        exact normalizationFiberCoefficient Y k W hW ν (Units.map a.symm.toMonoidHom g) r
      · exact 0
    let valueAtX := Eq.ndrec
      (motive := fun t : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        (functionField t.1 t.2)ˣ → StackPoints t.1 → ℤ) value hY
    exact valueAtX f η
  ·
    exact
    let Chart := {c : (U : Scheme.{u}) × (_p : StackInGroupoids.Hom (schemeStack U) X) × U //
      IsLocallyNoetherian c.1 ∧ IsRepresentableWith (HoldsViaSome @Etale) c.2.1 ∧
        StackPoints.ofScheme c.2.1 c.2.2 = η}
    if h : IsDeligneMumford X ∧ Nonempty Chart then
      let c := Classical.choice h.2
      @ordAtlas X ξ c.1.1 c.2.1 c.1.2.1 c.1.2.2 f
    else 0

end HodgeAtoms.Stack
