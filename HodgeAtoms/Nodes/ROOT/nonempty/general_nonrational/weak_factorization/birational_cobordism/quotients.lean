module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.invariant_functions
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
Canonical quotient predicates and invariant functions for the rank-one split torus action
over an arbitrary algebraically closed field `K`.

`quotients v normal` has three components. Its first component is the general
`invariantFunctions` construction (over an arbitrary base scheme and monoid-object action).
Its second component is the good-quotient predicate for a chosen actual target and morphism.
The third component is a dependent pair: the geometric-quotient predicate and the overlap
construction for two chosen geometric quotients satisfying that predicate.

The action on every invariant open is `ClosedPointAction.openAction`. Both
quotient predicates use the very comparison constructed by `invariantFunctions`.
A chosen quotient is its actual target, structure morphism and quotient morphism,
with a proof of the corresponding predicate; no additional quotient model is used.
The overlap construction uses the supplied compatible isomorphism over `Spec K`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

section
variable {K : Type} [Field K] [IsAlgClosed K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients"]
def quotients
    {V : Scheme} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v]
    [LocallyOfFiniteType v] [QuasiCompact v]
    (_normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)] :=
  let goodQuotient := fun (U : V.Opens)
      (stable : letI := ClosedPointAction.action v
        ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)
      {Q : Scheme} (q : Q ⟶ 𝐒) (pi : Over.mk (U.ι ≫ v) ⟶ Over.mk q) =>
    let act := ClosedPointAction.openAction v U stable
    letI := act
    IsIntegral Q ∧ IsSeparated q ∧ LocallyOfFiniteType q ∧ QuasiCompact q ∧
      ∃ invariant : γ[𝐆,Over.mk (U.ι ≫ v)] ≫ pi = snd 𝐆 (Over.mk (U.ι ≫ v)) ≫ pi,
        IsAffineHom pi.left ∧ IsIso (invariantFunctions (U.ι ≫ v) q act pi invariant).2.1
  let geometricQuotient := fun (U : V.Opens)
      (stable : letI := ClosedPointAction.action v
        ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)
      {Q : Scheme} (q : Q ⟶ 𝐒) (pi : Over.mk (U.ι ≫ v) ⟶ Over.mk q) =>
    let act := ClosedPointAction.openAction v U stable
    letI := act
    IsIntegral Q ∧ IsSeparated q ∧ LocallyOfFiniteType q ∧ QuasiCompact q ∧
      ∃ invariant : γ[𝐆,Over.mk (U.ι ≫ v)] ≫ pi = snd 𝐆 (Over.mk (U.ι ≫ v)) ≫ pi,
        Topology.IsQuotientMap pi.left ∧
        (letI := ClosedPointAction.action (U.ι ≫ v)
          ∀ y : closedPoints Q, ∃ x : closedPoints U.toScheme,
            pi.left x.val = y.val ∧
            {z : closedPoints U.toScheme | pi.left z.val = y.val} = MulAction.orbit Kˣ x) ∧
        IsIso (invariantFunctions (U.ι ≫ v) q act pi invariant).2.1
  let overlap := fun (U₁ U₂ : V.Opens)
      (nonempty₁ : (U₁ : Set V).Nonempty) (nonempty₂ : (U₂ : Set V).Nonempty)
      (stable₁ : letI := ClosedPointAction.action v
        ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U₁ → (u • x).val ∈ U₁)
      (stable₂ : letI := ClosedPointAction.action v
        ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U₂ → (u • x).val ∈ U₂)
      {Q₁ Q₂ : Scheme} (q₁ : Q₁ ⟶ 𝐒) (q₂ : Q₂ ⟶ 𝐒)
      (pi₁ : Over.mk (U₁.ι ≫ v) ⟶ Over.mk q₁)
      (pi₂ : Over.mk (U₂.ι ≫ v) ⟶ Over.mk q₂)
      (geometric₁ : geometricQuotient U₁ stable₁ q₁ pi₁)
      (geometric₂ : geometricQuotient U₂ stable₂ q₂ pi₂)
      (open₁ : IsOpen (pi₁.left '' {x : U₁.toScheme | x.val ∈ U₂}))
      (open₂ : IsOpen (pi₂.left '' {x : U₂.toScheme | x.val ∈ U₁})) =>
    let O₁ : Q₁.Opens := ⟨pi₁.left '' {x : U₁.toScheme | x.val ∈ U₂}, open₁⟩
    let O₂ : Q₂.Opens := ⟨pi₂.left '' {x : U₂.toScheme | x.val ∈ U₁}, open₂⟩
    let Z := U₁ ⊓ U₂
    let f₁ : Z.toScheme ⟶ Q₁ := V.homOfLE (show Z ≤ U₁ from inf_le_left) ≫ pi₁.left
    let f₂ : Z.toScheme ⟶ Q₂ := V.homOfLE (show Z ≤ U₂ from inf_le_right) ≫ pi₂.left
    let r₁ : Z.toScheme ⟶ O₁.toScheme := IsOpenImmersion.lift O₁.ι f₁ (by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      refine ⟨⟨z.val, z.property.1⟩, z.property.2, ?_⟩
      change pi₁.left ⟨z.val, z.property.1⟩ = pi₁.left (V.homOfLE _ z)
      apply congrArg pi₁.left
      exact Subtype.ext (V.homOfLE_apply (show Z ≤ U₁ from inf_le_left)
        (show Z from z)).symm)
    let r₂ : Z.toScheme ⟶ O₂.toScheme := IsOpenImmersion.lift O₂.ι f₂ (by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      refine ⟨⟨z.val, z.property.2⟩, z.property.1, ?_⟩
      change pi₂.left ⟨z.val, z.property.2⟩ = pi₂.left (V.homOfLE _ z)
      apply congrArg pi₂.left
      exact Subtype.ext (V.homOfLE_apply (show Z ≤ U₂ from inf_le_right)
        (show Z from z)).symm)
    fun (theta : Over.mk (O₁.ι ≫ q₁) ≅ Over.mk (O₂.ι ≫ q₂))
      (compatible : r₁ ≫ theta.hom.left = r₂) =>
      let overlapNonempty : (Z : Set V).Nonempty :=
        nonempty_preirreducible_inter U₁.isOpen U₂.isOpen nonempty₁ nonempty₂
      let imageNonempty₁ : (O₁ : Set Q₁).Nonempty := by
        obtain ⟨z, hz⟩ := overlapNonempty
        exact ⟨pi₁.left ⟨z, hz.1⟩, ⟨⟨z, hz.1⟩, hz.2, rfl⟩⟩
      let imageNonempty₂ : (O₂ : Set Q₂).Nonempty := by
        obtain ⟨z, hz⟩ := overlapNonempty
        exact ⟨pi₂.left ⟨z, hz.2⟩, ⟨⟨z, hz.2⟩, hz.1, rfl⟩⟩
      let : IsIntegral Q₁ := geometric₁.1
      let : IsIntegral Q₂ := geometric₂.1
      let : PreirreducibleSpace (Over.mk q₁).left :=
        (show IrreducibleSpace Q₁ from inferInstance).toPreirreducibleSpace
      let : PreirreducibleSpace (Over.mk q₂).left :=
        (show IrreducibleSpace Q₂ from inferInstance).toPreirreducibleSpace
      let p : Scheme.PartialIso Q₁ Q₂ :=
        { source := O₁
          dense_source := open₁.dense imageNonempty₁
          target := O₂
          dense_target := open₂.dense imageNonempty₂
          iso := (Over.forget 𝐒).mapIso theta }
      (show Σ p' : Scheme.PartialIso Q₁ Q₂,
          {f : Q₁ ⤏ Q₂ // f = p'.toRationalMap ∧ p'.source = O₁ ∧ p'.target = O₂ ∧
            p'.IsOver q₁ q₂ ∧ (p'.source : Set Q₁).Nonempty ∧ (p'.target : Set Q₂).Nonempty ∧
            r₁ ≫ theta.hom.left = r₂ ∧ r₁ ≫ O₁.ι = f₁ ∧ r₂ ≫ O₂.ι = f₂}
        from ⟨p, p.toRationalMap, rfl, rfl, rfl, theta.hom.w,
          imageNonempty₁, imageNonempty₂, compatible,
          IsOpenImmersion.lift_fac _ _ _, IsOpenImmersion.lift_fac _ _ _⟩)
  let quotientOverlap : Σ geometry :
      (U : V.Opens) →
      (letI := ClosedPointAction.action v
        ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U) →
      ∀ {Q : Scheme} (q : Q ⟶ 𝐒), (Over.mk (U.ι ≫ v) ⟶ Over.mk q) → Prop,
          ∀ (U₁ U₂ : V.Opens)
          (nonempty₁ : (U₁ : Set V).Nonempty) (nonempty₂ : (U₂ : Set V).Nonempty)
          (stable₁ : letI := ClosedPointAction.action v
            ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U₁ → (u • x).val ∈ U₁)
          (stable₂ : letI := ClosedPointAction.action v
            ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U₂ → (u • x).val ∈ U₂)
          {Q₁ Q₂ : Scheme} (q₁ : Q₁ ⟶ 𝐒) (q₂ : Q₂ ⟶ 𝐒)
          (pi₁ : Over.mk (U₁.ι ≫ v) ⟶ Over.mk q₁)
          (pi₂ : Over.mk (U₂.ι ≫ v) ⟶ Over.mk q₂)
          (geometric₁ : geometry U₁ stable₁ q₁ pi₁)
          (geometric₂ : geometry U₂ stable₂ q₂ pi₂)
          (open₁ : IsOpen (pi₁.left '' {x : U₁.toScheme | x.val ∈ U₂}))
          (open₂ : IsOpen (pi₂.left '' {x : U₂.toScheme | x.val ∈ U₁})),
        let O₁ : Q₁.Opens := ⟨pi₁.left '' {x : U₁.toScheme | x.val ∈ U₂}, open₁⟩
        let O₂ : Q₂.Opens := ⟨pi₂.left '' {x : U₂.toScheme | x.val ∈ U₁}, open₂⟩
        let Z := U₁ ⊓ U₂
        let f₁ : Z.toScheme ⟶ Q₁ := V.homOfLE (show Z ≤ U₁ from inf_le_left) ≫ pi₁.left
        let f₂ : Z.toScheme ⟶ Q₂ := V.homOfLE (show Z ≤ U₂ from inf_le_right) ≫ pi₂.left
        let r₁ : Z.toScheme ⟶ O₁.toScheme := IsOpenImmersion.lift O₁.ι f₁ (by
          rintro _ ⟨z, rfl⟩
          rw [Scheme.Opens.range_ι]
          refine ⟨⟨z.val, z.property.1⟩, z.property.2, ?_⟩
          change pi₁.left ⟨z.val, z.property.1⟩ = pi₁.left (V.homOfLE _ z)
          apply congrArg pi₁.left
          exact Subtype.ext (V.homOfLE_apply (show Z ≤ U₁ from inf_le_left)
            (show Z from z)).symm)
        let r₂ : Z.toScheme ⟶ O₂.toScheme := IsOpenImmersion.lift O₂.ι f₂ (by
          rintro _ ⟨z, rfl⟩
          rw [Scheme.Opens.range_ι]
          refine ⟨⟨z.val, z.property.2⟩, z.property.1, ?_⟩
          change pi₂.left ⟨z.val, z.property.2⟩ = pi₂.left (V.homOfLE _ z)
          apply congrArg pi₂.left
          exact Subtype.ext (V.homOfLE_apply (show Z ≤ U₂ from inf_le_right)
            (show Z from z)).symm)
        ∀ (theta : Over.mk (O₁.ι ≫ q₁) ≅ Over.mk (O₂.ι ≫ q₂))
          (_compatible : r₁ ≫ theta.hom.left = r₂),
          Σ p' : Scheme.PartialIso Q₁ Q₂,
            {f : Q₁ ⤏ Q₂ // f = p'.toRationalMap ∧ p'.source = O₁ ∧ p'.target = O₂ ∧
              p'.IsOver q₁ q₂ ∧ (p'.source : Set Q₁).Nonempty ∧ (p'.target : Set Q₂).Nonempty ∧
              r₁ ≫ theta.hom.left = r₂ ∧ r₁ ≫ O₁.ι = f₁ ∧ r₂ ≫ O₂.ι = f₂} :=
    ⟨geometricQuotient, overlap⟩
  (@invariantFunctions.{0}, goodQuotient, quotientOverlap)

end

end HodgeAtoms
