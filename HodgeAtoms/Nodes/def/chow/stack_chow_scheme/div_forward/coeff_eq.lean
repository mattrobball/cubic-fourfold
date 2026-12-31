module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_div
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.genericPointEvaluation
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.ord_atlas_eq
import HodgeAtoms.Nodes.«def».chow.stack_div.api
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model

/-! # The stack principal coefficient agrees with the scheme principal cycle

Step of `def.chow.stack_chow_scheme.div_forward`: for a point `ξ` of `|h_U|` of height
`n + 1`, a unit `f` of `R(ξ)`, a reduced-closure presentation `i : W ⟶ U`, and the
function-field identification whose inverse is evaluation at the generic-point representative,
the coefficient of the principal cycle of `e.symm f` at `y` equals the stack principal
coefficient at the image of `y` in `|h_U|`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a field `k`, a scheme `U` locally of finite type over `k`, an integer `n`, and a point
`ξ` of `|h_U|` of height `n + 1`, let `i : W ⟶ U` be the reduced closure of `ξ`: an integral
locally Noetherian closed subscheme with generic point of height `n + 1` whose generic point
represents `ξ` and whose image in `|h_U|` is the closure of `{ξ}`. If the inverse of
`e : K(W) ≃+* R(ξ)` is evaluation at the generic-point representative, then for every unit `f`
of `R(ξ)` and point `y` of `U`, the coefficient at `y` of the pushforward along `i` of the scheme
principal cycle of `e.symm f` equals the stack principal coefficient of `f` at the image of `y`
under the identity of `h_U`. -/
@[blueprint "def.chow.stack_chow_scheme.div_forward.coeff_eq"]
theorem div_forward_coeff_eq (k : Type u) [Field k] (U : Scheme.{u})
    [U.Over (Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))] [IsLocallyNoetherian U]
    (n : ℤ) (ξ : StackPoints (schemeStack U))
    (hξ : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints (schemeStack U))) ξ = m ∧
      (m : ℤ) = n + 1) (f : (functionField (schemeStack U) ξ)ˣ)
    (W : Scheme.{u}) (i : W ⟶ U) [IsIntegral W] [IsLocallyNoetherian W]
    [AlgebraicGeometry.IsClosedImmersion i]
    (hW : genericPoint W ∈ Chow.pointsOfDimension W (n + 1))
    (hξi : StackPoints.ofScheme (schemeStackMap i) (genericPoint W) = ξ)
    (hclosure : closure {ξ} = Set.range (StackPoints.ofScheme (schemeStackMap i)))
    (hξW : ∀ t : Spec W.functionField,
      StackPoints.ofObj
        (((schemeStackMap i).app (.mk (op (Spec W.functionField)))).toFunctor.obj
          (show (schemeStack W).toSchPseudofunctor.obj (.mk (op (Spec W.functionField))) from
            ⟨⟨W.fromSpecStalk (genericPoint W)⟩⟩)) t = ξ)
    (e : W.functionField ≃+* (functionField (schemeStack U) ξ))
    (he : e.symm.toRingHom =
      genericPointEvaluation (schemeStack U) ξ W (schemeStackMap i) hξW) (y : U) :
    AlgebraicCycle.map i height height
        (AlgebraicCycle.div (Units.map e.symm.toMonoidHom f)) y =
      div (schemeStack U) ξ f (StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) y) := by
  by_cases hmodel : ∃ (K : Type u) (hK : Field K),
      letI := hK
      ∃ (Y : StackOver (Spec (CommRingCat.of K))) (ζ : StackPoints Y.X)
        (k : ℤ) (Wm : HodgeAtoms.Stack.IntegralSubstack.IntegralClosedSubstack Y),
        (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) =
          ⟨schemeStack U, ξ⟩ ∧
        0 ≤ k ∧
        Wm.dimension =
          (if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥) ∧
        ∃ (U₀ : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U₀) Wm.W.toStack),
          IsRepresentableWith (HoldsViaSome @Etale) t ∧
          IsRepresentableWith (HoldsViaSome @Surjective) t ∧
          closure {ζ} = Set.range (StackPoints.ofScheme
            (t.vcomp (ClosedSubstack.inclusionOver Y Wm.W).left))
  · obtain ⟨K, hK, Y, ζ, k, Wm, hY, hk, hW, hζ⟩ := hmodel
    have hmodel' : ∃ (K : Type u) (hK : Field K),
        letI := hK
        ∃ (Y : StackOver (Spec (CommRingCat.of K))) (ζ : StackPoints Y.X)
          (k : ℤ) (Wm : HodgeAtoms.Stack.IntegralSubstack.IntegralClosedSubstack Y),
          (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) =
            ⟨schemeStack U, ξ⟩ ∧
          (IsDeligneMumford Y.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack Y) ∧
          0 ≤ k ∧
          Wm.dimension =
            (if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥) ∧
          ∃ (U₀ : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U₀) Wm.W.toStack),
            IsRepresentableWith (HoldsViaSome @Etale) t ∧
            IsRepresentableWith (HoldsViaSome @Surjective) t ∧
            closure {ζ} = Set.range (StackPoints.ofScheme
              (t.vcomp (ClosedSubstack.inclusionOver Y Wm.W).left)) :=
      ⟨K, hK, Y, ζ, k, Wm, hY,
        ⟨Wm.isDeligneMumford, Wm.isSeparated, Wm.isFiniteType⟩, hk, hW, hζ⟩
    rw [← div_forward_coeff_eq_ordAtlas_eq U ξ f W i hξi hclosure hξW e he y,
      div_forward_coeff_eq_div_eq_ordAtlas_model U ξ f y hmodel']
  · rw [← div_forward_coeff_eq_ordAtlas_eq U ξ f W i hξi hclosure hξW e he y,
      div_forward_coeff_eq_div_eq_ordAtlas_no_model U ξ f y hmodel]

end HodgeAtoms.Stack
