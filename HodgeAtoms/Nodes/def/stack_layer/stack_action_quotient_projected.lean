module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.fibered_category_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
import Mathlib.Data.Fintype.Order
import HodgeAtoms.Nodes.«def».stack_layer.coherent_equivariant_maps_locally_small

@[expose] public section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped Bicategory MonObj

universe u

namespace HodgeAtoms.Stack

/-- The projection from equivariant torsor maps is fibred, with locally small strict fibres. -/
@[blueprint "stack_action_quotient_projected"]
theorem stackActionQuotientProjection_fiberedSmall {S : Scheme.{u}} (G : Grp (Over S))
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    (stackActionQuotientProjection G A).IsFibered ∧
      ∀ U, LocallySmall.{u} ((stackActionQuotientProjection G A).Fiber U) := by
  constructor
  · unfold stackActionQuotientProjection
    exact isFibered_comp _ _
  · intro U
    constructor
    intro x y
    have hloc : LocallySmall.{u}
        (CoherentEquivariantMaps G A ((torsorTotalSpace G).obj x.val.base)) :=
      coherentEquivariantMaps_locallySmall G A (fun V => X.property.1 V) _
    have hfib : ∀ β : x.val.base ⟶ y.val.base, Small.{u}
        (x.val.fiber ⟶ ((((torsorTotalSpace G).op ⋙
            coherentEquivariantMapsFunctor G A).toPseudofunctor.comp
          (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor').map β.op.toLoc).toFunctor.obj
            y.val.fiber) :=
      fun β => @LocallySmall.hom_small _ _ hloc _ _
    have hbase : Small.{u} (x.val.base ⟶ y.val.base) := inferInstance
    refine small_of_injective (f := fun φ : x ⟶ y =>
      (⟨φ.val.base, φ.val.fiber⟩ : Σ β : x.val.base ⟶ y.val.base,
        x.val.fiber ⟶ ((((torsorTotalSpace G).op ⋙
            coherentEquivariantMapsFunctor G A).toPseudofunctor.comp
          (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor').map β.op.toLoc).toFunctor.obj
            y.val.fiber)) ?_
    intro φ ψ h
    have hb : φ.val.base = ψ.val.base := congrArg Sigma.fst h
    have hf : HEq φ.val.fiber ψ.val.fiber := (Sigma.ext_iff.mp h).2
    apply Functor.Fiber.hom_ext
    change φ.val = ψ.val
    cases hφv : φ.val with
    | mk βφ μφ =>
      cases hψv : ψ.val with
      | mk βψ μψ =>
        rw [hφv, hψv] at hb hf
        dsimp only at hb hf
        subst hb
        have hμ : μφ = μψ := eq_of_heq hf
        subst hμ
        rfl

end HodgeAtoms.Stack
