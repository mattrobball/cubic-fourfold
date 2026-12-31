module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- An isomorphism in the fibre over `T` between the bridge objects of two objects of `𝒳`
over `T` is the same as an isomorphism of those objects of `𝒳` (the fibres are groupoids, so
the vertical arrow given by the bridge API lemma is invertible there). -/
@[blueprint "def.stack_layer.stacks_bridge.fiber_iso_to_cat_fibered_in_groupoids_iff"]
theorem fiberIso_toCatFiberedInGroupoidsObj_iff
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 : StackOver S} {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (a₁ a₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (Opposite.op T.left.obj)))
    (ha₁ : 𝒳.str a₁ = T.hom.hom) (ha₂ : 𝒳.str a₂ = T.hom.hom) :
    Nonempty ((Functor.Fiber.mk
        (a := toCatFiberedInGroupoidsObj B S hS (⟨⟨T, a₁⟩, ha₁⟩ : ToBigFppfObj B S hS 𝒳))
        (toCatFiberedInGroupoids_p_obj B S hS _) :
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber T) ≅
      (Functor.Fiber.mk
        (a := toCatFiberedInGroupoidsObj B S hS (⟨⟨T, a₂⟩, ha₂⟩ : ToBigFppfObj B S hS 𝒳))
        (toCatFiberedInGroupoids_p_obj B S hS _) :
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber T)) ↔
      Nonempty (a₁ ≅ a₂) := by
  constructor
  · rintro ⟨e⟩
    exact (toCatFiberedInGroupoids_exists_isHomLift_id_iff B S hS a₁ a₂ ha₁ ha₂).mp
      ⟨e.hom.val, e.hom.property⟩
  · rintro ⟨i⟩
    obtain ⟨φ, hφ⟩ :=
      (toCatFiberedInGroupoids_exists_isHomLift_id_iff B S hS a₁ a₂ ha₁ ha₂).mpr ⟨i⟩
    have : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 T) φ := hφ
    have : IsGroupoid ((toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber T) :=
      (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids.fiber_isGroupoid T
    exact ⟨asIso (Functor.Fiber.homMk _ T φ)⟩

end HodgeAtoms.Stack.StacksBridge
