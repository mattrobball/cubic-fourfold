module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import all HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
import all HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Actual-arrow form of `toCatFiberedInGroupoids_exists_isHomLift_id_iff`: for objects
`x, y` of the fibre over `T`, morphisms `x ⟶ y` are in bijection with arrows over
`𝟙 T` between the canonical total objects, the forward arrow being
`⟨𝟙 T, θ ≫ (mapId).inv.app y⟩` and every vertical arrow being so obtained from its
unique preimage under the bijection. -/
@[blueprint "toCatFiberedInGroupoids_homLift_id_equiv"]
theorem toCatFiberedInGroupoids_homLift_id_equiv
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {𝒳 : StackOver S}
    {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (x y : 𝒳.X.toSchPseudofunctor.obj (.mk (Opposite.op T.left.obj)))
    (hx : 𝒳.str x = T.hom.hom) (hy : 𝒳.str y = T.hom.hom) :
    ∃ e : (x ⟶ y) ≃ { φ : toCatFiberedInGroupoidsObj B S hS ⟨⟨T, x⟩, hx⟩ ⟶
        toCatFiberedInGroupoidsObj B S hS ⟨⟨T, y⟩, hy⟩ //
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 T) φ },
      (∀ θ : x ⟶ y, (e θ).1 =
        (toCatFiberedInGroupoids_hom_eq B S hS).mpr
          (show ToBigFppfHom ⟨⟨T, x⟩, hx⟩ ⟨⟨T, y⟩, hy⟩ from
            ⟨𝟙 T, θ ≫ (Cat.Hom.toNatIso
              (𝒳.X.toSchPseudofunctor.mapId (.mk (Opposite.op T.left.obj)))).inv.app y⟩)) ∧
      ∀ (φ : toCatFiberedInGroupoidsObj B S hS ⟨⟨T, x⟩, hx⟩ ⟶
          toCatFiberedInGroupoidsObj B S hS ⟨⟨T, y⟩, hy⟩)
        (hφ : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 T) φ),
        φ = (toCatFiberedInGroupoids_hom_eq B S hS).mpr
          (show ToBigFppfHom ⟨⟨T, x⟩, hx⟩ ⟨⟨T, y⟩, hy⟩ from
            ⟨𝟙 T, (e.symm ⟨φ, hφ⟩) ≫ (Cat.Hom.toNatIso
              (𝒳.X.toSchPseudofunctor.mapId (.mk (Opposite.op T.left.obj)))).inv.app y⟩) := by
  let f : (x ⟶ y) → { φ : toCatFiberedInGroupoidsObj B S hS ⟨⟨T, x⟩, hx⟩ ⟶
        toCatFiberedInGroupoidsObj B S hS ⟨⟨T, y⟩, hy⟩ //
      (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 T) φ } := fun θ =>
    ⟨show ToBigFppfHom ⟨⟨T, x⟩, hx⟩ ⟨⟨T, y⟩, hy⟩ from
      ⟨𝟙 T, θ ≫ (Cat.Hom.toNatIso
        (𝒳.X.toSchPseudofunctor.mapId (.mk (Opposite.op T.left.obj)))).inv.app y⟩, by
      refine IsHomLift.of_fac' (toCatFiberedInGroupoids B S hS 𝒳).val.p (𝟙 T) _ rfl rfl ?_
      simp only [Category.id_comp]
      rfl⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · -- injectivity: read the fibre component and cancel `(mapId).inv.app y`
      rintro θ₁ θ₂ h
      have h2 : (show ToBigFppfHom ⟨⟨T, x⟩, hx⟩ ⟨⟨T, y⟩, hy⟩ from
          ⟨𝟙 T, θ₁ ≫ (Cat.Hom.toNatIso
            (𝒳.X.toSchPseudofunctor.mapId (.mk (Opposite.op T.left.obj)))).inv.app y⟩) =
        (show ToBigFppfHom ⟨⟨T, x⟩, hx⟩ ⟨⟨T, y⟩, hy⟩ from
          ⟨𝟙 T, θ₂ ≫ (Cat.Hom.toNatIso
            (𝒳.X.toSchPseudofunctor.mapId (.mk (Opposite.op T.left.obj)))).inv.app y⟩) :=
        congrArg Subtype.val h
      have hf : θ₁ ≫ (Cat.Hom.toNatIso
          (𝒳.X.toSchPseudofunctor.mapId (.mk (Opposite.op T.left.obj)))).inv.app y =
        θ₂ ≫ (Cat.Hom.toNatIso
          (𝒳.X.toSchPseudofunctor.mapId (.mk (Opposite.op T.left.obj)))).inv.app y := by
        injection h2 with _ hf
      calc θ₁ = (θ₁ ≫ (Cat.Hom.toNatIso
              (𝒳.X.toSchPseudofunctor.mapId (.mk (Opposite.op T.left.obj)))).inv.app y) ≫
            (Cat.Hom.toNatIso
              (𝒳.X.toSchPseudofunctor.mapId (.mk (Opposite.op T.left.obj)))).hom.app y := by
            simp [Category.assoc]
        _ = (θ₂ ≫ (Cat.Hom.toNatIso
              (𝒳.X.toSchPseudofunctor.mapId (.mk (Opposite.op T.left.obj)))).inv.app y) ≫
            (Cat.Hom.toNatIso
              (𝒳.X.toSchPseudofunctor.mapId (.mk (Opposite.op T.left.obj)))).hom.app y := by
            rw [hf]
        _ = θ₂ := by
            simp [Category.assoc]
    · -- surjectivity: eliminate the base equality, then read off `fib ≫ (mapId).hom.app y`
      rintro ⟨φ, hφ⟩
      have := hφ
      cases φ with
      | mk b fib =>
        have hb : b = 𝟙 T := by
          have h := IsHomLift.fac' (toCatFiberedInGroupoids B S hS 𝒳).val.p (𝟙 T)
            (show toCatFiberedInGroupoidsObj B S hS ⟨⟨T, x⟩, hx⟩ ⟶
              toCatFiberedInGroupoidsObj B S hS ⟨⟨T, y⟩, hy⟩ from ⟨b, fib⟩)
          have hd : IsHomLift.domain_eq (toCatFiberedInGroupoids B S hS 𝒳).val.p (𝟙 T)
              (show toCatFiberedInGroupoidsObj B S hS ⟨⟨T, x⟩, hx⟩ ⟶
                toCatFiberedInGroupoidsObj B S hS ⟨⟨T, y⟩, hy⟩ from ⟨b, fib⟩) = rfl := rfl
          have hc : IsHomLift.codomain_eq (toCatFiberedInGroupoids B S hS 𝒳).val.p (𝟙 T)
              (show toCatFiberedInGroupoidsObj B S hS ⟨⟨T, x⟩, hx⟩ ⟶
                toCatFiberedInGroupoidsObj B S hS ⟨⟨T, y⟩, hy⟩ from ⟨b, fib⟩) = rfl := rfl
          rw [hd, hc] at h
          simp only [Category.id_comp] at h
          exact h
        subst hb
        refine ⟨fib ≫ (Cat.Hom.toNatIso
          (𝒳.X.toSchPseudofunctor.mapId (.mk (Opposite.op T.left.obj)))).hom.app y, ?_⟩
        apply Subtype.ext
        show (show ToBigFppfHom ⟨⟨T, x⟩, hx⟩ ⟨⟨T, y⟩, hy⟩ from
            ⟨𝟙 T, (fib ≫ (Cat.Hom.toNatIso
              (𝒳.X.toSchPseudofunctor.mapId (.mk (Opposite.op T.left.obj)))).hom.app y) ≫
              (Cat.Hom.toNatIso
                (𝒳.X.toSchPseudofunctor.mapId (.mk (Opposite.op T.left.obj)))).inv.app y⟩) =
          (show ToBigFppfHom ⟨⟨T, x⟩, hx⟩ ⟨⟨T, y⟩, hy⟩ from ⟨𝟙 T, fib⟩)
        refine ToBigFppfHom.ext rfl ?_
        show (fib ≫ (Cat.Hom.toNatIso
              (𝒳.X.toSchPseudofunctor.mapId (.mk (Opposite.op T.left.obj)))).hom.app y) ≫
            (Cat.Hom.toNatIso
              (𝒳.X.toSchPseudofunctor.mapId (.mk (Opposite.op T.left.obj)))).inv.app y =
          fib ≫ eqToHom rfl
        exact ((Category.assoc fib _ _).trans
          ((congrArg (fun k => fib ≫ k)
            (Iso.hom_inv_id_app (Cat.Hom.toNatIso
              (𝒳.X.toSchPseudofunctor.mapId (.mk (Opposite.op T.left.obj)))) y)).trans
            (Category.comp_id fib))).trans (Category.comp_id fib).symm
  refine ⟨Equiv.ofBijective f hf, ?_, ?_⟩
  · -- forward formula
    intro θ
    rfl
  · -- every vertical arrow is the forward arrow of its preimage
    intro φ hφ
    have h2 := congrArg Subtype.val
      (Equiv.apply_symm_apply (Equiv.ofBijective f hf) ⟨φ, hφ⟩)
    exact h2.symm

/-- Reading back an arrow between the canonical total objects preserves its fibre component. -/
theorem toCatFiberedInGroupoidsToObj_map_fiber_heq
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 : StackOver S} {a b : ToBigFppfObj B S hS 𝒳} (f : ToBigFppfHom a b) :
    HEq ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map
      ((toCatFiberedInGroupoids_hom_eq B S hS (a := a) (b := b)).mpr f)).fiber
      f.fiber := by
  rfl

end HodgeAtoms.Stack.StacksBridge
