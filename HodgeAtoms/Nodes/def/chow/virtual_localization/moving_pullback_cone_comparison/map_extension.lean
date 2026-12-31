module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoverDenseSheafifyLocal

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w v v' u u'

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (T : C ⥤ D)
  {R : Dᵒᵖ ⥤ RingCat.{w}} {M N : PresheafOfModules.{w} R}

/-- A map of restrictions along `T` commutes with every arrow between images of `T` as soon as
each such arrow is, up to an isomorphism of `C` at its source and an arrow of `C` at its target,
an arrow with which the map commutes. -/
theorem restriction_naturality_of_factorization
    (φ : (PresheafOfModules.pushforward₀ T R).obj M ⟶ (PresheafOfModules.pushforward₀ T R).obj N)
    {x y : C} (k : T.obj x ⟶ T.obj y)
    (h : ∃ (x' y' : C) (α : x' ⟶ x) (β : y' ⟶ y)
      (c : T.obj x' ⟶ T.obj y'), IsIso α ∧ T.map α ≫ k = c ≫ T.map β ∧
        ∀ z : M.obj (op (T.obj y')),
          φ.app (op x') (M.map c.op z) = N.map c.op (φ.app (op y') z))
    (z : M.obj (op (T.obj y))) :
    φ.app (op x) (M.map k.op z) = N.map k.op (φ.app (op y) z) := by
  have comp (P : PresheafOfModules.{w} R) {a b c : D} (f : a ⟶ b) (g : b ⟶ c)
      (z : P.obj (op c)) : P.map (f ≫ g).op z = P.map f.op (P.map g.op z) :=
    ConcreteCategory.congr_hom (P.presheaf.map_comp g.op f.op) z
  obtain ⟨x', y', α, β, c, hα, hk, hc⟩ := h
  have hinj : Function.Injective fun z => N.map (T.map α).op z := by
    refine Function.LeftInverse.injective (g := fun z => N.map (T.map (inv α)).op z) fun z => ?_
    refine (comp N (T.map (inv α)) (T.map α) z).symm.trans ?_
    rw [← T.map_comp, IsIso.inv_hom_id, T.map_id]
    exact ConcreteCategory.congr_hom (N.presheaf.map_id _) z
  refine hinj ?_
  calc N.map (T.map α).op (φ.app (op x) (M.map k.op z))
    _ = φ.app (op x') (M.map (T.map α).op (M.map k.op z)) :=
      (PresheafOfModules.naturality_apply φ α.op _).symm
    _ = φ.app (op x') (M.map c.op (M.map (T.map β).op z)) := by
      rw [← comp M (T.map α) k z, hk, comp M c (T.map β) z]
    _ = N.map c.op (φ.app (op y') (M.map (T.map β).op z)) := hc _
    _ = N.map c.op (N.map (T.map β).op (φ.app (op y) z)) :=
      congrArg (fun z => N.map c.op z) (PresheafOfModules.naturality_apply φ β.op z)
    _ = N.map (T.map α).op (N.map k.op (φ.app (op y) z)) := by
      rw [← comp N (T.map α) k, hk, comp N c (T.map β)]

/-- A map of restrictions along `T` which commutes with every arrow between images of `T` comes
from a map on `D`, when the images of `T` cover and the target is a sheaf. -/
theorem exists_presheafMap_of_restriction (K : GrothendieckTopology D)
    [(inducedFunctor T.obj).IsCoverDense K] (hN : Presheaf.IsSheaf K N.presheaf)
    (φ : (PresheafOfModules.pushforward₀ T R).obj M ⟶ (PresheafOfModules.pushforward₀ T R).obj N)
    (h : ∀ (x y : C) (k : T.obj x ⟶ T.obj y) (z : M.obj (op (T.obj y))),
      φ.app (op x) (M.map k.op z) = N.map k.op (φ.app (op y) z)) :
    ∃ ψ : M ⟶ N, (PresheafOfModules.pushforward₀ T R).map ψ = φ := by
  let u : (PresheafOfModules.pushforward₀ (inducedFunctor T.obj) R).obj M ⟶
      (PresheafOfModules.pushforward₀ (inducedFunctor T.obj) R).obj N :=
    { app := fun x => φ.app (op x.unop)
      naturality := fun {x y} k =>
        ModuleCat.hom_ext (LinearMap.ext fun z => h y.unop x.unop k.unop.hom z) }
  obtain ⟨ψ, hψ⟩ := (Stacks.PresheafOfModules.bijective_pushforward₀_map (K := K)
    (G := inducedFunctor T.obj) (M := M) hN).2 u
  exact ⟨ψ, PresheafOfModules.hom_ext fun x => congrArg (fun f => f.app (op x.unop)) hψ⟩

/-- Maps into a sheaf that agree on the images of `T` agree. -/
theorem presheafMap_ext_of_restriction (K : GrothendieckTopology D)
    [(inducedFunctor T.obj).IsCoverDense K] (hN : Presheaf.IsSheaf K N.presheaf)
    {ψ ψ' : M ⟶ N} (h : (PresheafOfModules.pushforward₀ T R).map ψ =
      (PresheafOfModules.pushforward₀ T R).map ψ') : ψ = ψ' :=
  (Stacks.PresheafOfModules.bijective_pushforward₀_map (K := K)
    (G := inducedFunctor T.obj) (M := M) hN).1
    (PresheafOfModules.hom_ext fun x => congrArg (fun f => f.app (op x.unop)) h)

end HodgeAtoms.Stack
