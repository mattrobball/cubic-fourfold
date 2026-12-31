module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

variable {Q : StackInGroupoids.{u}}

local notation "tot" => Q.toSchPseudofunctor.CoGrothendieck
local notation "ringQ" => TauCeti.SheafOfModules.ringCatSheaf
  (StackBigFlatSite.structureSheaf Q.toSchPseudofunctor Q.isGroupoid)

set_option backward.isDefEq.respectTransparency false in
/-- A simultaneous character law for vertical automorphisms of one model
induces the same law for changes of marking on every isomorphic object. -/
theorem marked_section_transport {V : Scheme.{u}} {d : tot}
    (L : ℤ → StackFiniteLocallyFreeModule Q)
    (τ : ∀ n, (L n).carrier.val.obj (op d))
    (y z : Q.toSchPseudofunctor.obj ⟨op V⟩)
    (a : (⟨V,y⟩ : tot) ⟶ d) (α : (⟨V,z⟩ : tot) ⟶ d)
    (hα : α.base = a.base) :
    let Y : tot := ⟨V,y⟩
    let Z : tot := ⟨V,z⟩
    let scale := fun (δ : Y ⟶ Y) (t : Γ(V, ⊤)ˣ) =>
      ∀ n : ℤ, (L n).carrier.val.map δ.op ((L n).carrier.val.map a.op (τ n)) =
        (show (ringQ).obj.obj (op Y) from (t ^ n).val) • (L n).carrier.val.map a.op (τ n)
    let shift := fun (β : Z ⟶ d) (t : Γ(V, ⊤)ˣ) =>
      ∀ n : ℤ, (L n).carrier.val.map β.op (τ n) =
        (show (ringQ).obj.obj (op Z) from (t ^ n).val) • (L n).carrier.val.map α.op (τ n)
    (∀ δ : Y ⟶ Y, δ.base = 𝟙 V → ∃ t, (t = 1 → δ = 𝟙 Y) ∧ scale δ t) →
    (∀ t, ∃ δ : Y ⟶ Y, δ.base = 𝟙 V ∧ scale δ t) →
    (∀ β : Z ⟶ d, β.base = α.base → ∃ t, (t = 1 → β = α) ∧ shift β t) ∧
    (∀ t, ∃ β : Z ⟶ d, shift β t) := by
  intro Y Z scale shift h₁ h₂
  obtain ⟨u,hu,eu⟩ := StackBigFlatSite.factor_over _ Q.isGroupoid α a (𝟙 V)
    ((Category.id_comp _).trans hα.symm)
  have hc (n : ℤ) {x y w : tot} (f : x ⟶ y) (g : y ⟶ w)
      (s : (L n).carrier.val.obj (op w)) :
      (L n).carrier.val.map (f ≫ g).op s =
        (L n).carrier.val.map f.op ((L n).carrier.val.map g.op s) :=
    ConcreteCategory.congr_hom ((L n).carrier.val.presheaf.map_comp g.op f.op) s
  have transfer (δ : Y ⟶ Y) (t : Γ(V, ⊤)ˣ) (h : scale δ t) :
      shift (u ≫ δ ≫ a) t := by
    intro n
    rw [hc, hc, h n, ← eu, hc]
    refine ((L n).carrier.val.map_smul u.op
      (show (ringQ).obj.obj (op Y) from (t ^ n).val) _).trans ?_
    have hr : u.base.appTop.hom (t ^ n).val = (t ^ n).val := by
      rw [hu]
      exact ConcreteCategory.congr_hom (Scheme.Hom.id_appTop (X := V)) _
    let w : (L n).carrier.val.obj (op Z) :=
      (L n).carrier.val.map u.op ((L n).carrier.val.map a.op (τ n))
    exact congrArg (fun r : (ringQ).obj.obj (op Z) => r • w) hr
  constructor
  · intro β hb
    obtain ⟨v,hv,ev⟩ := StackBigFlatSite.factor_over _ Q.isGroupoid (𝟙 Y) u
      (𝟙 V) (by change 𝟙 V ≫ u.base = 𝟙 V; rw [hu, Category.id_comp])
    have uv : u ≫ v = 𝟙 Z := by
      obtain ⟨w,_,ew⟩ := StackBigFlatSite.factor_over _ Q.isGroupoid (𝟙 Z) v
        (𝟙 V) (by change 𝟙 V ≫ v.base = 𝟙 V; rw [hv, Category.id_comp])
      rw [← Category.id_comp u, ← ew, Category.assoc w v u, ev, Category.comp_id, ew]
    obtain ⟨δ,hδ,eδ⟩ := StackBigFlatSite.factor_over _ Q.isGroupoid (v ≫ β) a
      (𝟙 V) (by change 𝟙 V ≫ a.base = v.base ≫ β.base; rw [hv,hb,hα])
    obtain ⟨t,ht,h⟩ := h₁ δ hδ
    have eβ : β = u ≫ δ ≫ a := by rw [eδ, ← Category.assoc, uv, Category.id_comp]
    refine ⟨t, fun ht' => ?_, eβ.symm ▸ transfer δ t h⟩
    rw [eβ, ht ht', Category.id_comp, eu]
  · intro t
    obtain ⟨δ,_,h⟩ := h₂ t
    exact ⟨_, transfer δ t h⟩

end HodgeAtoms.Stack
