module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import StacksCore.CategoryTheory.FiberedInGroupoids
import Mathlib.CategoryTheory.FiberedCategory.Cartesian
import StacksCore.CategoryTheory.FiberedInGroupoidsEquiv

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Two functors from a category with a terminal object `T` into a category fibred in groupoids,
sending each morphism to a lift of its image under `p𝒜`, which are vertically isomorphic at `T`,
are vertically isomorphic. -/
@[blueprint "vertical_iso_of_terminal"]
theorem exists_verticalIso_of_isTerminal {𝒞 : Type*} [Category 𝒞] {𝒜 : Type*}
    [Category 𝒜] {𝒮 : Type*} [Category 𝒮] {p𝒜 : 𝒜 ⥤ 𝒞} {p : 𝒮 ⥤ 𝒞}
    (hp : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p)) {F G : 𝒜 ⥤ 𝒮}
    (hF : ∀ {a b : 𝒜} (k : a ⟶ b), p.IsHomLift (p𝒜.map k) (F.map k))
    (hG : ∀ {a b : 𝒜} (k : a ⟶ b), p.IsHomLift (p𝒜.map k) (G.map k))
    {T : 𝒜} (hT : Limits.IsTerminal T)
    (θ₀ : F.obj T ⟶ G.obj T) (hθ₀ : p.IsHomLift (𝟙 (p𝒜.obj T)) θ₀) :
    ∃ θ : F ≅ G, ∀ a, p.IsHomLift (𝟙 (p𝒜.obj a)) (θ.hom.app a) := by
  have hFk : ∀ a, p.IsHomLift (p𝒜.map (hT.from a)) (F.map (hT.from a) ≫ θ₀) := fun a => by
    have := hF (hT.from a)
    infer_instance
  have hGc : ∀ a, p.IsStronglyCartesian (p𝒜.map (hT.from a)) (G.map (hT.from a)) := fun a => by
    have := hG (hT.from a)
    exact hp.isStronglyCartesian_homLift _ _
  let θa : ∀ a, F.obj a ⟶ G.obj a := fun a => by
    have := hGc a
    have := hFk a
    exact Functor.IsStronglyCartesian.map p (p𝒜.map (hT.from a)) (G.map (hT.from a))
      (g := 𝟙 (p𝒜.obj a)) (Category.id_comp _).symm (F.map (hT.from a) ≫ θ₀)
  have hθa : ∀ a, p.IsHomLift (𝟙 (p𝒜.obj a)) (θa a) := fun a => by
    have := hGc a
    have := hFk a
    exact Functor.IsStronglyCartesian.map_isHomLift _ _ _ _ _
  have hfac : ∀ a, θa a ≫ G.map (hT.from a) = F.map (hT.from a) ≫ θ₀ := fun a => by
    have := hGc a
    have := hFk a
    exact Functor.IsStronglyCartesian.fac _ _ _ _ _
  have nat : ∀ {a b : 𝒜} (g : a ⟶ b), F.map g ≫ θa b = θa a ≫ G.map g := by
    intro a b g
    have := hGc b
    have := hθa a
    have := hθa b
    have := hF g
    have := hG g
    refine Functor.IsStronglyCartesian.ext p (p𝒜.map (hT.from b)) (G.map (hT.from b))
      (p𝒜.map g) ?_
    rw [Category.assoc, hfac, Category.assoc, ← G.map_comp, hT.hom_ext (g ≫ hT.from b)
      (hT.from a), hfac, ← Category.assoc, ← F.map_comp, hT.hom_ext (g ≫ hT.from b) (hT.from a)]
  have hiso : ∀ a, IsIso (θa a) := fun a => by
    have := hθa a
    have := hp.isStronglyCartesian_homLift (𝟙 (p𝒜.obj a)) (θa a)
    exact Functor.IsStronglyCartesian.isIso_of_base_isIso p (𝟙 (p𝒜.obj a)) (θa a)
  let θ : F ⟶ G := { app := θa, naturality := fun _ _ g => nat g }
  have : IsIso θ := NatIso.isIso_of_isIso_app θ
  exact ⟨asIso θ, hθa⟩

end HodgeAtoms.Stack
