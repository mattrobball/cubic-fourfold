module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
public import HodgeAtoms.Nodes.Concepts.torsor_total_projection
public import Mathlib.CategoryTheory.Adjunction.Basic
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.pointed_lift

public section
open CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The trivial torsor functor is left adjoint to the total space functor.
The hom equivalence evaluates a map at the unit section. -/
theorem trivialTorsorAdjunction {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] :
    let L := trivialTorsorFunctor G
    let R := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let B := Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S)))
    let e : L ⋙ B ≅ 𝟭 _ := eqToIso (trivialTorsorFunctor_forget G)
    ∃ a : L ⊣ R, ∀ U y (φ : L.obj U ⟶ y),
      a.homEquiv U y φ = e.inv.app U ≫ (trivialTorsorPointedFamily G).sec U ≫ R.map φ := by
  intro L R B e
  let s := trivialTorsorPointedFamily G
  let eval (U : Over S) (y : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
      (φ : L.obj U ⟶ y) := e.inv.app U ≫ s.sec U ≫ R.map φ
  have bij (U y) : Function.Bijective (eval U y) := by
    have h (φ : L.obj U ⟶ y) : eval U y φ ≫ y.fiber.π = e.inv.app U ≫ B.map φ := by
      dsimp only [eval]
      rw [Category.assoc, Category.assoc]
      have hp : R.map φ ≫ y.fiber.π = (L.obj U).fiber.π ≫ B.map φ :=
        (torsorTotalProjection G).naturality φ
      rw [hp, ← Category.assoc (s.sec U), s.sec_π, Category.id_comp]
    constructor
    · intro φ ψ hh
      have hb := (cancel_epi (e.inv.app U)).1 ((h φ).symm.trans
        ((congrArg (· ≫ y.fiber.π) hh).trans (h ψ)))
      have ht : s.sec U ≫ R.map φ = s.sec U ≫ R.map ψ := (cancel_epi (e.inv.app U)).1 hh
      have hu := torsorTotalPointedLift G (x := L.obj U) (y := y) (s.sec U) (s.sec_π U)
        (B.map ψ) (s.sec U ≫ R.map ψ)
        (by rw [Category.assoc, show R.map ψ ≫ y.fiber.π = (L.obj U).fiber.π ≫ B.map ψ from
          (torsorTotalProjection G).naturality ψ, ← Category.assoc, s.sec_π, Category.id_comp])
      exact hu.unique ⟨hb, ht⟩ ⟨rfl, rfl⟩
    · intro t
      obtain ⟨φ, ⟨_, ht⟩, _⟩ := torsorTotalPointedLift G (x := L.obj U) (y := y)
        (s.sec U) (s.sec_π U) _ (e.hom.app U ≫ t) rfl
      refine ⟨φ, ?_⟩
      exact (congrArg (e.inv.app U ≫ ·) ht).trans (Iso.inv_hom_id_app_assoc e U t)
  let E := fun U y => Equiv.ofBijective (eval U y) (bij U y)
  suffices h : ∃ a : Adjunction.CoreHomEquiv L R, a.homEquiv = E by
    obtain ⟨a, ha⟩ := h
    refine ⟨Adjunction.mkOfHomEquiv a, ?_⟩
    rw [Adjunction.mkOfHomEquiv_homEquiv, ha]
    intro U y φ
    rfl
  refine ⟨⟨E, ?_, ?_⟩, rfl⟩
  · intro U V y f g
    apply (E U y).injective
    refine ((E U y).apply_symm_apply (f ≫ g)).trans ?_
    let m := (E V y).symm g
    change f ≫ g = e.inv.app U ≫ s.sec U ≫ R.map (L.map f ≫ m)
    have hs : s.sec U ≫ R.map (L.map f) = B.map (L.map f) ≫ s.sec V := s.sec_map f
    have he : e.inv.app U ≫ B.map (L.map f) = f ≫ e.inv.app V := (e.inv.naturality f).symm
    rw [R.map_comp, ← Category.assoc (s.sec U), hs, Category.assoc (B.map (L.map f)), ← Category.assoc (e.inv.app U), he]
    simp only [Category.assoc]
    exact congrArg (f ≫ ·) ((E V y).apply_symm_apply g).symm
  · intro U y z f g
    change e.inv.app U ≫ s.sec U ≫ R.map (f ≫ g) = (e.inv.app U ≫ s.sec U ≫ R.map f) ≫ R.map g
    rw [R.map_comp, Category.assoc, Category.assoc]

end HodgeAtoms.Stack
