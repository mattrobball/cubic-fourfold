module

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.corner
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_map

/-!
# A cube with four Cartesian faces
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

section Cells

variable {D : Type*} [Category* D]

/-- The equation of the lift, solved for the first projection. -/
private theorem cube_cell_left {w x y z v : D} (a : w ≅ x) (r : x ≅ y) (g : y ≅ z) (g' : w ≅ v) (b : v ≅ z)
    (h : a.hom ≫ r.hom ≫ g.hom = g'.hom ≫ b.hom) :
    b.inv ≫ g'.inv ≫ a.hom = g.inv ≫ r.inv := by
  rw [Iso.inv_comp_eq, Iso.inv_comp_eq, ← Category.assoc, ← h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The equation of the lift, solved for the second projection. -/
private theorem cube_cell_right {w x y z v u : D} (a : w ≅ x) (r : x ≅ y) (g : y ≅ z) (g' : w ≅ v) (b : v ≅ z)
    (h : a.hom ≫ r.hom ≫ g.hom = g'.hom ≫ b.hom) (k : x ≅ u) (e : u ≅ y) (hr : r.hom = k.hom ≫ e.hom)
    (r' : z ≅ u) (hr' : r'.hom = g.inv ≫ e.inv) :
    a.inv ≫ g'.hom ≫ b.hom = k.hom ≫ r'.inv := by
  have h' : r'.inv = e.hom ≫ g.hom := by
    rw [← cancel_epi r'.hom, Iso.hom_inv_id, hr']
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  rw [Iso.inv_comp_eq, ← h, hr, h', Category.assoc]

end Cells

/-- A 2-cell between maps of stacks at a point, as an isomorphism. -/
private abbrev cellIsoAt {X Y : SchPseudofunctor.{u}} {a b : X ⟶ Y} (γ : a ≅ b)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.obj V) : (a.app V).toFunctor.obj x ≅ (b.app V).toFunctor.obj x :=
  ⟨cellAt γ.hom V x, cellAt γ.inv V x, congrArg (fun m => cellAt m V x) γ.hom_inv_id,
    congrArg (fun m => cellAt m V x) γ.inv_hom_id⟩

/-- Consider the cube with initial corner `P'` and final corner `Q` of which the edge `P' ⟶ Z` is missing.
If the two faces containing `P` and the two faces containing `Q'` which are given are 2-Cartesian, then
there is a map `P' ⟶ Z` which makes both remaining faces 2-Cartesian. -/
theorem exists_isTwoCartesian_cube {P' P M' M Z X Q' Q : StackInGroupoids.{u}}
    {κ : StackInGroupoids.Hom P' P} {c' : StackInGroupoids.Hom P' M'}
    {c : StackInGroupoids.Hom P M} {m : StackInGroupoids.Hom M' M}
    {p : StackInGroupoids.Hom P X} {t : StackInGroupoids.Hom M Q} {s : StackInGroupoids.Hom X Q}
    {t' : StackInGroupoids.Hom M' Q'} {q : StackInGroupoids.Hom Q' Q}
    {s' : StackInGroupoids.Hom Z Q'} {i : StackInGroupoids.Hom Z X}
    (cover : IsTwoCartesian κ c' c m) (target : IsTwoCartesian c p t s)
    (base : IsTwoCartesian s' i q s) (mixed : IsTwoCartesian t' m q t) :
    ∃ p' : StackInGroupoids.Hom P' Z,
      IsTwoCartesian c' p' t' s' ∧ IsTwoCartesian κ p' p i := by
  obtain ⟨γ₁, h₁⟩ := exists_twoCartesianCell cover
  obtain ⟨γ₂, h₂⟩ := exists_twoCartesianCell target
  obtain ⟨γ₃, h₃⟩ := exists_twoCartesianCell base
  obtain ⟨γ₄, h₄⟩ := exists_twoCartesianCell mixed
  obtain ⟨ρ, hρ, eρ⟩ := withCell_paste_components h₄ (withCell_symm h₁)
  obtain ⟨σ, hσ, eσ⟩ := withCell_paste_components (withCell_symm h₂) h₁
  obtain ⟨p', α, β, hp⟩ := exists_lift_of_withCell h₃ _ _
    (ρ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) κ γ₂ ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) κ p s).symm)
  have key (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : P'.toSchPseudofunctor.obj V) :
      (q.app V).toFunctor.map (cellAt α.hom V x) ≫ cellAt ρ.hom V x ≫
          cellAt γ₂.hom V ((κ.app V).toFunctor.obj x) =
        cellAt γ₃.hom V ((p'.app V).toFunctor.obj x) ≫ (s.app V).toFunctor.map (cellAt β.hom V x) := by
    refine Eq.trans ?_ (hp V x)
    refine congrArg (_ ≫ ·) ?_
    change _ = cellAt ρ.hom V x ≫ cellAt γ₂.hom V ((κ.app V).toFunctor.obj x) ≫ 𝟙 _
    rw [Category.comp_id]
  refine ⟨p', isTwoCartesian_of_withCell (withCell_cancel h₃ (withCell_symm hσ) γ₄.hom β.hom α.symm ?_),
    isTwoCartesian_of_withCell (withCell_cancel (withCell_symm h₃) (withCell_symm hρ) γ₂.inv α.hom β.symm ?_)⟩
  · intro V x
    exact cube_cell_right ((q.app V).toFunctor.mapIso (cellIsoAt α V x)) (cellIsoAt ρ V x)
      (cellIsoAt γ₂ V ((κ.app V).toFunctor.obj x)) (cellIsoAt γ₃ V ((p'.app V).toFunctor.obj x))
      ((s.app V).toFunctor.mapIso (cellIsoAt β V x)) (key V x)
      (cellIsoAt γ₄ V ((c'.app V).toFunctor.obj x)) ((t.app V).toFunctor.mapIso (cellIsoAt γ₁ V x).symm)
      (eρ V x) (cellIsoAt σ V x) (eσ V x)
  · intro V x
    exact cube_cell_left ((q.app V).toFunctor.mapIso (cellIsoAt α V x)) (cellIsoAt ρ V x)
      (cellIsoAt γ₂ V ((κ.app V).toFunctor.obj x)) (cellIsoAt γ₃ V ((p'.app V).toFunctor.obj x))
      ((s.app V).toFunctor.mapIso (cellIsoAt β V x)) (key V x)

end HodgeAtoms.Stack
