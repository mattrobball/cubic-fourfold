module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_action_comparison_maps
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.of_slice_helpers
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open Pseudofunctor.CoGrothendieck (map)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "RingOnSchemes(" B ")" =>
  (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf B)).obj

/-- Over the slice stack, the native scalar product is classified by its regular function. -/
theorem scalarProdSnd_coordinates {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}) :
    let Q := map (scalarProdSnd (RingOnSchemes(Base)) F)
    let d := fun b : (scalarProdPseudofunctor (RingOnSchemes(Base)) F).CoGrothendieck =>
      b.fiber.1.as.down
    Q.Faithful ∧
    (∀ {a b} (f : Q.obj a ⟶ Q.obj b),
      f.base.left.appTop (d b) = d a ↔ ∃ g : a ⟶ b, Q.map g = f) ∧
    ∀ (y : F.CoGrothendieck) (s : Γ(y.base.left, ⊤)), ∃ b, ∃ e : Q.obj b = y,
      (eqToHom e).base.left.appTop s = d b := by
  intro Q d
  refine ⟨coGrothendieck_map_faithful _ ?_, ?_, ?_⟩
  · intro U
    constructor
    intro a b f g h
    exact Prod.ext (Subsingleton.elim _ _) h
  · intro a b f
    constructor
    · intro h
      have e : a.fiber.1 = Discrete.mk ((RingOnSchemes(Base)).map f.base.op b.fiber.1.as) :=
        Discrete.ext (ULift.ext h.symm)
      refine ⟨⟨f.base, ⟨eqToHom e, f.fiber⟩⟩, ?_⟩
      fapply Pseudofunctor.CoGrothendieck.Hom.ext
      · rfl
      · rw [eqToHom_refl, Category.comp_id]
        exact Category.comp_id _
    · rintro ⟨g, rfl⟩
      exact (congrArg (fun z => z.down) (Discrete.eq_of_hom g.fiber.1)).symm
  · intro y s
    exact ⟨⟨y.base, ⟨⟨ULift.up s⟩, y.fiber⟩⟩, rfl, rfl⟩

end HodgeAtoms.Stack
