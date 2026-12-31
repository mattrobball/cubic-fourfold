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

/-- The native scalar-action domain has one freely chosen section over each object. -/
theorem nativeActionDomain_coordinates {Base : Scheme.{0}}
    {F G : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}} (π : G ⟶ F) :
    let Q := map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
      (scalarProdSnd (RingOnSchemes(Base)) F) π)
    let d := fun b : (TauCeti.Stack.twoFiberProduct.{2,1,0,1}
        (scalarProdSnd (RingOnSchemes(Base)) F) π).CoGrothendieck =>
      b.fiber.fst.1.as.down
    Q.Faithful ∧
    (∀ {a b} (f : Q.obj a ⟶ Q.obj b),
      f.base.left.appTop (d b) = d a ↔ ∃ g : a ⟶ b, Q.map g = f) ∧
    ∀ (y : G.CoGrothendieck) (s : Γ(y.base.left, ⊤)), ∃ b, ∃ e : Q.obj b = y,
      (eqToHom e).base.left.appTop s = d b := by
  intro Q d
  refine ⟨coGrothendieck_map_faithful _ ?_, ?_, ?_⟩
  · intro U
    constructor
    intro a b f g h
    apply CategoricalPullback.hom_ext _ h
    have hh := f.w.trans ((congrArg (fun k => a.iso.hom ≫
      (π.app ⟨U⟩).toFunctor.map k) h).trans g.w.symm)
    have he := (cancel_mono b.iso.hom).mp hh
    exact Prod.ext (Subsingleton.elim _ _) he
  · intro a b f
    constructor
    · intro hc
      let y := ((TauCeti.Stack.twoFiberProduct.{2,1,0,1} (scalarProdSnd (RingOnSchemes(Base)) F) π).map
        f.base.op.toLoc).toFunctor.obj b.fiber
      let k := a.fiber.iso.hom ≫ (π.app ⟨op a.base⟩).toFunctor.map f.fiber ≫ y.iso.inv
      have e : a.fiber.fst.1 = y.fst.1 := Discrete.ext (ULift.ext hc.symm)
      refine ⟨⟨f.base, ⟨⟨eqToHom e, k⟩, f.fiber, ?_⟩⟩, ?_⟩
      · change k ≫ y.iso.hom = _
        simp only [k, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      fapply Pseudofunctor.CoGrothendieck.Hom.ext
      · rfl
      · rw [eqToHom_refl]
        rfl
    · rintro ⟨g, rfl⟩
      exact (congrArg (fun z => z.down) (Discrete.eq_of_hom g.fiber.fst.1)).symm
  · intro y s
    exact ⟨⟨y.base, ⟨⟨⟨ULift.up s⟩, (π.app ⟨op y.base⟩).toFunctor.obj y.fiber⟩,
      y.fiber, Iso.refl _⟩⟩, rfl, rfl⟩

end HodgeAtoms.Stack
