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

/-- The geometric action domain has one freely chosen section over each object. -/
theorem actionDomain_coordinates {Base : Scheme.{0}}
    {X N : StackInGroupoids.{0}} (π : StackInGroupoids.Hom N X)
    (p : StackInGroupoids.Hom X (schemeStack Base)) :
    let P := map (TauCeti.Stack.twoFiberProduct.snd.{1,0}
      (TauCeti.Stack.twoFiberProduct.snd.{1,0}
        (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) π)
    let c := fun a : (HodgeAtoms.Cones.actionDomain X N π p).CoGrothendieck =>
      a.fiber.fst.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit)
    P.Faithful ∧
    (∀ {a b} (f : P.obj a ⟶ P.obj b),
      f.base.appTop (c b) = c a ↔ ∃ g : a ⟶ b, P.map g = f) ∧
    ∀ (x : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)), ∃ a, ∃ e : P.obj a = x, (eqToHom e).base.appTop s = c a := by
  intro P c
  refine ⟨coGrothendieck_map_faithful _ ?_, ?_, ?_⟩
  · intro U
    constructor
    intro a b f g h
    apply CategoricalPullback.hom_ext _ h
    have hh := f.w.trans ((congrArg (fun k => a.iso.hom ≫
      (π.app ⟨U⟩).toFunctor.map k) h).trans g.w.symm)
    have he := (cancel_mono b.iso.hom).mp hh
    exact CategoricalPullback.hom_ext
      (Discrete.hom_eq (X := a.fst.fst.down) (Y := b.fst.fst.down)) he
  · intro a b f
    constructor
    · intro hc
      let y := ((HodgeAtoms.Cones.actionDomain X N π p).map
        f.base.op.toLoc).toFunctor.obj b.fiber
      let k := a.fiber.iso.hom ≫ (π.app ⟨op a.base⟩).toFunctor.map f.fiber ≫ y.iso.inv
      have hfst : a.fiber.fst.fst =
          (((schemeStack (AffineSpace PUnit.{1} Base)).toSchPseudofunctor.map
            f.base.op.toLoc).toFunctor.obj b.fiber.fst.fst) := by
        apply ULift.ext
        apply Discrete.ext
        change a.fiber.fst.fst.down.as = f.base ≫ b.fiber.fst.fst.down.as
        apply AffineSpace.hom_ext
        · have ha : a.fiber.fst.fst.down.as ≫ (AffineSpace PUnit.{1} Base ↘ Base) =
              ((p.app ⟨op a.base⟩).toFunctor.obj a.fiber.fst.snd).down.as :=
            Discrete.eq_of_hom a.fiber.fst.iso.hom
          have hf : ((p.app ⟨op a.base⟩).toFunctor.obj a.fiber.fst.snd).down.as =
              ((p.app ⟨op a.base⟩).toFunctor.obj
                ((X.toSchPseudofunctor.map f.base.op.toLoc).toFunctor.obj b.fiber.fst.snd)).down.as :=
            Discrete.eq_of_hom ((p.app ⟨op a.base⟩).toFunctor.map k)
          have hnat : ((p.app ⟨op a.base⟩).toFunctor.obj
                ((X.toSchPseudofunctor.map f.base.op.toLoc).toFunctor.obj b.fiber.fst.snd)).down.as =
              f.base ≫ ((p.app ⟨op b.base⟩).toFunctor.obj b.fiber.fst.snd).down.as :=
            Discrete.eq_of_hom ((p.naturality f.base.op.toLoc).hom.toNatTrans.app b.fiber.fst.snd)
          have hb : b.fiber.fst.fst.down.as ≫ (AffineSpace PUnit.{1} Base ↘ Base) =
              ((p.app ⟨op b.base⟩).toFunctor.obj b.fiber.fst.snd).down.as :=
            Discrete.eq_of_hom b.fiber.fst.iso.hom
          calc a.fiber.fst.fst.down.as ≫ (AffineSpace PUnit.{1} Base ↘ Base)
              = ((p.app ⟨op a.base⟩).toFunctor.obj a.fiber.fst.snd).down.as := ha
            _ = ((p.app ⟨op a.base⟩).toFunctor.obj
                  ((X.toSchPseudofunctor.map f.base.op.toLoc).toFunctor.obj b.fiber.fst.snd)).down.as := hf
            _ = f.base ≫ ((p.app ⟨op b.base⟩).toFunctor.obj b.fiber.fst.snd).down.as := hnat
            _ = f.base ≫ (b.fiber.fst.fst.down.as ≫ (AffineSpace PUnit.{1} Base ↘ Base)) :=
                congrArg (f.base ≫ ·) hb.symm
            _ = (f.base ≫ b.fiber.fst.fst.down.as) ≫ (AffineSpace PUnit.{1} Base ↘ Base) :=
                (Category.assoc _ _ _).symm
        · intro i
          cases i
          rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
          exact hc.symm
      refine ⟨⟨f.base, ⟨⟨eqToHom hfst, k, Discrete.hom_eq (X := _) (Y := _)⟩,
        f.fiber, ?_⟩⟩, ?_⟩
      · change k ≫ y.iso.hom = _
        simp only [k, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      fapply Pseudofunctor.CoGrothendieck.Hom.ext
      · rfl
      · rw [eqToHom_refl]
        rfl
    · rintro ⟨g, rfl⟩
      have hg : a.fiber.fst.fst.down.as = g.base ≫ b.fiber.fst.fst.down.as :=
        Discrete.eq_of_hom g.fiber.fst.fst
      change g.base.appTop (c b) = a.fiber.fst.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit)
      rw [hg, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
  · intro x s
    let bx : x.base ⟶ Base := ((p.app ⟨op x.base⟩).toFunctor.obj ((π.app ⟨op x.base⟩).toFunctor.obj x.fiber)).down.as
    let l : x.base ⟶ AffineSpace PUnit.{1} Base :=
      AffineSpace.homOfVector bx (fun _ : PUnit.{1} => s)
    let iso : ((HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)).app
          ⟨op x.base⟩).toFunctor.obj ⟨⟨l⟩⟩ ≅ (p.app ⟨op x.base⟩).toFunctor.obj ((π.app ⟨op x.base⟩).toFunctor.obj x.fiber) :=
      eqToIso (ULift.ext (Discrete.ext (AffineSpace.homOfVector_over bx (fun _ : PUnit.{1} => s))))
    refine ⟨⟨x.base, ⟨⟨⟨⟨l⟩⟩, ((π.app ⟨op x.base⟩).toFunctor.obj x.fiber), iso⟩, x.fiber, Iso.refl _⟩⟩, rfl, ?_⟩
    rw [eqToHom_refl]
    change Scheme.Hom.appTop (𝟙 x.base) s = l.appTop (AffineSpace.coord Base PUnit.unit)
    rw [Scheme.Hom.id_appTop, ConcreteCategory.id_apply,
      AffineSpace.homOfVector_appTop_coord]

end HodgeAtoms.Stack
