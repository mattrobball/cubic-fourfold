module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.classified_unit
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.pointed_chart_unit
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.chart_base_marking
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.pointed_chart
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.pointed_cancel
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.pointed_chart_restrictions
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.chain
public section
open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local irreducible] pointedQuotientEvaluationRestriction
  coherentActionUnitLabelledDiagram pointedQuotientEvaluationFunctor

/-- A diagram presented by the marked quotient unit is the diagram of
evaluations at the section classified by the given parameter. -/
theorem mixedUnitParameterChart {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {P : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (T : P.CoGrothendieck ⥤ X.val.CoGrothendieck)
    (W : P.CoGrothendieck ⥤ StackActionQuotientTotal G A) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let B := R ⋙ Pseudofunctor.CoGrothendieck.forget H
    let E := R ⋙ torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    ∀ (Φ : X.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
      (hΦ : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ =
        Pseudofunctor.CoGrothendieck.forget X.val ⋙ trivialTorsorFunctor G),
    (let Y := Φ
    let T := actionSectionFunctor A X.property.1
    let σ := trivialTorsorPointedFamily G
    ∃ (s : ∀ x, (Y.obj x).base.base ⟶ ((torsorTotalSpace G).obj (Y.obj x).base).X)
      (i : ∀ x, (Y.obj x).fiber.val.obj (unitLabel (s x)) ≅ T.obj (op x)),
      (∀ x, ∃ h, (i x).hom.base = eqToHom h) ∧
      (∀ x, (eqToHom (Functor.congr_obj hΦ x).symm).base ≫ s x = σ.sec x.base ≫ ((torsorTotalSpace G).map
        (eqToHom (Functor.congr_obj hΦ x).symm)).hom) ∧
      ∀ {x y : X.val.CoGrothendieck} (f : x ⟶ y),
        ∃ h : (Y.map f).base.base ≫ s y = s x ≫ ((torsorTotalSpace G).map (Y.map f).base).hom,
          (pointedQuotientEvaluationRestriction G A X.property.1 (Y.map f) (Y.map f).base.base
            (s x) (s y) h).val = (i y).hom ≫ T.map f.op ≫ (i x).inv) →
    ∀ (t : B ⟶ E)
      (π : (T ⋙ Pseudofunctor.CoGrothendieck.forget X.val) ⋙ Over.forget S ≅
        Pseudofunctor.CoGrothendieck.forget P)
      (χ : B ⋙ Over.forget S ≅ Pseudofunctor.CoGrothendieck.forget P)
      (_ : ∀ x, ∃ h, π.hom.app x = eqToHom h)
      (_ : ∀ x, ∃ h, χ.hom.app x = eqToHom h)
      (α : T ⋙ Φ ≅ W) (y : H.CoGrothendieck)
      (ε : (trivialTorsorFunctor G).obj ((torsorTotalSpace G).obj y).X ⟶ y)
      (_ : (trivialTorsorPointedFamily G).sec ((torsorTotalSpace G).obj y).X ≫ ((torsorTotalSpace G).map ε).hom =
        (eqToHom (trivialTorsorFunctor_forget G)).app ((torsorTotalSpace G).obj y).X)
      (ρ : ∀ x, (W.obj x).base ⟶ y) (u : ∀ x : P.CoGrothendieck, x.base ⟶ ((torsorTotalSpace G).obj y).X.left)
      (_ : ∀ x, t.app x ≫ (W.obj x).base.fiber.π = 𝟙 _)
      (_ : ∀ x, (t.app x ≫ ((torsorTotalSpace G).map (ρ x)).hom).left = χ.hom.app x ≫ u x)
      (_ : ∀ x, let ν := eqToHom (Functor.congr_obj hΦ (T.obj x)).symm ≫ (α.hom.app x).base
        ∃ g : (T.obj x).base ⟶ ((torsorTotalSpace G).obj y).X, (∃ h, g.left = eqToHom h ≫ u x) ∧
          ν ≫ ρ x = (trivialTorsorFunctor G).map g ≫ ε),
    let e := pointedQuotientEvaluationFunctor G A X.property.1 W t
    let U := coherentActionUnitLabelledDiagram A X.property.1 B e.val e.property.1
    let mark := CategoryTheory.Functor.isoWhiskerRight (eqToIso U.property) (Over.forget S) ≪≫ χ
    ∃ j : T ≅ U.val, ∀ x, (j.hom.app x).base.left ≫ mark.hom.app x = π.hom.app x := by
  intro H R B E Φ hΦ pres t π χ hπ hχ α y ε hε ρ u ht hu hparam e U mark
  let L := Pseudofunctor.CoGrothendieck.forget X.val
  let b : StackActionQuotientTotal G A ⥤ Over S :=
    Pseudofunctor.CoGrothendieck.forget _ ⋙ Pseudofunctor.CoGrothendieck.forget H
  have h : Φ ⋙ b = L :=
    (congrArg (· ⋙ Pseudofunctor.CoGrothendieck.forget H) hΦ).trans
      (congrArg (L ⋙ ·) (trivialTorsorFunctor_forget G))
  obtain ⟨g, hg, ha, he⟩ := mixedChartBaseMarking L b Φ h T W α π χ hπ hχ
  have hν (x) :
      let ν := eqToHom (Functor.congr_obj hΦ (T.obj x)).symm ≫ (α.hom.app x).base
      ν.base ≫ t.app x = (trivialTorsorPointedFamily G).sec (T.obj x).base ≫
          ((torsorTotalSpace G).map ν).hom := by
    intro ν
    obtain ⟨d, hd⟩ := hχ x
    refine mixedUnitSectionOfClassifying G ν (ρ x) ε hε (t.app x) (ht x) (u x)
      ?_ ⟨d, (hu x).trans (congrArg (· ≫ u x) hd)⟩ (hparam x)
    have hx : ∃ e, ν.base = eqToHom e := eqToHom_comp_of
      ⟨_, eqToHom_map (Pseudofunctor.CoGrothendieck.forget H)
        (Functor.congr_obj hΦ (T.obj x)).symm⟩ (ha x)
    obtain ⟨r, hr⟩ := hx
    exact ⟨_, (congrArg (Over.forget S).map hr).trans (eqToHom_map (Over.forget S) r)⟩
  obtain ⟨j, hj⟩ := mixedPointedChartOfUnit G X A T W Φ hΦ pres t g hg α.hom ha hν
  refine ⟨j, fun x => ?_⟩
  have eq := congrArg (Over.forget S).map (hj x)
  rw [CategoryTheory.Functor.map_comp] at eq
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ χ.hom.app x) ?_).trans (he x))
  exact (congrArg ((j.hom.app x).base.left ≫ ·)
    (congrArg (Over.forget S).map (eqToHom_app U.property x))).trans eq
end HodgeAtoms.Stack
