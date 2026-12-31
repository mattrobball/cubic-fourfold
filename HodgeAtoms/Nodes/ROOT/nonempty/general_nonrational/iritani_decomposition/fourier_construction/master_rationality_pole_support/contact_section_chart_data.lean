module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.StackActionQuotientTotal

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_spaces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_label_fibre
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open TauCeti.AlgebraicGeometry MarkedCurveSections Limits
abbrev ContactSectionCharts {S : Scheme.{0}} (T : Grp (Over S)) (X : Over S) [ModObj T.X X]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj T) F}
    {Y : Type*} [Category* Y] {n : ℕ}
    (W : Y ⥤ StackActionQuotientTotal T A)
    (B : Y ⥤ (markedCurveStack n).CoGrothendieck)
    (χ : ∀ y, (W.obj y).base.base.left ≅ (B.obj y).base) :
    let R := fun y : Y => (W.obj y).base.base ⟶ ((torsorTotalSpace T).obj (W.obj y).base).X
    (∀ y, R y → MarkedMapObject X.hom (W.obj y).base.base.hom n) → Prop := by
  intro R z
  exact
    let J := (yonedaGrp.obj T).singleObjSection.toFunctor
    let L := fun y (r : R y) =>
      (⟨J.obj (op (W.obj y).base.base), ⟨⟨r⟩⟩⟩ :
        SchemeActionLabels T ((torsorTotalSpace T).obj (W.obj y).base))
    ∃ e : ∀ y (r : R y), r ≫ (W.obj y).base.fiber.π = 𝟙 _ →
        (yoneda.obj (z y r).of.obj.curve.total ≅ (familyOf (B.obj y).fiber).space.left.obj),
      (∀ y r hr, (e y r hr).hom ≫ (familyOf (B.obj y).fiber).space.hom.hom =
        yoneda.map (z y r).of.obj.curve.toBase ≫ yoneda.map ((χ y).hom)) ∧
      (∀ y r hr j, yoneda.map ((z y r).of.obj.curve.marking j) ≫ (e y r hr).hom =
        yoneda.map ((χ y).hom) ≫ ((familyOf (B.obj y).fiber).marking j).hom) ∧
      ∀ {w y : Y} (a : w ⟶ y) (r : R y) (hr : r ≫ (W.obj y).base.fiber.π = 𝟙 _)
        (s : R w) (hs : s ≫ (W.obj w).base.fiber.π = 𝟙 _)
        (g : (W.obj w).base.base ⟶ (T).X)
        (q : L y r ⟶ (schemeActionLabelsMap T ((torsorTotalSpace T).map (W.map a).base)).obj (L w s)),
        q.base = ⟨(W.map a).base.base.op,g⟩ →
        ∃ (p : (z w s).of.obj.curve.total ⟶ (z y r).of.obj.curve.total)
          (m : (z w s).of.obj.curve.total ⟶ pullback X.hom (W.obj w).base.base.hom),
          yoneda.map p ≫ (e y r hr).hom = (e w s hs).hom ≫ (contact_spaces n).map (B.map a) ∧
          m ≫ pullback.snd X.hom (W.obj w).base.base.hom = (z w s).of.obj.curve.toBase ∧
          m ≫ pullback.fst X.hom (W.obj w).base.base.hom =
            p ≫ (z y r).of.obj.map ≫ pullback.fst X.hom (W.obj y).base.base.hom ∧
          m ≫ ((TargetPresheafAction.ofModObj T X).act (W.obj w).base.base g).hom =
            (z w s).of.obj.map

end HodgeAtoms.Stack
