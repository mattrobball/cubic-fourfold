module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_family_over_test
public import HodgeAtoms.Nodes.Concepts.scheme_section_cotangent_pullback
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine.api
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.chart_arrow

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_section_change_of_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_cocone_charts.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite TopologicalSpace
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Scheme.Modules
open scoped MonObj MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

open HodgeAtoms.Nodes.Concepts

open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.MarkedCurveSections
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)

theorem contact_cocone_family
    (X : SmoothProjectiveComplexVariety) [ModObj (T).X X.over] (hT : IsSplitTorusOver T)
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint X.over)) :
    let X₀ := stableMapEquivariantChowStack X T hT (n+1) β (𝟙 T)
    let Q := (stackActionQuotient T X₀.stack X₀.action).X
    let H := stackActionQuotientSlicePresentation T X₀.stack X₀.action
    let W := sliceExtensionTotalComparison H.1 ⋙ H.2.val.functor
    letI := degreeStableMapProperty_isClosed X (n+1) β
    let A := degreeStableMapCoherentAction X T hT (n+1) β
    let C := prestableCurveStack (n+1) S
    let c := (stableMapLabelledCurveForgetting X T hT (n+1) β).choose
    ∀ (hC : (∀ U : (Over S)ᵒᵖ, IsGroupoid (C.obj ⟨U⟩)) ∧ C.IsStack (Scheme.fppfTopology.over S))
      (d : H.1 ⟶ C) (b : Q.toSchPseudofunctor ⟶ markedCurveStack (n+1)),
      IsTorsorQuotientCoconeEvaluation (𝟙 T) X₀.stack (⟨C, hC⟩ : FppfSliceStack S) A c d →
      ∀ (i : H.1 ⟶ (Over.forget S).op.toPseudofunctor.comp Q.toSchPseudofunctor),
      IsSliceInclusion.{1,0,0,1} H.1 i →
      (i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft b ≅ d) →
    let B := Pseudofunctor.CoGrothendieck.map b
    ∀ y : Q.toSchPseudofunctor.CoGrothendieck,
      let v := W.obj y
      ∀ (r : v.base.base ⟶ ((torsorTotalSpace T).obj v.base).X), r ≫ v.base.fiber.π = 𝟙 _ →
      let z := coherentEquivariantMap_at T X₀.action ((torsorTotalSpace T).obj v.base)
        v.base.base r v.fiber
      ∀ (P : PointedPrestableFamily y.base (n+1)) (f : P.total ⟶ X.over.left),
        HEq P z.obj.of.obj.curve →
        HEq f (z.obj.of.obj.map ≫ Limits.pullback.fst X.over.hom v.base.base.hom) →
    ∃ e : (familyOf (B.obj y).fiber).space.left.obj ≅ yoneda.obj P.total,
      e.hom ≫ yoneda.map P.toBase = (familyOf (B.obj y).fiber).space.hom.hom ∧
      (∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf (B.obj y).fiber).marking j).hom) ∧
      ∀ (w : Q.toSchPseudofunctor.CoGrothendieck) (a b' : w ⟶ y)
        (R : PointedPrestableFamily w.base (n+1))
        (l : (familyOf (B.obj w).fiber).space.left.obj ≅ yoneda.obj R.total),
        l.hom ≫ yoneda.map R.toBase = (familyOf (B.obj w).fiber).space.hom.hom →
        ∀ (φ ψ : R.total ⟶ P.total),
        l.hom ≫ yoneda.map φ = (familyHom (B.map a).fiber).left.hom ≫
          Limits.pullback.fst (familyOf (B.obj y).fiber).space.hom.hom
            (AlgSpace.ofScheme.map a.base).hom ≫ e.hom →
        l.hom ≫ yoneda.map ψ = (familyHom (B.map b').fiber).left.hom ≫
          Limits.pullback.fst (familyOf (B.obj y).fiber).space.hom.hom
            (AlgSpace.ofScheme.map b'.base).hom ≫ e.hom →
        ContactSectionChange X.over X₀.stack X₀.action y r w a b' R.total (R.marking (Fin.last n))
          (φ ≫ f) (ψ ≫ f) := by
  intro X₀ Q H W A C c hC d b hc i hi he B y v r hr z P f hP hf
  have charts := contact_cocone_charts X hT (n+1) β hC d b hc i hi he
  have useCharts := contact_section_change_of_charts X.over n X₀.stack X₀.action b
    (fun y r => (coherentEquivariantMap_at T X₀.action ((torsorTotalSpace T).obj (W.obj y).base)
      (W.obj y).base.base r (W.obj y).fiber).obj)
  exact useCharts charts y r hr P f hP hf

end HodgeAtoms
