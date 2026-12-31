module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_data.api
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.chart_mark

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_chart_mark
public import HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation.eval.api
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.scheme_aligned
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.coordinate_cancel
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.witness_section

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- A target chart matching a natural family on torsors and tests
computes the associated marked value on every principal test. -/
theorem mixedEvaluationChart_point (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (Φ : (a.mixed (stackActionQuotientForget GTor(r) (stableMapEquivariantChowStack X T hT n β ρ).stack
          (stableMapEquivariantChowStack X T hT n β ρ).action)).X.toSchPseudofunctor ⟶
        sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (h : IsNaturalMixedStableMap X T hT ρ n β a Y cover Φ) :
    letI := degreeStableMapProperty_isClosed X n β
    letI := stableMapObjectProperty_isClosed Y.hom n
    let M := stableMapEquivariantChowStack X T hT n β ρ
    let q := stackActionQuotientForget GTor(r) M.stack M.action
    letI := a.pair.action
    let FX := (degreeStableMapProperty X n β).fullsubcategory
    let U := a.pair.torsorObject.E
    let P := stackActionQuotientSlicePresentation GTor(r) M.stack M.action
    let H := quotientSlice (GTor(r)).X (Over.mk (𝟙 S))
    let c := map (a.toQuotient q).left
    let z := map (a.principalProjection q).left
    let W := c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let E := torsorTotalSpace GTor(r) ⋙ Mod.forget (D := Over S) (GTor(r)).X
    let χ := Functor.isoWhiskerLeft (z ⋙ c) (actionQuotientUnderlyingTestMarking GTor(r) M.stack M.action).val
    let Z := schemeActionEquivariantChowStack T X.over ρ
    ∃ (ρs : R ⟶ (Functor.const _).obj t),
      (∀ x, (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as)
        (ρs.app x)) ∧
      ∀ (rep : Z.stack.val = Pseudofunctor.ofPresheaf.{1} (yoneda.obj X.over))
        (x : (a.principalCover q).X.toSchPseudofunctor.CoGrothendieck) (i : Fin n),
        let w := W.obj (z.obj x)
        let α := stableMapChowEvaluation X T hT n β ρ i
        let l := (Φ.app ⟨op x.base⟩).toFunctor.obj (z.obj x).fiber
        let ζ := l.val.fiber.obj.of.obj
        ∀ (y : StackActionQuotientTotal GTor(r) Z.action)
          (m : y ⟶ (stackActionQuotientTotalMap GTor(r) α).obj w)
          (p : y.base ⟶ t) (s : y.base.base ⟶ y.base.fiber.E)
          (a₀ : y.base.base.left ≅ x.base) (g : x.base ⟶ Y.left),
          let u := s ≫ E.map p
          let val := coherentEquivariantMap_at GTor(r) Z.action
            ((torsorTotalSpace GTor(r)).obj y.base) y.base.base s y.fiber
          let f : y.base.base ⟶ X.over := ((eqToHom (congrArg
            (fun K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1} => K.obj ⟨op y.base.base⟩)
            rep)).toFunctor.obj val).down.as
          m.base.base.left ≫ χ.hom.app x = a₀.hom →
          m.base ≫ ρs.app (z.obj x) = p →
          s ≫ y.base.fiber.π = 𝟙 _ →
          u.left = a₀.hom ≫ x.fiber.snd.down.as →
          (CartesianMonoidalCategory.lift u f ≫ cover).left = a₀.hom ≫ g →
          g = eqToHom l.property.symm ≫ ζ.curve.marking i ≫ ζ.map ≫
            pullback.fst Y.hom l.val.base.hom := by
  letI := degreeStableMapProperty_isClosed X n β
  letI := stableMapObjectProperty_isClosed Y.hom n
  intro M q
  letI := a.pair.action
  intro FX U P H c z W R t E χ Z
  have hh := verticalChartMark X T hT ρ n β a Y cover Φ h
  refine hh.elim fun σ hσ => ⟨σ, hσ.1, ?_⟩
  obtain ⟨s', hs', hp⟩ := hσ.2
  intro rep x i w α l ζ y m p s a₀ g u val f hm he hs hu hg
  have hsec := mixedWitnessSection GTor(r) m.base p (σ.app (z.obj x)) he s (s'.app x)
    hs (NatTrans.congr_app hs' x) a₀.hom (χ.hom.app x) x.fiber.snd.down.as hm hu (hp x).1
  have hv := mixedSchemeSectionAligned GTor(r) Z.action X.over rep y _ m s (s'.app x) hsec
  have ht := stableMapChowEvaluation_totalMap_along X T hT n β ρ i rep w w.base.base (s'.app x)
  exact mixedChartCoordinate_cancel m.base.base a₀ (χ.app x) hm u _ x.fiber.snd.down.as
    hu (hp x).1 f _ (hv.trans (congrArg (m.base.base ≫ ·) ht)) cover g _ hg ((hp x).2 i)

end HodgeAtoms
