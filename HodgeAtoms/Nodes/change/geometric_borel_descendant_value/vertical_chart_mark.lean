module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_data.api
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.chart_mark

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

theorem verticalChartMark (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X X.over] {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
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
    ∃ (ρs : R ⟶ (Functor.const _).obj t),
      (∀ x, (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as)
        (ρs.app x)) ∧
      ∃ (sectionMap : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E),
        sectionMap ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection GTor(r)) = 𝟙 _ ∧
        ∀ x,
          let w := W.obj (z.obj x)
          let V := w.base.base
          let u := sectionMap.app x ≫ E.map (ρs.app (z.obj x))
          let y := coherentEquivariantMap_at GTor(r) M.action ((torsorTotalSpace GTor(r)).obj w.base) V
            (sectionMap.app x) w.fiber
          let l := (Φ.app ⟨op x.base⟩).toFunctor.obj (z.obj x).fiber
          let ζ := l.val.fiber.obj.of.obj
          u.left = χ.hom.app x ≫ x.fiber.snd.down.as ∧
          ∀ i : Fin n,
            (CartesianMonoidalCategory.lift u (degreeEvaluationOver X n β V i y)).left ≫ cover.left =
            χ.hom.app x ≫ eqToHom l.property.symm ≫ ζ.curve.marking i ≫ ζ.map ≫
              pullback.fst Y.hom l.val.base.hom := by
  letI := degreeStableMapProperty_isClosed X n β
  letI := stableMapObjectProperty_isClosed Y.hom n
  intro M q
  letI := a.pair.action
  intro FX U P H c z W R t E χ
  have hh := IsNaturalMixedStableMap.exists_chart X T hT ρ n β a Y cover Φ h
  refine hh.elim fun ρs hρs => ⟨ρs, hρs.1, ?_⟩
  obtain ⟨p, sectionMap, hsec, hchart⟩ := hρs.2
  obtain ⟨hX, hY, κ, -, hpt⟩ := hchart
  refine ⟨sectionMap, hsec, ?_⟩
  intro x w V u y l ζ
  obtain ⟨hu, ⟨e, he⟩, -, hmark, j, hj1, hj2, hj3⟩ := hpt x
  have e1 : eqToHom (hY x).symm ≫ eqToHom ((hY x).trans (hX x).symm) =
      eqToHom (hX x).symm := by
    rw [eqToHom_trans (hY x).symm ((hY x).trans (hX x).symm)]
  refine ⟨hu, fun i => ?_⟩
  have hu' : u.left = (χ.hom.app x ≫ eqToHom (hY x).symm) ≫
      eqToHom ((hY x).trans (hX x).symm) ≫ (eqToHom (hX x) ≫ x.fiber.snd.down.as) := by
    have e2 : eqToHom (hX x).symm ≫ eqToHom (hX x) = 𝟙 _ :=
      (eqToHom_trans (hX x).symm (hX x)).trans (eqToHom_refl _ _)
    rw [hu, Category.assoc,
      ← Category.assoc (eqToHom (hY x).symm) (eqToHom ((hY x).trans (hX x).symm))
        (eqToHom (hX x) ≫ x.fiber.snd.down.as), e1,
      ← Category.assoc (eqToHom (hX x).symm) (eqToHom (hX x)) x.fiber.snd.down.as, e2,
      Category.id_comp]
  have he' : e.hom.base.left = (χ.hom.app x ≫ eqToHom (hY x).symm) ≫
      eqToHom ((hY x).trans (hX x).symm) := by
    rw [he, Category.assoc, e1]
  exact mixedChartMarkedValue X n β i V ((map p ⋙ sliceExtensionTotalComparison FX).obj x).base U
    Y.hom l.val.base.hom u (χ.hom.app x ≫ eqToHom (hY x).symm)
    (eqToHom ((hY x).trans (hX x).symm)) (eqToHom (hX x) ≫ x.fiber.snd.down.as) hu' l.val.fiber.obj y
    ((map p ⋙ sliceExtensionTotalComparison FX).obj x).fiber e.hom he' (κ x).hom j cover.left
    (hmark i) hj1 hj2 hj3

end HodgeAtoms
