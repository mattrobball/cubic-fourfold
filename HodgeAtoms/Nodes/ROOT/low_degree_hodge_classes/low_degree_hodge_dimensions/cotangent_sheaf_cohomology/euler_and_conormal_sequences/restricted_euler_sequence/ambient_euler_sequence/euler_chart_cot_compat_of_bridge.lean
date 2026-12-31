module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.chart_splitting

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- The cotangent chart column, packaged as an equality `localArrow = desc`,
together with `ρ ≫ iCot.inv = frameInv ≫ localArrow` and `frameInv = e1.inv`,
is the hypothesis of `eulerChartCotCompat`. The rewrite stays on the abstract
morphisms, so the chart bridge can be supplied without rebuilding its column. -/
theorem eulerChartCotCompatOfBridge
    {C D : Type 1} [Category.{0, 1} C] [Category.{0, 1} D]
    [Preadditive D] [HasCoproductsOfShape (Fin 6) D]
    (E : C ⥤ D) (j : Fin 6)
    {O_ov T_ov : C} {O_U Ω_res S_res : D}
    [HasCoproduct (fun _ : {i : Fin 6 // i ≠ j} => O_U)]
    (ρ_res : Ω_res ⟶ S_res)
    (e1 : (∐ fun (_ : {i : Fin 6 // i ≠ j}) => O_U) ≅ Ω_res)
    (iCot : (∐ fun (_ : Fin 6) => E.obj T_ov) ≅ S_res)
    (uIso : O_U ≅ E.obj O_ov)
    (ellOv : O_ov ≅ T_ov)
    (mulOver : Fin 6 → (O_ov ⟶ O_ov))
    (localArrow : (∐ fun (_ : {i : Fin 6 // i ≠ j}) => O_U) ⟶ (∐ fun (_ : Fin 6) => E.obj T_ov))
    (hBridge : localArrow =
      Sigma.desc fun i : {i : Fin 6 // i ≠ j} =>
        uIso.hom ≫
          (E.map ellOv.hom ≫ Sigma.ι (fun _ : Fin 6 => E.obj T_ov) i.1 -
          E.map (mulOver i.1) ≫ E.map ellOv.hom ≫
            Sigma.ι (fun _ : Fin 6 => E.obj T_ov) j))
    (frameInv : Ω_res ⟶ (∐ fun (_ : {i : Fin 6 // i ≠ j}) => O_U))
    (hFrame : frameInv = e1.inv)
    (hCot : ρ_res ≫ iCot.inv = frameInv ≫ localArrow) :
    e1.hom ≫ ρ_res ≫ ((Sigma.mapIso (fun _ => uIso ≪≫ E.mapIso ellOv)) ≪≫ iCot).inv =
      Sigma.desc fun i : {i : Fin 6 // i ≠ j} =>
        Sigma.ι (fun _ : Fin 6 => O_U) i.1 -
          (uIso.hom ≫ E.map (mulOver i.1) ≫ uIso.inv) ≫
            Sigma.ι (fun _ : Fin 6 => O_U) j := by
  have hcol : e1.inv ≫ localArrow =
      e1.inv ≫ Sigma.desc fun i : {i : Fin 6 // i ≠ j} =>
        uIso.hom ≫
          (E.map ellOv.hom ≫ Sigma.ι (fun _ : Fin 6 => E.obj T_ov) i.1 -
          E.map (mulOver i.1) ≫ E.map ellOv.hom ≫
            Sigma.ι (fun _ : Fin 6 => E.obj T_ov) j) :=
    congrArg (e1.inv ≫ ·) hBridge
  have hmove : frameInv ≫ localArrow = e1.inv ≫ localArrow :=
    congrArg (· ≫ localArrow) hFrame
  exact eulerChartCotCompat E j ρ_res e1 iCot uIso ellOv mulOver
    (hCot.trans (hmove.trans hcol))

end HodgeAtoms
