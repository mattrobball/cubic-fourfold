module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.chart_splitting
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_chart_cot_compat_of_bridge

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- Abstract chart transport for the ambient Euler sequence: from one-chart
comparisons (`iOver`, `iCot` and both injection laws, the row law for `a` and
`f ≫ iCot.inv = e1.inv ≫ b`) together with simultaneous coordinates for the
row `a` and the column `b`, the pair `f`, `W.map ε` is a split short complex,
and each of `M₁`, `W.obj (∐ T)` and `W.obj O` is isomorphic to its coproduct
frame of copies of `O_U`. This is step 2 of assessment 611, with all chart
calculations abstracted into the two existential hypotheses. -/
theorem eulerChartSplitFrames {C₀ C D : Type 1} [Category.{0, 1} C₀] [Category.{0, 1} C]
    [Category.{0, 1} D] [Preadditive D] [HasCoproductsOfShape (Fin 6) D]
    (V : C₀ ⥤ C) (E : C ⥤ D) (W : C₀ ⥤ D) (α : V ⋙ E ≅ W)
    {T O : C₀} [HasCoproductsOfShape (Fin 6) C₀] [HasCoproductsOfShape (Fin 6) C]
    (ε : (∐ fun _ : Fin 6 => T) ⟶ O) (j : Fin 6)
    {O_U M₁ : D} [HasCoproduct (fun _ : {i : Fin 6 // i ≠ j} => O_U)]
    (f : M₁ ⟶ W.obj (∐ fun _ : Fin 6 => T))
    (e1 : (∐ fun _ : {i : Fin 6 // i ≠ j} => O_U) ≅ M₁)
    (a : E.obj (∐ fun _ : Fin 6 => V.obj T) ⟶ E.obj (V.obj O))
    (b : (∐ fun _ : {i : Fin 6 // i ≠ j} => O_U) ⟶
      (∐ fun _ : Fin 6 => E.obj (V.obj T)))
    (hchart : ∃ iOver : V.obj (∐ fun _ : Fin 6 => T) ≅
        (∐ fun _ : Fin 6 => V.obj T),
      (∀ k : Fin 6, V.map (Sigma.ι (fun _ : Fin 6 => T) k) ≫ iOver.hom =
          Sigma.ι (fun _ : Fin 6 => V.obj T) k) ∧
      ∃ iCot : (∐ fun _ : Fin 6 => E.obj (V.obj T)) ≅
          W.obj (∐ fun _ : Fin 6 => T),
        (∀ k : Fin 6, Sigma.ι (fun _ : Fin 6 => E.obj (V.obj T)) k ≫ iCot.hom =
            (α.app T).hom ≫ W.map (Sigma.ι (fun _ : Fin 6 => T) k)) ∧
        ((E.mapIso iOver.symm ≪≫ α.app (∐ fun _ : Fin 6 => T)).hom ≫
            W.map ε ≫ (α.app O).inv = a) ∧
        (f ≫ iCot.inv = e1.inv ≫ b))
    (hcoord : ∃ ellOv : V.obj O ≅ V.obj T, ∃ uIso : O_U ≅ E.obj (V.obj O),
      ∃ m : Fin 6 → (V.obj O ⟶ V.obj O), m j = 𝟙 (V.obj O) ∧
        a = E.map (Sigma.desc fun k : Fin 6 => ellOv.inv ≫ m k) ∧
        b = Sigma.desc fun i : {i : Fin 6 // i ≠ j} =>
          uIso.hom ≫ (E.map ellOv.hom ≫
              Sigma.ι (fun _ : Fin 6 => E.obj (V.obj T)) i.1 -
            E.map (m i.1) ≫ E.map ellOv.hom ≫
              Sigma.ι (fun _ : Fin 6 => E.obj (V.obj T)) j)) :
    (∃ (hzero : f ≫ W.map ε = 0),
        Nonempty (ShortComplex.mk f (W.map ε) hzero).Splitting) ∧
      Nonempty (M₁ ≅ (∐ fun _ : {i : Fin 6 // i ≠ j} => O_U)) ∧
      Nonempty (W.obj (∐ fun _ : Fin 6 => T) ≅ (∐ fun _ : Fin 6 => O_U)) ∧
      Nonempty (W.obj O ≅ O_U) := by
  obtain ⟨iOver, hiOver_k, iCot, hiCot_k, hRowLaw, hCotLaw⟩ := hchart
  obtain ⟨ellOv, uIso, m, hm, hRow, hBridge⟩ := hcoord
  have hCotCompat := eulerChartCotCompatOfBridge E j f e1 iCot uIso ellOv m b
    hBridge e1.inv rfl hCotLaw
  have hEvalCompat := eulerChartEvalCompat V E W α ε iOver hiOver_k iCot hiCot_k
    uIso ellOv m (hRowLaw.trans hRow)
  have hmulU_j : uIso.hom ≫ E.map (m j) ≫ uIso.inv = 𝟙 O_U := by
    have hmap : E.map (m j) = 𝟙 (E.obj (V.obj O)) :=
      (congrArg E.map hm).trans (E.map_id _)
    calc uIso.hom ≫ E.map (m j) ≫ uIso.inv
        = uIso.hom ≫ 𝟙 (E.obj (V.obj O)) ≫ uIso.inv :=
          congrArg (fun t => uIso.hom ≫ t ≫ uIso.inv) hmap
      _ = uIso.hom ≫ uIso.inv :=
          congrArg (fun t => uIso.hom ≫ t) (Category.id_comp uIso.inv)
      _ = 𝟙 O_U := uIso.hom_inv_id
  refine ⟨?_, ⟨e1.symm⟩,
    ⟨(Sigma.mapIso (fun _ => uIso ≪≫ E.mapIso ellOv) ≪≫ iCot).symm⟩,
    ⟨(uIso ≪≫ α.app O).symm⟩⟩
  exact eulerChartSplitting j f (W.map ε) e1
    (Sigma.mapIso (fun _ => uIso ≪≫ E.mapIso ellOv) ≪≫ iCot)
    (uIso ≪≫ α.app O)
    (fun k => uIso.hom ≫ E.map (m k) ≫ uIso.inv) hmulU_j hCotCompat hEvalCompat

end HodgeAtoms
