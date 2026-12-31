module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_chart_split_frames
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- Scheme-modules specialization of `eulerChartSplitFrames` with opaque row/column
arrows (no chart-arrow imports). -/
theorem ambientEulerChartSplitApi
    {P : Scheme.{0}} (U : P.Opens)
    {T : P.Modules} (ε : (∐ fun _ : Fin 6 => T) ⟶ SheafOfModules.unit P.ringCatSheaf) (j : Fin 6)
    {Ω : P.Modules} (ρ : Ω ⟶ (∐ fun _ : Fin 6 => T))
    (e1 : SheafOfModules.free (R := (U : Scheme).ringCatSheaf) {i : Fin 6 // i ≠ j} ≅
      (Scheme.Modules.restrictFunctor U.ι).obj Ω)
    (a : (Scheme.Modules.overEquiv U).functor.obj
        (∐ fun _ : Fin 6 => T.over U) ⟶
      (Scheme.Modules.overEquiv U).functor.obj
        (SheafOfModules.unit (P.ringCatSheaf.over U)))
    (b : (∐ fun _ : {i : Fin 6 // i ≠ j} =>
        SheafOfModules.unit (U : Scheme).ringCatSheaf) ⟶
      (∐ fun _ : Fin 6 =>
        (Scheme.Modules.overEquiv U).functor.obj
          (T.over U)))
    (hchart :
      ∃ iOver : (SheafOfModules.overFunctor P.ringCatSheaf U).obj
          (∐ fun _ : Fin 6 => T) ≅
          (∐ fun _ : Fin 6 => T.over U),
        (∀ k : Fin 6,
          (SheafOfModules.overFunctor P.ringCatSheaf U).map
              (Sigma.ι (fun _ : Fin 6 => T) k) ≫ iOver.hom =
            Sigma.ι (fun _ : Fin 6 =>
              T.over U) k) ∧
        ∃ iCot : (∐ fun _ : Fin 6 =>
              (Scheme.Modules.overEquiv U).functor.obj
                (T.over U)) ≅
            (Scheme.Modules.restrictFunctor U.ι).obj (∐ fun _ : Fin 6 => T),
          (∀ k : Fin 6,
            Sigma.ι (fun _ : Fin 6 =>
                (Scheme.Modules.overEquiv U).functor.obj
                  (T.over U)) k ≫ iCot.hom =
              ((Scheme.Modules.overFunctorEquiv U).app T).hom ≫
                (Scheme.Modules.restrictFunctor U.ι).map
                  (Sigma.ι (fun _ : Fin 6 => T) k)) ∧
          ((((Scheme.Modules.overEquiv U).functor.mapIso iOver.symm) ≪≫
              (Scheme.Modules.overFunctorEquiv U).app (∐ fun _ : Fin 6 => T)).hom ≫
            (Scheme.Modules.restrictFunctor U.ι).map ε ≫
              ((Scheme.Modules.overFunctorEquiv U).app (SheafOfModules.unit P.ringCatSheaf)).inv = a) ∧
          ((Scheme.Modules.restrictFunctor U.ι).map ρ ≫ iCot.inv = e1.inv ≫ b))
    (hcoord :
      ∃ ellOv : SheafOfModules.unit (P.ringCatSheaf.over U) ≅
          T.over U,
        ∃ uIso : SheafOfModules.unit (U : Scheme).ringCatSheaf ≅
          (Scheme.Modules.overEquiv U).functor.obj
            (SheafOfModules.unit (P.ringCatSheaf.over U)),
          ∃ m : Fin 6 → (SheafOfModules.unit (P.ringCatSheaf.over U) ⟶
              SheafOfModules.unit (P.ringCatSheaf.over U)),
            m j = 𝟙 _ ∧
            a = (Scheme.Modules.overEquiv U).functor.map
              (Sigma.desc fun k => ellOv.inv ≫ m k) ∧
            b = Sigma.desc fun i : {i : Fin 6 // i ≠ j} =>
              uIso.hom ≫
                ((Scheme.Modules.overEquiv U).functor.map ellOv.hom ≫
                    Sigma.ι (fun _ : Fin 6 =>
                      (Scheme.Modules.overEquiv U).functor.obj
                        (T.over U)) i.1 -
                  (Scheme.Modules.overEquiv U).functor.map (m i.1) ≫
                    (Scheme.Modules.overEquiv U).functor.map ellOv.hom ≫
                      Sigma.ι (fun _ : Fin 6 =>
                        (Scheme.Modules.overEquiv U).functor.obj
                          (T.over U)) j)) :
    (∃ (hzero :
        (Scheme.Modules.restrictFunctor U.ι).map ρ ≫
          (Scheme.Modules.restrictFunctor U.ι).map ε = 0),
      Nonempty
        ((ShortComplex.mk
            ((Scheme.Modules.restrictFunctor U.ι).map ρ)
            ((Scheme.Modules.restrictFunctor U.ι).map ε) hzero).Splitting)) ∧
    Nonempty
      ((Scheme.Modules.restrictFunctor U.ι).obj Ω ≅
        SheafOfModules.free {i : Fin 6 // i ≠ j}) ∧
    Nonempty
      ((Scheme.Modules.restrictFunctor U.ι).obj (∐ fun _ : Fin 6 => T) ≅
        SheafOfModules.free (Fin 6)) ∧
    Nonempty
      ((Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.unit P.ringCatSheaf) ≅
        SheafOfModules.unit (U : Scheme).ringCatSheaf) := by
  exact eulerChartSplitFrames
    (SheafOfModules.overFunctor P.ringCatSheaf U)
    (Scheme.Modules.overEquiv U).functor
    (Scheme.Modules.restrictFunctor U.ι)
    (Scheme.Modules.overFunctorEquiv U)
    (T := T) (O := SheafOfModules.unit P.ringCatSheaf) ε j
    (O_U := SheafOfModules.unit (U : Scheme).ringCatSheaf)
    (M₁ := (Scheme.Modules.restrictFunctor U.ι).obj Ω)
    ((Scheme.Modules.restrictFunctor U.ι).map ρ) e1 a b hchart hcoord

end HodgeAtoms
