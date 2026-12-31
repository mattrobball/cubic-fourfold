module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.normal_factor_units
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.chern
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.translate
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

variable (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
  [IsProjective X.hom]
  (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
  [Smooth (I.subschemeι ≫ X.hom)] (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (c : ℤ)

/-- Compute the central unit with any presentation of the normal bundle. -/
theorem seidelNormalFactorZNegUnit_val_of_iso
    (N : FiniteLocallyFreeSheaf.FixedRank I.subscheme r)
    (e : N.obj.obj ≅ SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj) :
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    (seidelNormalFactorZNegUnit X I r hr hcodim g c).val.val =
      masterNormalFactorZNeg (ComplexPoint Z[X,I]) r
        (fun i => algebraicBundleChernClass Z[X,I] r N ℂ
          (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) c := by
  let : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  obtain ⟨a⟩ := exists_topologicalVectorBundleOnPointsAtlas Z[X,I] r N
  have h := masterNormalChernClass_normalSpace_eq_algebraic X I r hr hcodim N e a ℂ
  rw [seidelNormalFactorZNegUnit_def]
  exact (congrArg Subtype.val
      (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.1.choose_spec.unit_spec).trans
    (congrArg (fun ch : Fin (Module.finrank ℂ (Fin r → ℂ) + 1) →
        OrdinaryCohomologyRing (ComplexPoint Z[X,I]) ℂ =>
      masterNormalFactorZNeg (ComplexPoint Z[X,I]) r
        (fun i => ch (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) c) h)

/-- Translation increments the second character of the negative normal factor. -/
theorem seidelNormalFactorZNegUnit_translate_val :
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    localizedBorelTranslate (ComplexPoint Z[X,I]) (fun _ _ => rfl) 1
        (seidelNormalFactorZNegUnit X I r hr hcodim g c).val.val =
      (seidelNormalFactorZNegUnit X I r hr hcodim g (c + 1)).val.val := by
  let : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  rw [seidelNormalFactorZNegUnit_def, seidelNormalFactorZNegUnit_def]
  have hv (j : ℤ) := congrArg Subtype.val
    (masterNormalFactors_central_and_isUnit X I r hr hcodim g j).2.1.choose_spec.unit_spec
  rw [hv c, hv (c + 1)]
  exact (masterNormalFactors_translate X I g 1 c).2.2.1 r _

end HodgeAtoms

end
