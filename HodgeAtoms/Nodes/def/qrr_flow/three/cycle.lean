module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.three.eval
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_class

import HodgeAtoms.Nodes.«def».qrr_flow.three.projective
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.freeLineEuler
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api

public noncomputable section
open scoped DirectSum
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack QRR

/-- The Chow character pulled back from the last factor acts on a product
cycle pairing by the singular character in the last insertion. -/
theorem qrrFlowThreeChernPairing (F : SmoothProjectiveComplexVariety)
    (V : FiniteLocallyFreeSheaf F.scheme) (k : ℕ) (hk : 1 ≤ k)
    (hkD : k ≤ TopologicalSpace.dim F.over.left)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (hV : ∀ x, V.rank x = r)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj V.obj)
    (a : Fin 3 → CohomologyRing F) (m : ℤ) :
    let T := schemePower F.over 3
    let S : StackOver (Spec (.of ℂ)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
    let p : StackInGroupoids.Hom S.X (schemeStack F.scheme) :=
      schemeStackMap (Limits.WidePullback.π (fun _ : Fin 3 => F.over.hom) 2)
    letI : AlgebraicGeometry.IsIntegral T.left := (schemePower_projective_integral F 3).1
    letI : IsLocallyNoetherian T.left := (schemePower_projective_integral F 3).2.1
    letI : IsProjective T.hom := (schemePower_projective_integral F 3).2.2.1
    letI : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
      (schemePower_projective_integral F 3).2.2.2.1
    let pair := fun (b : Fin 3 → CohomologyRing F) (d : ℤ) (x : rationalChowGroup S.X d) =>
      totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint T))
        (externalCupProduct ℂ 3 (schemePowerProjTop F.over 3) b)
        (projectiveCycleClassTotal T d
          (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ T.left d).toIntLinearMap x))
    ∀ (hS : IsDeligneMumford S.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack S) (x : rationalChowGroup S.X m),
      pair a (m - (k : ℤ)) ((dmStackChernCharacter S hS).1
        (stackFiniteLocallyFree_pullback p E) r (stackFiniteLocallyFree_pullback_rank p E r hr) k m x) =
      pair ![a 0, a 1, a 2 * bundleChernCharacter F V k] m x := by
  intro T S p pair hS x
  have h := qrrFlowGRRChernPairing (2 : Fin 3) F V k E r hr hV e a m hS x
  rw [show ![a 0, a 1, a 2 * bundleChernCharacter F V k] =
      Function.update a 2 (a 2 * bundleChernCharacter F V k) by funext i; fin_cases i <;> rfl]
  exact h

end HodgeAtoms
