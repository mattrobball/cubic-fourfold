module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.projective_space_span
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.geometricHodgeFacts
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Topology.Instances.ENat

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ComplexPoint
open HodgeAtoms.TwistInvariance
open scoped ContDiff DirectSum Manifold

namespace HodgeAtoms.Offline

/-- The holomorphic de Rham Hodge pieces of complex projective space are diagonal. -/
@[blueprint "projective_space_de_rham_hodge_diagonal"]
theorem projectiveSpaceDeRhamHodgeDiagonal (n : ℕ) :
    let X := Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))
    letI : AlgebraicGeometry.IsIntegral X.left := ((geometricHodgeFacts).2 n).1
    letI : Smooth X.hom := by
      have hdim : SmoothOfRelativeDimension n X.hom :=
        HodgeAtoms.projective_space_smooth_relative_dimension n
      exact SmoothOfRelativeDimension.smooth n X.hom
    ∀ p q : ℕ, p ≠ q → hodgePiece X (p : ℤ) (q : ℤ) ((p + q : ℕ) : ℤ) = ⊥ := by
  classical
  intro X p q hpq
  let hI : AlgebraicGeometry.IsIntegral X.left := ((geometricHodgeFacts).2 n).1
  let hS : Smooth X.hom :=
    have hdim : SmoothOfRelativeDimension n X.hom :=
      HodgeAtoms.projective_space_smooth_relative_dimension n
    SmoothOfRelativeDimension.smooth n X.hom
  let V : SmoothProjectiveComplexVariety :=
    { scheme := X.left
      structureMap := X.hom
      isIntegral := hI
      smooth := hS
      projective := ((geometricHodgeFacts).2 n).2 }
  let d := TopologicalSpace.dim X.left
  letI : AlgebraicGeometry.IsIntegral X.left := hI
  letI : Smooth X.hom := hS
  letI : IsProjective X.hom := V.projective
  letI : SmoothOfRelativeDimension d X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.left) X.hom)
  letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X) :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ (ComplexPoint X))
  let T := TopCat.of (ComplexPoint X)
  let HC : ℕ → Type := fun k =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
  let E : ℕ → Type 1 := fun k => DeRhamHypercohomology X (k : ℤ)
  let C : ∀ a b : ℕ, Submodule ℂ (HC (a + b)) :=
    hodgeComponentULift (E := Fin d → ℂ) (ComplexPoint X)
  let Cdiag : ∀ k : ℕ, Submodule ℂ (HC (2 * k)) := fun k => (two_mul k).symm ▸ C k k
  obtain ⟨Φ, hΦ⟩ := hodgeComponent_hodgePiece_comparison X d
  let iso := fun k => (HomologicalComplex.homologyFunctor (ModuleCat ℂ)
    (ComplexShape.up ℕ) k).mapIso (singularCochainULiftIso ℂ T).1
  let e : ∀ k : ℕ, HC k ≃ₗ[ℂ] E k := fun k => (iso k).toLinearEquiv.trans (Φ k)
  have hOn (a b : ℕ) :
      (C a b).map (e (a + b)).toLinearMap = hodgePiece X a b ((a + b : ℕ) : ℤ) := by
    change (((deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2 a b).map
      (iso (a + b)).inv.hom).map (e (a + b)).toLinearMap = _
    have hcomp :
        (e (a + b)).toLinearMap.comp (iso (a + b)).inv.hom = (Φ (a + b)).toLinearMap := by
      apply LinearMap.ext
      intro x
      change Φ (a + b) ((iso (a + b)).toLinearEquiv
        ((iso (a + b)).toLinearEquiv.symm x)) = Φ (a + b) x
      rw [LinearEquiv.apply_symm_apply]
    calc
      _ = ((deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2 a b).map
          ((e (a + b)).toLinearMap.comp (iso (a + b)).inv.hom) :=
        (Submodule.map_comp (iso (a + b)).inv.hom (e (a + b)).toLinearMap _).symm
      _ = _ := by rw [hcomp]; exact hΦ a b
  let Q : ℕ × ℕ → Submodule ℂ (⨁ k, E k) := fun i =>
    (hodgePiece X i.1 i.2 ((i.1 + i.2 : ℕ) : ℤ)).map (DirectSum.lof ℂ ℕ E (i.1 + i.2))
  let U : Submodule ℂ (⨁ k, E k) := ⨆ k : ℕ, Q (k, k)
  let F : (⨁ k, HC k) →ₗ[ℂ] (⨁ k, E k) := DirectSum.lmap fun k => (e k).toLinearMap
  have hDiag (k m : ℕ) (hm : k + k = m) (y : HC m)
      (hy : y ∈ (hm ▸ C k k : Submodule ℂ (HC m))) :
      F (DirectSum.lof ℂ ℕ HC m y) ∈ Q (k, k) := by
    subst m
    dsimp only [F]
    rw [DirectSum.lmap_lof]
    have hy' : e (k + k) y ∈ hodgePiece X k k ((k + k : ℕ) : ℤ) :=
      hOn k k ▸ Submodule.mem_map_of_mem hy
    exact Submodule.mem_map_of_mem hy'
  let A := complexifiedRationalHodgeClassSpace (ComplexPoint X) Cdiag
  have hSpan : A = ⊤ :=
    (projectiveSpaceSchemeHodgeSpan V n ⟨Iso.refl _⟩).1
  have hMap : A ≤ U.comap F := by
    change complexifiedRationalHodgeClassSpace (ComplexPoint X) Cdiag ≤ _
    unfold complexifiedRationalHodgeClassSpace
    apply Submodule.span_le.mpr
    rintro _ ⟨k, x, hx, rfl⟩
    exact (le_iSup (fun j => Q (j, j)) k)
      (hDiag k (2 * k) (two_mul k).symm _ hx)
  have hU : U = ⊤ := by
    have hSurj : Function.Surjective F :=
      (DirectSum.lmap_surjective (f := fun k => (e k).toLinearMap)).2 fun k => (e k).surjective
    apply top_unique
    rw [← LinearMap.range_eq_top.mpr hSurj, ← Submodule.map_top, ← hSpan]
    exact Submodule.map_le_iff_le_comap.mpr hMap
  have hInternal : DirectSum.IsInternal Q :=
    isInternal_gradedPieces (fun a b k => hodgePiece X a b (k : ℤ)) (hodgePiece_isInternal X)
  have hInd := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hInternal).1
  have hDisj : Disjoint (Q (p, q)) U := by
    apply (hInd (p, q)).mono_right
    refine iSup_le fun k => le_iSup_of_le (k, k) (le_iSup_of_le ?_ le_rfl)
    intro heq
    exact hpq ((congrArg Prod.fst heq).symm.trans (congrArg Prod.snd heq))
  apply le_antisymm _ bot_le
  intro x hx
  have h' : DirectSum.lof ℂ ℕ E (p + q) x = 0 :=
    Submodule.disjoint_def.mp hDisj _
      (Submodule.mem_map_of_mem hx) (by rw [hU]; trivial)
  apply (Submodule.mem_bot ℂ).mpr
  have hzero := congrArg (DirectSum.component ℂ ℕ E (p + q)) h'
  simpa only [DirectSum.component.lof_self, map_zero] using hzero

end HodgeAtoms.Offline
