module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.singular_to_de_rham_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component

@[expose] public section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ComplexPoint
open scoped ContDiff DirectSum Manifold

/-- After the degreewise coefficient and singular-to-de Rham comparisons, the de Rham Hodge piece
is the geometric Hodge component in lifted complex singular cohomology. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.piece_comparison.geometric_hodge_component"]
theorem hodgeWeightSpaces_geometricHodgeComponent (Y : SmoothProjectiveComplexVariety) :
    let T := TopCat.of Y.analyticPoint
    let HC : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
    let DR : ℕ → Type 1 := fun k => DeRhamHypercohomology Y.over (k : ℤ)
    let beta : DirectSum ℕ HC ≃ₗ[ℂ] DirectSum ℕ DR :=
      DirectSum.congrLinearEquiv fun k : ℕ =>
        (actualComplexPointSingularCohomologyULiftIso Y.over ℂ k).toLinearEquiv.trans
          (singularToDeRhamComparison Y.over k)
    let d := TopologicalSpace.dim Y.scheme
    letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
    let drPiece : ℤ → ℤ → Submodule ℂ (DirectSum ℕ DR) := fun p q =>
      (hodgePiece Y.over p q ((p + q).toNat : ℤ)).map
        (DirectSum.lof ℂ ℕ DR (p + q).toNat)
    let piece : ℕ → ℕ → Submodule ℂ (DirectSum ℕ HC) := fun p q =>
      (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint p q).map
        (DirectSum.lof ℂ ℕ HC (p + q))
    ∀ p q : ℤ, 0 ≤ p → 0 ≤ q →
      (drPiece p q).map beta.symm.toLinearMap = piece p.toNat q.toNat := by
  intro T HC DR beta d drPiece piece p q hp hq
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hp
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hq
  classical
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
  have hIsoEq : ∀ k : ℕ,
      actualComplexPointSingularCohomologyULiftIso Y.over ℂ k =
        (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) k).mapIso
          (singularCochainULiftIso ℂ T).1 := by
    intro k
    apply Iso.ext
    unfold actualComplexPointSingularCohomologyULiftIso singularCochainULiftIso
    dsimp only [Functor.mapIso_hom]
    congr 1
  have hUL : (HodgeAtoms.hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint m n).map
        ((actualComplexPointSingularCohomologyULiftIso Y.over ℂ (m + n)).toLinearEquiv.toLinearMap) =
      (HodgeAtoms.deRhamClass (E := Fin d → ℂ) Y.analyticPoint).2 m n := by
    let fIso := (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (m + n)).mapIso
      (singularCochainULiftIso ℂ T).1
    have hfEq : (actualComplexPointSingularCohomologyULiftIso Y.over ℂ (m + n)).toLinearEquiv.toLinearMap =
        fIso.hom.hom := by
      rw [hIsoEq (m + n)]
      rfl
    rw [hfEq]
    unfold hodgeComponentULift
    have hcomp_id : fIso.hom.hom.comp fIso.inv.hom = LinearMap.id := by
      ext z
      exact ConcreteCategory.congr_hom fIso.inv_hom_id z
    exact (Submodule.map_comp fIso.inv.hom fIso.hom.hom _).symm.trans
      (by rw [hcomp_id]; exact Submodule.map_id _)
  have hΦ := singularToDeRhamComparison_hodgePiece d Y.over m n
  have h1 : (piece m n).map beta.toLinearMap = drPiece (m : ℤ) (n : ℤ) := by
    have hbeta : beta = DirectSum.congrLinearEquiv fun k : ℕ =>
        (actualComplexPointSingularCohomologyULiftIso Y.over ℂ k).toLinearEquiv.trans
          (singularToDeRhamComparison Y.over k) := rfl
    have hpiece : piece = fun p q =>
        (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint p q).map
          (DirectSum.lof ℂ ℕ HC (p + q)) := rfl
    have hdr : drPiece = fun p q =>
        (hodgePiece Y.over p q ((p + q).toNat : ℤ)).map
          (DirectSum.lof ℂ ℕ DR (p + q).toNat) := rfl
    simp only [hpiece, hdr, hbeta, DirectSum.congrLinearEquiv_toLinearMap]
    have hcomp : (DirectSum.lmap fun k : ℕ =>
        (((actualComplexPointSingularCohomologyULiftIso Y.over ℂ k).toLinearEquiv.trans
          (singularToDeRhamComparison Y.over k)).toLinearMap)).comp
          (DirectSum.lof ℂ ℕ HC (m + n)) =
        (DirectSum.lof ℂ ℕ DR (m + n)).comp
          (((actualComplexPointSingularCohomologyULiftIso Y.over ℂ (m + n)).toLinearEquiv.trans
            (singularToDeRhamComparison Y.over (m + n))).toLinearMap) := by
      apply LinearMap.ext
      intro z
      simp only [LinearMap.comp_apply]
      exact DirectSum.lmap_lof (R := ℂ)
        (fun k : ℕ => (((actualComplexPointSingularCohomologyULiftIso Y.over ℂ k).toLinearEquiv.trans
          (singularToDeRhamComparison Y.over k)).toLinearMap)) (m + n) z
    have htoNat : ((m : ℤ) + (n : ℤ)).toNat = m + n := by
      rw [← Nat.cast_add, Int.toNat_natCast]
    calc ((hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint m n).map
            (DirectSum.lof ℂ ℕ HC (m + n))).map
          (DirectSum.lmap fun k : ℕ =>
            (((actualComplexPointSingularCohomologyULiftIso Y.over ℂ k).toLinearEquiv.trans
              (singularToDeRhamComparison Y.over k)).toLinearMap))
        = (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint m n).map
          ((DirectSum.lmap fun k : ℕ =>
            (((actualComplexPointSingularCohomologyULiftIso Y.over ℂ k).toLinearEquiv.trans
              (singularToDeRhamComparison Y.over k)).toLinearMap)).comp
            (DirectSum.lof ℂ ℕ HC (m + n))) := (Submodule.map_comp _ _ _).symm
      _ = (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint m n).map
          ((DirectSum.lof ℂ ℕ DR (m + n)).comp
            (((actualComplexPointSingularCohomologyULiftIso Y.over ℂ (m + n)).toLinearEquiv.trans
              (singularToDeRhamComparison Y.over (m + n))).toLinearMap)) := by
            rw [hcomp]
      _ = (((hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint m n).map
              (((actualComplexPointSingularCohomologyULiftIso Y.over ℂ (m + n)).toLinearEquiv.trans
                (singularToDeRhamComparison Y.over (m + n))).toLinearMap)).map
              (DirectSum.lof ℂ ℕ DR (m + n))) :=
            Submodule.map_comp _ _ _
      _ = (hodgePiece Y.over (m : ℤ) (n : ℤ) ((m + n : ℕ) : ℤ)).map
            (DirectSum.lof ℂ ℕ DR (m + n)) := by
            have htr : (((actualComplexPointSingularCohomologyULiftIso Y.over ℂ (m + n)).toLinearEquiv.trans
                (singularToDeRhamComparison Y.over (m + n))).toLinearMap) =
                (singularToDeRhamComparison Y.over (m + n)).toLinearMap.comp
                  ((actualComplexPointSingularCohomologyULiftIso Y.over ℂ (m + n)).toLinearEquiv.toLinearMap) :=
              LinearEquiv.coe_trans
            calc (((hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint m n).map
                    (((actualComplexPointSingularCohomologyULiftIso Y.over ℂ (m + n)).toLinearEquiv.trans
                      (singularToDeRhamComparison Y.over (m + n))).toLinearMap)).map
                  (DirectSum.lof ℂ ℕ DR (m + n)))
                = Submodule.map (DirectSum.lof ℂ ℕ DR (m + n))
                    ((hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint m n).map
                      ((singularToDeRhamComparison Y.over (m + n)).toLinearMap.comp
                        ((actualComplexPointSingularCohomologyULiftIso Y.over ℂ (m + n)).toLinearEquiv.toLinearMap))) := by
                      rw [htr]
              _ = Submodule.map (DirectSum.lof ℂ ℕ DR (m + n))
                    (((hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint m n).map
                      ((actualComplexPointSingularCohomologyULiftIso Y.over ℂ (m + n)).toLinearEquiv.toLinearMap)).map
                      (singularToDeRhamComparison Y.over (m + n)).toLinearMap) :=
                      congrArg (Submodule.map (DirectSum.lof ℂ ℕ DR (m + n)))
                        (Submodule.map_comp _ _ _)
              _ = Submodule.map (DirectSum.lof ℂ ℕ DR (m + n))
                    ((HodgeAtoms.deRhamClass (E := Fin d → ℂ) Y.analyticPoint).2 m n |>.map
                      (singularToDeRhamComparison Y.over (m + n)).toLinearMap) := by
                    rw [hUL]
              _ = Submodule.map (DirectSum.lof ℂ ℕ DR (m + n))
                    (hodgePiece Y.over (m : ℤ) (n : ℤ) ((m + n : ℕ) : ℤ)) := by
                    exact congrArg (Submodule.map (DirectSum.lof ℂ ℕ DR (m + n))) hΦ
      _ = (hodgePiece Y.over (m : ℤ) (n : ℤ) (((m : ℤ) + (n : ℤ)).toNat : ℤ)).map
            (DirectSum.lof ℂ ℕ DR ((m : ℤ) + (n : ℤ)).toNat) := by
              rw [← htoNat]
  exact (Submodule.map_symm_eq_iff beta).mpr h1

end HodgeAtoms
