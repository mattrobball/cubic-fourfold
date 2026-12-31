module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.HolomorphicDeRham
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex
import Mathlib.Topology.Sheaves.LocallySurjective
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.chart_differential
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.forms_is_sheaf
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory TopologicalSpace Opposite
open TauCeti.SmoothAlmostComplexStructure (ofComplexManifold)
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

/-- A chart-normalized augmentation intertwines the holomorphic differential with the
native smooth horizontal differential. -/
@[blueprint "holomorphic_de_rham_dolbeault_horizontal"]
theorem holomorphicDeRhamDolbeaultHorizontal
    (X : Over (Spec (CommRingCat.of ℂ))) (d : ℕ) [SmoothOfRelativeDimension d X.hom] :
    let Y := ComplexPoint X
    let J := Opens.grothendieckTopology (TopCat.of Y)
    let I := sheafCompose J (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})
    let D := fun a => dolbeaultSheafComplex (E := Fin d → ℂ) Y a
    (E : ∀ a, holomorphicDeRhamSheaf X d a ⟶ I.obj ((D a).X 0)) →
    (∀ a (U : Opens (TopCat.of Y)) (z : U)
      (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d (op U)) a)
      (y : Fin d → ℂ), y ∈ chartSectionDomain X d (op U) z.val →
      y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target →
        let s := ((holomorphicDeRhamSheafificationUnit X d).f a).app (op U)
          (Submodule.Quotient.mk θ)
        TauCeti.RoughForm.inChartAt (((E a).hom.app (op U) s).val.val) z y =
          (chartEvaluation X d (op U) z.val a θ y).restrictScalars ℝ) →
    (∀ a (U : Opens (TopCat.of Y)) (s : (holomorphicDeRhamSheaf X d a).obj.obj (op U)),
      ((E (a + 1)).hom.app (op U)
        ((holomorphicDeRhamSheafDifferential X d a).hom.app (op U) s)).val =
          (ofComplexManifold (Fin d → ℂ) U).del ((E a).hom.app (op U) s).val) := by
  intro Y J I D E hChart a U s
  let J₀ := ofComplexManifold (Fin d → ℂ) U
  let α : J₀.typeForms (F := ℂ) a 0 := (E a).hom.app (op U) s
  let β : J₀.typeForms (F := ℂ) (a + 1) 0 :=
    (E (a + 1)).hom.app (op U)
      ((holomorphicDeRhamSheafDifferential X d a).hom.app (op U) s)
  let u := holomorphicDeRhamSheafificationUnit X d
  have hRepresentative (V : Opens (TopCat.of Y))
      (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d (op V)) a) :
      let s₀ := (u.f a).app (op V) (Submodule.Quotient.mk θ)
      let s₁ := (u.f (a + 1)).app (op V)
        (Submodule.Quotient.mk (Algebra.DeRham.differential ℂ
          (OpenHolomorphicFunctions X d (op V)) a θ))
      TauCeti.mextDerivₗ 𝓘(ℝ, Fin d → ℂ) a ((E a).hom.app (op V) s₀).val =
        ((E (a + 1)).hom.app (op V) s₁).val := by
    dsimp only
    apply Subtype.ext
    funext x
    let S := chartSectionDomain X d (op V) x.val
    let y := extChartAt 𝓘(ℝ, Fin d → ℂ) x x
    have hTarget : (extChartAt 𝓘(ℝ, Fin d → ℂ) x).target = S := by
      simp only [S, chartSectionDomain, extChartAt_target, extChartAt_coe_symm,
        modelWithCornersSelf_coe_symm, Function.comp_id, Set.preimage_id_eq, id_eq,
        ModelWithCorners.range_eq_univ, Set.inter_univ, Opens.chartAt_eq,
        OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
        Opens.openPartialHomeomorphSubtypeCoe_target]
    have hy : y ∈ S := hTarget ▸ mem_extChartAt_target x
    have hOpen : IsOpen S := isOpen_chartSectionDomain X d (op V) x.val
    let γ := ((E a).hom.app (op V) ((u.f a).app (op V) (Submodule.Quotient.mk θ))).val.val
    let δ := ((E (a + 1)).hom.app (op V) ((u.f (a + 1)).app (op V)
      (Submodule.Quotient.mk
        (Algebra.DeRham.differential ℂ (OpenHolomorphicFunctions X d (op V)) a θ)))).val.val
    rw [TauCeti.mextDerivₗ_apply, TauCeti.mextDeriv_def]
    change extDerivWithin (TauCeti.RoughForm.inChartAt γ x) (Set.range 𝓘(ℝ, Fin d → ℂ)) y =
      δ x
    calc
      _ = extDerivWithin (TauCeti.RoughForm.inChartAt γ x) S y := by
        rw [ModelWithCorners.range_eq_univ, extDerivWithin, extDerivWithin,
          fderivWithin_univ, fderivWithin_of_isOpen hOpen hy]
      _ = extDerivWithin
          (fun w => (chartEvaluation X d (op V) x.val a θ w).restrictScalars ℝ) S y :=
        extDerivWithin_congr' (fun w hw => hChart a V x θ w hw (hTarget.symm ▸ hw)) hy
      _ = _ := by
        rw [holomorphicDeRhamRealChartDifferential X d (op V) x.val a θ hy]
        exact (hChart (a + 1) V x _ y hy (mem_extChartAt_target x)).symm.trans
          (TauCeti.RoughForm.inChartAt_extChartAt_self δ x)
  have hd : TauCeti.mextDerivₗ 𝓘(ℝ, Fin d → ℂ) a α.val = β.val := by
    apply Subtype.ext
    funext x
    have hu : TopCat.Presheaf.IsLocallySurjective (u.f a) := by
      change Presheaf.IsLocallySurjective J (toSheafify J (holomorphicDeRhamPresheaf X d a))
      infer_instance
    obtain ⟨V, hVU, ⟨s', hs'⟩, hxV⟩ :=
      (TopCat.Presheaf.isLocallySurjective_iff (u.f a)).1 hu U s x.val x.property
    obtain ⟨θ, rfl⟩ := Submodule.Quotient.mk_surjective
      (chartEvaluationKernel X d (op V) a) s'
    let i : op U ⟶ op V := (homOfLE hVU).op
    let hinc := contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) hVU
    have hRes (b : ℕ) (t : (holomorphicDeRhamSheaf X d b).obj.obj (op U)) :
        ((E b).hom.app (op V) ((holomorphicDeRhamSheaf X d b).obj.map i t)).val =
          TauCeti.SmoothForm.mpullback (Opens.inclusion hVU) hinc
            ((E b).hom.app (op U) t).val := by
      have hNat := ConcreteCategory.congr_hom ((E b).hom.naturality i) t
      change (E b).hom.app (op V) ((holomorphicDeRhamSheaf X d b).obj.map i t) =
        (I.obj ((D b).X 0)).obj.map i ((E b).hom.app (op U) t) at hNat
      rw [hNat]
      apply Subtype.ext
      funext z
      rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_inclusion_apply hVU]
      exact dolbeaultFormsPresheaf_map_value Y b 0 U V hVU ((E b).hom.app (op U) t) z
    have hComm : u.f a ≫ (holomorphicDeRhamSheafDifferential X d a).hom =
        holomorphicDeRhamDifferential X d a ≫ u.f (a + 1) := by
      change toSheafify J (holomorphicDeRhamPresheaf X d a) ≫
          ((presheafToSheaf J AddCommGrpCat).map (holomorphicDeRhamDifferential X d a)).hom =
        holomorphicDeRhamDifferential X d a ≫ toSheafify J (holomorphicDeRhamPresheaf X d (a + 1))
      exact (toSheafify_naturality J (holomorphicDeRhamDifferential X d a)).symm
    have hCommV :
        (holomorphicDeRhamSheafDifferential X d a).hom.app (op V)
          ((u.f a).app (op V) (Submodule.Quotient.mk θ)) =
        (u.f (a + 1)).app (op V) (Submodule.Quotient.mk
          (Algebra.DeRham.differential ℂ (OpenHolomorphicFunctions X d (op V)) a θ)) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hComm (op V)) (Submodule.Quotient.mk θ)
    have hDiffNat := ConcreteCategory.congr_hom
      ((holomorphicDeRhamSheafDifferential X d a).hom.naturality i) s
    change (holomorphicDeRhamSheafDifferential X d a).hom.app (op V)
      ((holomorphicDeRhamSheaf X d a).obj.map i s) =
      (holomorphicDeRhamSheaf X d (a + 1)).obj.map i
        ((holomorphicDeRhamSheafDifferential X d a).hom.app (op U) s) at hDiffNat
    have hθ₀ :
        (u.f a).app (op V) (Submodule.Quotient.mk θ) =
          (holomorphicDeRhamSheaf X d a).obj.map i s := hs'
    have hPull :
        TauCeti.SmoothForm.mpullback (Opens.inclusion hVU) hinc
          (TauCeti.mextDerivₗ 𝓘(ℝ, Fin d → ℂ) a α.val) =
        TauCeti.SmoothForm.mpullback (Opens.inclusion hVU) hinc β.val := by
      dsimp only [α, β]
      rw [← TauCeti.SmoothForm.mextDerivₗ_mpullback, ← hRes a s, ← hθ₀,
        ← hRes (a + 1), ← hDiffNat, ← hθ₀, hCommV]
      exact hRepresentative V θ
    have hx := congrArg (fun γ : TauCeti.SmoothForm 𝓘(ℝ, Fin d → ℂ) V ℂ (a + 1) =>
      γ.val ⟨x.val, hxV⟩) hPull
    simp only [TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_inclusion_apply hVU] at hx
    have hxEq : Opens.inclusion hVU (⟨x.val, hxV⟩ : V) = x := Subtype.ext rfl
    rw [hxEq] at hx
    exact hx
  have hα := (J₀.mem_typeForms a 0 α.val).1 α.property
  have hβ := (J₀.mem_typeForms (a + 1) 0 β.val).1 β.property
  change β.val = J₀.del α.val
  calc
    β.val = J₀.typeProjection (a + 1) 0 β.val := hβ.typeProjection_self.symm
    _ = J₀.typeProjection (a + 1) 0 (TauCeti.mextDerivₗ 𝓘(ℝ, Fin d → ℂ) a α.val) :=
      (congrArg (J₀.typeProjection (a + 1) 0) hd).symm
    _ = J₀.del α.val := hα.del_eq.symm

end HodgeAtoms
