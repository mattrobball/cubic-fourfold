module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_hom
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_iso.api
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import TauCeti.AlgebraicGeometry.RelativeProj.Veronese
import TauCeti.AlgebraicGeometry.RelativeProj.Map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_section_maps.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_chart.api
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Veronese

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

/-- The Hodge Veronese section maps are TauCeti's graded Veronese section maps, in both
directions. -/
private theorem veroneseSectionMaps_eq_tauCeti_wt {X : Scheme} (D : QuasicoherentSheaf X)
    (U : X.Opens) :
    (veroneseSectionMaps ((gradedSymmetricAlgebra X).obj D) 2).1 U =
      ((gradedSymmetricAlgebra X).obj D).obj.veroneseSectionsGradedHom 2 U ∧
    (veroneseSectionMaps ((gradedSymmetricAlgebra X).obj D) 2).2 U =
      ((gradedSymmetricAlgebra X).obj D).obj.veroneseSectionsGradedInv 2 U := by
  have h1 : (veroneseSectionMaps ((gradedSymmetricAlgebra X).obj D) 2).1 U =
      ((gradedSymmetricAlgebra X).obj D).obj.veroneseSectionsGradedHom 2 U := by
    apply GradedRingHom.ext
    intro x
    induction x using DirectSum.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | of k a =>
      have hf := veroneseSectionMaps_fst_of ((gradedSymmetricAlgebra X).obj D) 2 U k a
      simp only [RingHom.toFun_eq_coe] at hf
      have hg := CommMon.coe_veroneseSectionsGradedHom_apply
        (A := ((gradedSymmetricAlgebra X).obj D).obj) (d := 2) (U := U)
        (DirectSum.of
          (fun j ↦ Γ((((gradedSymmetricAlgebra X).obj D).obj.veronese 2).X j, U)) k a)
      apply Subtype.ext
      exact (congrArg Subtype.val hf).trans
        (hg.trans (CommMon.veroneseSectionsAlgHom_of
          (A := ((gradedSymmetricAlgebra X).obj D).obj) (d := 2) (U := U) k a)).symm
    | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; exact (map_add _ _ _).symm
  refine ⟨h1, ?_⟩
  have hinvH : ∀ z : TauCeti.GradedAlgebra.veronese
        (((gradedSymmetricAlgebra X).obj D).obj.gradedSectionsGrading U) 2,
      (veroneseSectionMaps ((gradedSymmetricAlgebra X).obj D) 2).1 U
        ((veroneseSectionMaps ((gradedSymmetricAlgebra X).obj D) 2).2 U z) = z :=
    (veroneseSectionMaps_inverse ((gradedSymmetricAlgebra X).obj D) 2 U).2
  apply GradedRingHom.ext
  intro z
  have e1 := hinvH z
  rw [h1] at e1
  have e2 := congrArg
    (((gradedSymmetricAlgebra X).obj D).obj.veroneseSectionsGradedInv 2 U) e1
  exact (((gradedSymmetricAlgebra X).obj D).obj.veroneseSectionsGradedHom_leftInverse 2 U
    ((veroneseSectionMaps ((gradedSymmetricAlgebra X).obj D) 2).2 U z)).symm.trans e2

/-- The inverse Hodge chart Veronese isomorphism and the inverse TauCeti chart Veronese
isomorphism agree on points of the chart over an affine open. -/
private theorem relativeProjVeroneseChartIso_inv_eq_wt {X : Scheme} (D : QuasicoherentSheaf X)
    (W : X.AffineZariskiSite)
    (pt0 : Proj ((((gradedSymmetricAlgebra X).obj D).obj).gradedSectionsGrading W.toOpens)) :
    (relativeProjVeroneseChartIso ((gradedSymmetricAlgebra X).obj D) 2 W).inv pt0 =
      ((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2
          W.toOpens).inv pt0 := by
  have hmaps2 := (veroneseSectionMaps_eq_tauCeti_wt D W.toOpens).2
  have hpoint : ∀ y : Proj
        ((veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D) 2).obj.gradedSectionsGrading
          W.toOpens),
      (relativeProjVeroneseChartIso ((gradedSymmetricAlgebra X).obj D) 2 W).hom y =
        ((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2
          W.toOpens).hom y := by
    intro y
    have hH1 : (relativeProjVeroneseChartIso ((gradedSymmetricAlgebra X).obj D) 2 W).hom y =
        ((Proj.mapIso ((veroneseSectionMaps ((gradedSymmetricAlgebra X).obj D) 2).2 W.toOpens)
          ((veroneseSectionMaps ((gradedSymmetricAlgebra X).obj D) 2).1 W.toOpens)
          (veroneseSectionMaps_inverse ((gradedSymmetricAlgebra X).obj D) 2
            W.toOpens).1 (veroneseSectionMaps_inverse ((gradedSymmetricAlgebra X).obj D) 2
            W.toOpens).2).hom ≫
          (Proj.veroneseIso (((gradedSymmetricAlgebra X).obj D).obj.gradedSectionsGrading
            W.toOpens) 2).hom) y :=
      congrFun (congrArg (fun f => f.base) (relativeProjVeroneseChartIso_hom
        ((gradedSymmetricAlgebra X).obj D) 2 W)) y
    rw [Proj.mapIso_hom] at hH1
    have hH : (relativeProjVeroneseChartIso ((gradedSymmetricAlgebra X).obj D) 2 W).hom y =
        (Proj.veroneseIso (((gradedSymmetricAlgebra X).obj D).obj.gradedSectionsGrading
          W.toOpens) 2).hom
          (Proj.map ((veroneseSectionMaps ((gradedSymmetricAlgebra X).obj D) 2).2 W.toOpens)
            _ y) := hH1
    have hT : ((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2
          W.toOpens).hom y =
        (Proj.veroneseIso (((gradedSymmetricAlgebra X).obj D).obj.gradedSectionsGrading
          W.toOpens) 2).hom
          (Proj.map ((((gradedSymmetricAlgebra X).obj D).obj).veroneseSectionsGradedInv 2
            W.toOpens) _ y) :=
      congrFun (congrArg (fun f => f.base)
        (CommMon.relativeProjVeroneseChartIso_hom (((gradedSymmetricAlgebra X).obj D).obj) 2
          W.toOpens)) y
    have hmap0 : Proj.map ((veroneseSectionMaps ((gradedSymmetricAlgebra X).obj D) 2).2
          W.toOpens) _ =
        Proj.map ((((gradedSymmetricAlgebra X).obj D).obj).veroneseSectionsGradedInv 2
          W.toOpens) _ :=
      Proj.map_congr hmaps2
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (Function.LeftInverse.surjective
            (veroneseSectionMaps_inverse ((gradedSymmetricAlgebra X).obj D) 2
              W.toOpens).1))
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (CommMon.veroneseSectionsGradedHom_leftInverse
            (((gradedSymmetricAlgebra X).obj D).obj) 2 W.toOpens).surjective)
    have hmap : Proj.map ((veroneseSectionMaps ((gradedSymmetricAlgebra X).obj D) 2).2
          W.toOpens) _ y =
        Proj.map ((((gradedSymmetricAlgebra X).obj D).obj).veroneseSectionsGradedInv 2
          W.toOpens) _ y :=
      congrFun (congrArg (fun f => f.base) hmap0) y
    rw [hH, hT, hmap]
  have h1 : ((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2
        W.toOpens).hom
      (((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2
        W.toOpens).inv pt0) = pt0 :=
    congrFun (congrArg (fun f => f.base) ((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2 W.toOpens).inv_hom_id) pt0
  have h2 : (relativeProjVeroneseChartIso ((gradedSymmetricAlgebra X).obj D) 2 W).hom
      ((relativeProjVeroneseChartIso ((gradedSymmetricAlgebra X).obj D) 2 W).inv pt0) =
      pt0 :=
    congrFun (congrArg (fun f => f.base) (relativeProjVeroneseChartIso ((gradedSymmetricAlgebra X).obj D) 2 W).inv_hom_id) pt0
  have heq : ((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2
        W.toOpens).hom
      (((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2
        W.toOpens).inv pt0) =
      ((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2
        W.toOpens).hom
        ((relativeProjVeroneseChartIso ((gradedSymmetricAlgebra X).obj D) 2 W).inv pt0) :=
    h1.trans (h2.symm.trans (hpoint _))
  have h3 := congrArg (fun y => ((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2 W.toOpens).inv y) heq
  have hs1 : ((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2
        W.toOpens).inv
      (((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2
        W.toOpens).hom
        (((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2
          W.toOpens).inv pt0)) =
      ((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2
        W.toOpens).inv pt0 :=
    congrFun (congrArg (fun f => f.base) ((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2 W.toOpens).hom_inv_id) (((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2 W.toOpens).inv pt0)
  have hs2 : ((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2
        W.toOpens).inv
      (((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2
        W.toOpens).hom
        ((relativeProjVeroneseChartIso ((gradedSymmetricAlgebra X).obj D) 2 W).inv pt0)) =
      (relativeProjVeroneseChartIso ((gradedSymmetricAlgebra X).obj D) 2 W).inv pt0 :=
    congrFun (congrArg (fun f => f.base) ((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2 W.toOpens).hom_inv_id) ((relativeProjVeroneseChartIso ((gradedSymmetricAlgebra X).obj D) 2 W).inv pt0)
  rw [hs1, hs2] at h3
  exact h3.symm

/-- On the chart over an affine open, the inverse relative Veronese isomorphism sends the chart
point to the Veronese chart point mapping to it under the chart Veronese isomorphism. -/
private theorem relativeProjVeroneseInv_cover_apply_wt {X : Scheme} (D : QuasicoherentSheaf X)
    (W : X.AffineZariskiSite)
    (pt0 : Proj ((((gradedSymmetricAlgebra X).obj D).obj).gradedSectionsGrading W.toOpens)) :
    ((Over.forget X).mapIso (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D) 2)).inv
        ((((gradedSymmetricAlgebra X).obj D).obj).relativeProjCover.f W pt0) =
      (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D) 2).obj.relativeProjCover.f W
        (((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2
          W.toOpens).inv pt0) := by
  set w0 := (((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2
    W.toOpens).inv pt0) with hw0def
  have hw0eq : (relativeProjVeroneseChartIso ((gradedSymmetricAlgebra X).obj D) 2 W).inv pt0 =
      w0 :=
    relativeProjVeroneseChartIso_inv_eq_wt D W pt0
  have hcov := relativeProjVeroneseIso_cover_hom ((gradedSymmetricAlgebra X).obj D) 2 W
  have hchartpt : (relativeProjVeroneseChartIso ((gradedSymmetricAlgebra X).obj D) 2 W).hom
      w0 = pt0 := by
    rw [← hw0eq]
    have h := congrFun (congrArg (fun f => f.base)
      (relativeProjVeroneseChartIso ((gradedSymmetricAlgebra X).obj D) 2 W).inv_hom_id) pt0
    exact h
  have h1 : ((Over.forget X).mapIso
        (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D) 2)).hom
      (((Over.forget X).mapIso
        (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D) 2)).inv
        ((((gradedSymmetricAlgebra X).obj D).obj).relativeProjCover.f W pt0)) =
      (((gradedSymmetricAlgebra X).obj D).obj).relativeProjCover.f W pt0 :=
    congrFun (congrArg (fun f => f.base) ((Over.forget X).mapIso
      (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D) 2)).inv_hom_id) _
  have h2 : ((Over.forget X).mapIso
        (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D) 2)).hom
      ((veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D) 2).obj.relativeProjCover.f W
        w0) = (((gradedSymmetricAlgebra X).obj D).obj).relativeProjCover.f W pt0 := by
    have h' : ((Over.forget X).mapIso
          (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D) 2)).hom
        ((veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D) 2).obj.relativeProjCover.f W
          w0) =
        (((gradedSymmetricAlgebra X).obj D).obj).relativeProjCover.f W
          ((relativeProjVeroneseChartIso ((gradedSymmetricAlgebra X).obj D) 2 W).hom w0) :=
      congrFun (congrArg (fun f => f.base) hcov) w0
    rw [hchartpt] at h'
    exact h'
  have heq : ((Over.forget X).mapIso
        (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D) 2)).hom
      (((Over.forget X).mapIso
        (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D) 2)).inv
        ((((gradedSymmetricAlgebra X).obj D).obj).relativeProjCover.f W pt0)) =
      ((Over.forget X).mapIso
        (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D) 2)).hom
      ((veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D) 2).obj.relativeProjCover.f W
        w0) :=
    h1.trans h2.symm
  have h3 := congrArg (fun y => ((Over.forget X).mapIso
    (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D) 2)).inv y) heq
  have hs1 : ((Over.forget X).mapIso
        (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D) 2)).inv
      (((Over.forget X).mapIso
        (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D) 2)).hom
        (((Over.forget X).mapIso
          (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D) 2)).inv
          ((((gradedSymmetricAlgebra X).obj D).obj).relativeProjCover.f W pt0))) =
      ((Over.forget X).mapIso
        (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D) 2)).inv
        ((((gradedSymmetricAlgebra X).obj D).obj).relativeProjCover.f W pt0) :=
    congrFun (congrArg (fun f => f.base) ((Over.forget X).mapIso
      (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D) 2)).hom_inv_id) _
  have hs2 : ((Over.forget X).mapIso
        (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D) 2)).inv
      (((Over.forget X).mapIso
        (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D) 2)).hom
        ((veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D) 2).obj.relativeProjCover.f W
          w0)) =
      (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D) 2).obj.relativeProjCover.f W
        w0 :=
    congrFun (congrArg (fun f => f.base) ((Over.forget X).mapIso
      (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D) 2)).hom_inv_id) _
  rw [hs1, hs2] at h3
  exact h3

/-- Transport of nonvanishing along the quadratic Veronese embedding: if a homogeneous section
`t` of degree `d` of `Sym (Sym² E)` over `W` lies outside the homogeneous prime of the chart
point `z` over `W` mapping to the Veronese image of `pt`, then its image in the symmetric
algebra of `E(W)` under the quadratic Veronese graded map and the chart identifications is a
homogeneous element of degree `2 * d` lying outside the homogeneous prime of the chart point
`qW` of `pt` over `W`. -/
@[blueprint "weight_section_veronese_transport"]
theorem veroneseImageSection_notMem_chartPrime {X : Scheme}
    (E : X.Modules) [E.IsQuasicoherent] :
    let D₀ : QuasicoherentSheaf X := ⟨E, inferInstance⟩
    let D₂ : QuasicoherentSheaf X :=
      ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj E, inferInstance⟩
    let A := ((gradedSymmetricAlgebra X).obj D₂).obj
    ∀ (pt : E.projectiveBundle) (W : X.AffineZariskiSite)
      (z : Proj (A.gradedSectionsGrading W.toOpens)),
      A.relativeProjCover.f W z =
          (Stack.projectiveBundleIsoRelativeProj D₂).hom (quadraticVeroneseMap D₀ pt) →
    ∀ (qW : affineProjectiveBundle Γ(X, W.toOpens) Γ(E, W.toOpens)),
      (projectiveBundleGluingData E).cover.f ⟨W.toOpens, W.property⟩ qW = pt →
    ∀ (d : ℕ) (t : Γ(A.X d, W.toOpens)),
      DirectSum.of (fun n ↦ Γ(A.X n, W.toOpens)) d t ∉ z.asHomogeneousIdeal.toIdeal →
      ∃ T ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, W.toOpens) Γ(E, W.toOpens)
          (2 * d),
        T ∉ qW.asHomogeneousIdeal.toIdeal ∧
        gradedSymmetricAlgebraSectionsEquiv D₀ W.property T =
          (((gradedSymmetricAlgebra X).obj D₀).obj).veroneseSectionsAlgHom 2 W.toOpens
            (CommMon.gradedSectionsGradedHom (quadraticVeroneseAlgebraHom D₀).hom
              W.toOpens (DirectSum.of (fun n ↦ Γ(A.X n, W.toOpens)) d t)) := by
  intro D₀ D₂ A pt W z hz qW hqW d t ht
  classical
  set A0 : CommMon (GradedObject ℕ X.Modules) := ((gradedSymmetricAlgebra X).obj D₀).obj
  set φ := (quadraticVeroneseAlgebraHom D₀).hom
  set φW := CommMon.gradedSectionsGradedHom φ W.toOpens
  set equiv0 := gradedSymmetricAlgebraSectionsEquiv D₀ W.property
  set that := DirectSum.of (fun n ↦ Γ(A.X n, W.toOpens)) d t with hthatdef
  have hthatmem : that ∈ A.gradedSectionsGrading W.toOpens d :=
    A.of_mem_gradedSectionsGrading d t
  have hφtmem : φW that ∈
      (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D₀) 2).obj.gradedSectionsGrading
        W.toOpens d :=
    φW.map_mem hthatmem
  have hTA0 : A0.veroneseSectionsAlgHom 2 W.toOpens (φW that) ∈
      A0.gradedSectionsGrading W.toOpens (2 * d) :=
    CommMon.veroneseSectionsAlgHom_mem_gradedSectionsGrading A0 2 W.toOpens
      (show φW that ∈ (A0.veronese 2).gradedSectionsGrading W.toOpens d from hφtmem)
  set T : SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens) :=
    equiv0.symm (A0.veroneseSectionsAlgHom 2 W.toOpens (φW that)) with hTdef
  have hTeq : equiv0 T = A0.veroneseSectionsAlgHom 2 W.toOpens (φW that) :=
    AlgEquiv.apply_symm_apply equiv0 _
  have hThomog : T ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, W.toOpens)
      Γ(E, W.toOpens) (2 * d) :=
    (gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff D₀ W.property (2 * d) T).mp
      (by rw [hTeq]; exact hTA0)
  refine ⟨T, hThomog, ?_, hTeq⟩
  set pt0 := Stack.projectiveBundleChartToRelProj D₀ ⟨W.toOpens, W.property⟩ qW
  set w0 := (A0.relativeProjVeroneseChartIso 2 W.toOpens).inv pt0
  have hirr : HomogeneousIdeal.irrelevant
        ((veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D₀) 2).obj.gradedSectionsGrading
          W.toOpens) ≤
      (HomogeneousIdeal.irrelevant
        (((gradedSymmetricAlgebra X).obj
          ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D₀.obj, inferInstance⟩).obj.gradedSectionsGrading
          W.toOpens)).map φW := by
    apply HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range
    intro i hi
    haveI : Epi (φ.hom.hom i) := quadraticVeroneseAlgebraHom_epi D₀ i hi
    exact CommMon.grade_subset_range_gradedSectionsGradedHom_of_epi φ W.toOpens W.property i
  have hw0eq : (relativeProjVeroneseChartIso ((gradedSymmetricAlgebra X).obj D₀) 2 W).inv pt0 =
      w0 :=
    relativeProjVeroneseChartIso_inv_eq_wt D₀ W pt0
  set hφdef : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant
        ((veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D₀) 2).obj.gradedSectionsGrading U) ≤
      (HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U)).map
        (CommMon.gradedSectionsGradedHom φ U) :=
    fun U hU ↦
      HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _ fun i hi ↦
        have := quadraticVeroneseAlgebraHom_epi D₀ i hi
        CommMon.grade_subset_range_gradedSectionsGradedHom_of_epi φ U hU i with hφdef_def
  have hA : A0.relativeProjCover.f W pt0 =
      (Stack.projectiveBundleIsoRelativeProj D₀).hom pt := by
    have hmorph : (projectiveBundleGluingData E).cover.f ⟨W.toOpens, W.property⟩ ≫
          (Stack.projectiveBundleIsoRelativeProj D₀).hom =
        Stack.projectiveBundleChartToRelProj D₀ ⟨W.toOpens, W.property⟩ ≫
          A0.relativeProjCover.f W := by
      exact colimit.ι_desc _ _
    have h' : (Stack.projectiveBundleIsoRelativeProj D₀).hom
        ((projectiveBundleGluingData E).cover.f ⟨W.toOpens, W.property⟩ qW) =
        A0.relativeProjCover.f W pt0 :=
      congrFun (congrArg (fun f => f.base) hmorph) qW
    rw [hqW] at h'
    exact h'.symm
  have hB : ((Over.forget X).mapIso
        (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D₀) 2)).inv
        (A0.relativeProjCover.f W pt0) =
      (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D₀) 2).obj.relativeProjCover.f W w0 :=
    relativeProjVeroneseInv_cover_apply_wt D₀ W pt0
  have hC : A.relativeProjCover.f W (Proj.map φW hirr w0) =
      CommMon.relativeProjMap φ hφdef
        ((veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D₀) 2).obj.relativeProjCover.f W
          w0) := by
    have hC0 := CommMon.relativeProjCover_f_relativeProjMap φ hφdef W
    rw [CommMon.relativeProjFunctorMap_app] at hC0
    exact (congrFun (congrArg (fun f => f.base) hC0) w0).symm
  have hP : Proj.map φW hirr w0 = z := by
    have hglob : A.relativeProjCover.f W (Proj.map φW hirr w0) =
        A.relativeProjCover.f W z := by
      have hdef' : quadraticVeroneseMap D₀ pt =
          (Stack.projectiveBundleIsoRelativeProj D₂).inv
            (CommMon.relativeProjMap φ hφdef
              (((Over.forget X).mapIso
                (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D₀) 2)).inv
                ((Stack.projectiveBundleIsoRelativeProj D₀).hom pt))) :=
        congrFun (congrArg (fun f => f.base) (quadraticVeroneseMap_def D₀)) pt
      rw [hC, ← hB, hA, hz, hdef']
      have key : (Stack.projectiveBundleIsoRelativeProj D₂).hom
          ((Stack.projectiveBundleIsoRelativeProj D₂).inv
            (CommMon.relativeProjMap φ hφdef
              (((Over.forget X).mapIso
                (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D₀) 2)).inv
                ((Stack.projectiveBundleIsoRelativeProj D₀).hom pt)))) =
          CommMon.relativeProjMap φ hφdef
            (((Over.forget X).mapIso
              (relativeProjVeroneseIso ((gradedSymmetricAlgebra X).obj D₀) 2)).inv
              ((Stack.projectiveBundleIsoRelativeProj D₀).hom pt)) :=
        congrFun (congrArg (fun f => f.base)
          (Stack.projectiveBundleIsoRelativeProj D₂).inv_hom_id) _
      exact key.symm
    exact Topology.IsEmbedding.injective
      (Scheme.Hom.isOpenEmbedding (A.relativeProjCover.f W)).toIsEmbedding hglob
  -- Backward basic-open chain from `z` to `qW`.
  have hzmem : z ∈ Proj.basicOpen (A.gradedSectionsGrading W.toOpens) that :=
    (ProjectiveSpectrum.mem_basicOpen _ _ z).mpr ht
  have hw0mem : w0 ∈ Proj.basicOpen
      ((veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D₀) 2).obj.gradedSectionsGrading
        W.toOpens) (φW that) := by
    have hpre := Proj.map_preimage_basicOpen φW hirr that
    have key : w0 ∈ (Proj.map φW hirr) ⁻¹ᵁ Proj.basicOpen
        (A.gradedSectionsGrading W.toOpens) that := by
      rw [hpre]
      -- `w0` in the basic open is the goal after unfolding the preimage; use `hP` transported.
      have hz' : (Proj.map φW hirr) w0 ∈ Proj.basicOpen
          (A.gradedSectionsGrading W.toOpens) that := by
        rw [hP]
        exact hzmem
      exact hz'
    rw [hpre] at key
    exact key
  have h1 : φW that ∉ w0.asHomogeneousIdeal.toIdeal :=
    (ProjectiveSpectrum.mem_basicOpen _ _ w0).mp hw0mem
  have hpt0mem : pt0 ∈ Proj.basicOpen (A0.gradedSectionsGrading W.toOpens)
      (A0.veroneseSectionsAlgHom 2 W.toOpens (φW that)) := by
    have hpre := A0.relativeProjVeroneseChartIso_hom_preimage_basicOpen 2 W.toOpens (φW that)
    have hhom : (A0.relativeProjVeroneseChartIso 2 W.toOpens).hom w0 = pt0 :=
      congrFun (congrArg (fun f => f.base)
        (A0.relativeProjVeroneseChartIso 2 W.toOpens).inv_hom_id) pt0
    rw [← hhom]
    show (A0.relativeProjVeroneseChartIso 2 W.toOpens).hom w0 ∈
      Proj.basicOpen (A0.gradedSectionsGrading W.toOpens)
        (A0.veroneseSectionsAlgHom 2 W.toOpens (φW that))
    show w0 ∈ (A0.relativeProjVeroneseChartIso 2 W.toOpens).hom ⁻¹ᵁ
      Proj.basicOpen (A0.gradedSectionsGrading W.toOpens)
        (A0.veroneseSectionsAlgHom 2 W.toOpens (φW that))
    rw [hpre]
    show w0 ∈ Proj.basicOpen ((A0.veronese 2).gradedSectionsGrading W.toOpens) (φW that)
    exact hw0mem
  have h2 : A0.veroneseSectionsAlgHom 2 W.toOpens (φW that) ∉
      pt0.asHomogeneousIdeal.toIdeal :=
    (ProjectiveSpectrum.mem_basicOpen _ _ pt0).mp hpt0mem
  have h3 : equiv0 T ∉ pt0.asHomogeneousIdeal.toIdeal := by
    rw [hTeq]
    exact h2
  have hpt0mem' : pt0 ∈ Proj.basicOpen (A0.gradedSectionsGrading W.toOpens) (equiv0 T) :=
    (ProjectiveSpectrum.mem_basicOpen _ _ pt0).mpr h3
  have hqmem : qW ∈ Proj.basicOpen (SymmetricAlgebra.grading Γ(X, W.toOpens)
      Γ(E, W.toOpens)) T := by
    have hpre := Proj.map_preimage_basicOpen (Stack.symmetricAlgebraSectionsGradedHomInv D₀
      W.toOpens W.property)
      (Stack.symmetricAlgebraSectionsGradedHomInv_irrelevant D₀ W.toOpens W.property)
      (equiv0 T)
    have hinv : Stack.symmetricAlgebraSectionsGradedHomInv D₀ W.toOpens W.property
        (equiv0 T) = T := by
      show equiv0.symm (equiv0 T) = T
      exact AlgEquiv.symm_apply_apply _ _
    rw [hinv] at hpre
    show qW ∈ Proj.basicOpen (SymmetricAlgebra.grading Γ(X, W.toOpens)
      ((Scheme.Modules.sectionsFunctor W.toOpens).obj E)) T
    rw [← hpre]
    show (Proj.map (Stack.symmetricAlgebraSectionsGradedHomInv D₀ W.toOpens W.property)
      (Stack.symmetricAlgebraSectionsGradedHomInv_irrelevant D₀ W.toOpens
        W.property)) qW ∈
      Proj.basicOpen (A0.gradedSectionsGrading W.toOpens) (equiv0 T)
    exact hpt0mem'
  exact (ProjectiveSpectrum.mem_basicOpen _ _ qW).mp hqmem

end HodgeAtoms
