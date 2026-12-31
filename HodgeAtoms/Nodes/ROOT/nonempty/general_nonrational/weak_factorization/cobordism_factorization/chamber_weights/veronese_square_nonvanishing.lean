module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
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

local notation "S[" R "]" => Spec (CommRingCat.of R)

/-- The Hodge Veronese section maps are TauCeti's graded Veronese section maps, in both
directions. -/
private theorem veroneseSectionMaps_eq_tauCeti {X : Scheme} (D : QuasicoherentSheaf X)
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
private theorem relativeProjVeroneseChartIso_inv_eq {X : Scheme} (D : QuasicoherentSheaf X)
    (W : X.AffineZariskiSite)
    (pt0 : Proj ((((gradedSymmetricAlgebra X).obj D).obj).gradedSectionsGrading W.toOpens)) :
    (relativeProjVeroneseChartIso ((gradedSymmetricAlgebra X).obj D) 2 W).inv pt0 =
      ((((gradedSymmetricAlgebra X).obj D).obj).relativeProjVeroneseChartIso 2 W.toOpens).inv
        pt0 := by
  have hmaps2 := (veroneseSectionMaps_eq_tauCeti D W.toOpens).2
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

/-- On the chart over an affine open, the projective-bundle-to-relative-Proj isomorphism sends
the chart point of `pt` to the relative Proj chart point. -/
private theorem projectiveBundleChart_cover_apply {X : Scheme} (D : QuasicoherentSheaf X)
    (W : X.AffineZariskiSite)
    (qW : (projectiveBundleGluingData (D.obj : X.Modules)).functor.obj
      ⟨W.toOpens, W.property⟩)
    (pt : Scheme.Modules.projectiveBundle (D.obj : X.Modules))
    (hqW : (projectiveBundleGluingData (D.obj : X.Modules)).cover.f
      ⟨W.toOpens, W.property⟩ qW = pt) :
    ((gradedSymmetricAlgebra X).obj D).obj.relativeProjCover.f W
        (Stack.projectiveBundleChartToRelProj D ⟨W.toOpens, W.property⟩ qW) =
      (Stack.projectiveBundleIsoRelativeProj D).hom pt := by
  have hmorph : (projectiveBundleGluingData (D.obj : X.Modules)).cover.f
        ⟨W.toOpens, W.property⟩ ≫ (Stack.projectiveBundleIsoRelativeProj D).hom =
      Stack.projectiveBundleChartToRelProj D ⟨W.toOpens, W.property⟩ ≫
        ((gradedSymmetricAlgebra X).obj D).obj.relativeProjCover.f W := by
    exact colimit.ι_desc _ _
  have h' : (Stack.projectiveBundleIsoRelativeProj D).hom
      ((projectiveBundleGluingData (D.obj : X.Modules)).cover.f ⟨W.toOpens, W.property⟩ qW) =
      ((gradedSymmetricAlgebra X).obj D).obj.relativeProjCover.f W
        (Stack.projectiveBundleChartToRelProj D ⟨W.toOpens, W.property⟩ qW) :=
    congrFun (congrArg (fun f => f.base) hmorph) qW
  rw [hqW] at h'
  exact h'.symm

/-- On the chart over an affine open, the relative Proj map induced by a graded algebra map is
the projective spectrum map of the graded sections homomorphisms. -/
private theorem relativeProjMap_chart_apply {X : Scheme}
    {B V : CommMon (GradedObject ℕ X.Modules)}
    [∀ n, (B.X n).IsQuasicoherent] [∀ n, (V.X n).IsQuasicoherent]
    (φ : B ⟶ V)
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (V.gradedSectionsGrading U) ≤
        (HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ U))
    (W : X.AffineZariskiSite) (w0 : Proj (V.gradedSectionsGrading W.toOpens)) :
    B.relativeProjCover.f W
        (Proj.map (CommMon.gradedSectionsGradedHom φ W.toOpens) (hφ W.toOpens W.property) w0) =
      CommMon.relativeProjMap φ hφ (V.relativeProjCover.f W w0) := by
  have hC0 := CommMon.relativeProjCover_f_relativeProjMap φ hφ W
  rw [CommMon.relativeProjFunctorMap_app] at hC0
  exact (congrFun (congrArg (fun f => f.base) hC0) w0).symm

/-- On the chart over an affine open, the inverse relative Veronese isomorphism sends the chart
point to the Veronese chart point mapping to it under the chart Veronese isomorphism. -/
private theorem relativeProjVeroneseInv_cover_apply {X : Scheme} (D : QuasicoherentSheaf X)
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
    relativeProjVeroneseChartIso_inv_eq D W pt0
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

/-- The square section does not vanish at the Veronese image point: if a degree-one section
`e` of `E` over an affine open `W` does not vanish at the chart point `qW` of `pt`, and `sigma`
is the corresponding square section of `Sym² E` over `W` with `u` the corresponding degree-one
section of `Sym (Sym² E)`, then for every chart point `z` over `W` mapping to the image of
`pt` under the quadratic Veronese embedding, `u` lies outside the homogeneous prime of `z`
(the Veronese map pulls the prime of `z` back to the prime of `pt`, which does not contain
the square of `e` since it does not contain `e`). -/
@[blueprint "veronese_square_nonvanishing"]
theorem veroneseSquare_nonvanishing {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R])
    [SheafOfModules.IsCoherent
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))]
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
    ∀ (e : Γ(E, W.toOpens)),
      SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens) e ∉
        qW.asHomogeneousIdeal.toIdeal →
    ∀ (σ : Γ((SheafOfModules.symmetricPower X.sheaf 2).obj E, W.toOpens))
      (u : Γ(A.X 1, W.toOpens)),
      σ = (E.symmetricPowerSectionsIso W.property 2).hom
          ⟨SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens) e *
            SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens) e, by
            have h1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule
              Γ(X, W.toOpens) Γ(E, W.toOpens) e
            simp only [pow_one] at h1
            simp only [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_two]
            exact Submodule.mul_mem_mul h1 h1⟩ →
      u = (gradedSymmetricAlgebraXOneIso D₂).inv.app W.toOpens σ →
      DirectSum.of (fun n ↦ Γ(A.X n, W.toOpens)) 1 u ∉ z.asHomogeneousIdeal.toIdeal := by
  intro D₀ D₂ A pt W z hz qW hqW e he σ u hσ hu
  classical
  have hprobe : ∀ (φ ψ : E ⟶ E) (s : Γ(E, W.toOpens)),
      Scheme.Modules.Hom.app (φ ≫ ψ) W.toOpens s =
        Scheme.Modules.Hom.app ψ W.toOpens (Scheme.Modules.Hom.app φ W.toOpens s) := by
    intro φ ψ s
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  -- Abbreviations for the two graded section rings over `W` and the Veronese algebra map.
  set A0 : CommMon (GradedObject ℕ X.Modules) := ((gradedSymmetricAlgebra X).obj D₀).obj
  set φ := (quadraticVeroneseAlgebraHom D₀).hom
  set φW := CommMon.gradedSectionsGradedHom φ W.toOpens
  set equiv0 := gradedSymmetricAlgebraSectionsEquiv D₀ W.property
  set equiv2 := gradedSymmetricAlgebraSectionsEquiv D₂ W.property
  set y : SymmetricAlgebra Γ(X, W.toOpens) Γ(E, W.toOpens) :=
    SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens) e
  set ē : Γ(A0.X 1, W.toOpens) := (gradedSymmetricAlgebraXOneIso D₀).inv.app W.toOpens e
  -- The Veronese sections map sends the degree-one element of `u` to the square of `e`.
  have hG : A0.veroneseSectionsAlgHom 2 W.toOpens
        (φW (DirectSum.of (fun n ↦ Γ(A.X n, W.toOpens)) 1 u)) =
      equiv0 (y * y) := by
    have step1 : φW (DirectSum.of (fun n ↦ Γ(A.X n, W.toOpens)) 1 u) =
        DirectSum.of (fun k ↦ Γ((A0.veronese 2).X k, W.toOpens)) 1
          ((φ.hom.hom 1).app W.toOpens u) := by
      rw [CommMon.gradedSectionsGradedHom_apply, CommMon.gradedSectionsMap_of]
      rfl
    have step2 := CommMon.veroneseSectionsAlgHom_of (A := A0) 2 W.toOpens 1
      ((φ.hom.hom 1).app W.toOpens u)
    rw [step1, step2]
    have key : (eqToHom (A0.veronese_X 2 1)).app W.toOpens
          ((φ.hom.hom 1).app W.toOpens u) =
        (eqToHom (gradedSymmetricAlgebra_obj_obj_X D₀ 2).symm).app W.toOpens σ := by
      obtain ⟨hψ, hφdef, -⟩ := quadraticVeroneseAlgebraHom_eq_lift_eqToHom D₀
      have hφ : φ = (quadraticVeroneseAlgebraHom D₀).hom := rfl
      have hdeg := congrArg (fun f => Scheme.Modules.Hom.app f.hom W.toOpens σ)
        (gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift
          (ObjectProperty.homMk (eqToHom hψ) : D₂ ⟶
            GradedQuasicoherentAlgebra.degreeOne.obj
              (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D₀) 2)))
      simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
        GradedQuasicoherentAlgebra.degree_map_hom] at hdeg
      have h1 : Scheme.Modules.Hom.app
            ((gradedSymmetricAlgebraDegreeOneIso X).inv.app D₂).hom W.toOpens σ =
          Scheme.Modules.Hom.app (eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
            ((gradedSymmetricAlgebra X).obj D₂) 1).symm) W.toOpens u := by
        rw [hu, gradedSymmetricAlgebraDegreeOneIso_inv_app_hom,
          gradedSymmetricAlgebraXOneIso_inv]
        have hmorph : ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app D₂.obj ≫
            eqToHom (degree_obj_gradedSymmetricAlgebra_obj D₂ 1).symm) =
          ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app D₂.obj ≫
            eqToHom (gradedSymmetricAlgebra_obj_obj_X D₂ 1).symm ≫
            eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
              ((gradedSymmetricAlgebra X).obj D₂) 1).symm) := by
          rw [← eqToHom_trans]
          congr 1
          exact (gradedSymmetricAlgebra_obj_obj_X D₂ 1).symm
          exact (GradedQuasicoherentAlgebra.degree_obj_obj
            ((gradedSymmetricAlgebra X).obj D₂) 1).symm
        exact congrArg (fun φ => Scheme.Modules.Hom.app φ W.toOpens σ) hmorph
      change Scheme.Modules.Hom.app (eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
            (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D₀) 2) 1).symm) W.toOpens
          (Scheme.Modules.Hom.app ((gradedSymmetricAlgebraLift
            (ObjectProperty.homMk (eqToHom hψ))).hom.hom.hom 1) W.toOpens
            (Scheme.Modules.Hom.app (eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
              ((gradedSymmetricAlgebra X).obj D₂) 1)) W.toOpens
              (Scheme.Modules.Hom.app
                ((gradedSymmetricAlgebraDegreeOneIso X).inv.app D₂).hom W.toOpens σ))) =
        Scheme.Modules.Hom.app (eqToHom hψ) W.toOpens σ at hdeg
      rw [h1] at hdeg
      have hcancel : Scheme.Modules.Hom.app (eqToHom
            (GradedQuasicoherentAlgebra.degree_obj_obj
              ((gradedSymmetricAlgebra X).obj D₂) 1)) W.toOpens
          (Scheme.Modules.Hom.app (eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
              ((gradedSymmetricAlgebra X).obj D₂) 1).symm) W.toOpens u) = u :=
        Scheme.Modules.eqToHom_app_eqToHom_symm_app _ _ _
      rw [hcancel] at hdeg
      have hlift : Scheme.Modules.Hom.app ((gradedSymmetricAlgebraLift
            (ObjectProperty.homMk (eqToHom hψ) : D₂ ⟶
              GradedQuasicoherentAlgebra.degreeOne.obj
                (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D₀) 2))).hom.hom.hom 1)
            W.toOpens u =
          Scheme.Modules.Hom.app (eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
            (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D₀) 2) 1)) W.toOpens
            (Scheme.Modules.Hom.app (eqToHom hψ) W.toOpens σ) := by
        have h := congrArg (fun s => Scheme.Modules.Hom.app (eqToHom
          (GradedQuasicoherentAlgebra.degree_obj_obj
            (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D₀) 2) 1))
          W.toOpens s) hdeg
        have h2 := Scheme.Modules.eqToHom_app_eqToHom_symm_app
          (GradedQuasicoherentAlgebra.degree_obj_obj
            (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D₀) 2) 1) W.toOpens
          (Scheme.Modules.Hom.app ((gradedSymmetricAlgebraLift
            (ObjectProperty.homMk (eqToHom hψ) : D₂ ⟶
              GradedQuasicoherentAlgebra.degreeOne.obj
                (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D₀) 2))).hom.hom.hom 1)
            W.toOpens u)
        exact h2.symm.trans h
      rw [hφ, hφdef, hlift]
      have hmorph2 : (eqToHom hψ ≫ eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
            (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D₀) 2) 1) ≫
          eqToHom (A0.veronese_X 2 1)) =
        eqToHom (gradedSymmetricAlgebra_obj_obj_X D₀ 2).symm := by
        exact ((congrArg (fun φ => eqToHom hψ ≫ φ)
          (eqToHom_trans (GradedQuasicoherentAlgebra.degree_obj_obj
            (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D₀) 2) 1)
            (A0.veronese_X 2 1))).trans (eqToHom_trans hψ _))
      exact congrArg (fun φ => Scheme.Modules.Hom.app φ W.toOpens σ) hmorph2
    rw [key]
    have hhomog : (⟨y * y, by
          have h1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule
            Γ(X, W.toOpens) Γ(E, W.toOpens) e
          simp only [pow_one] at h1
          simp only [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_two]
          exact Submodule.mul_mem_mul h1 h1⟩ :
        TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, W.toOpens) Γ(E, W.toOpens) 2) =
        ⟨y * y, by
          have h1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule
            Γ(X, W.toOpens) Γ(E, W.toOpens) e
          simp only [pow_one] at h1
          simp only [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_two]
          exact Submodule.mul_mem_mul h1 h1⟩ := rfl
    have hstep : equiv0 (y * y) =
        DirectSum.of _ 2
          ((eqToHom (gradedSymmetricAlgebra_obj_obj_X D₀ 2).symm).app W.toOpens σ) := by
      have h := gradedSymmetricAlgebraSectionsEquiv_homogeneous D₀ W.property 2
        ⟨y * y, by
          have h1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule
            Γ(X, W.toOpens) Γ(E, W.toOpens) e
          simp only [pow_one] at h1
          simp only [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_two]
          exact Submodule.mul_mem_mul h1 h1⟩
      have hσ' : (AlgebraicGeometry.Scheme.Modules.symmetricPowerSectionsIso (M := D₀.obj) W.property 2).hom
            ⟨y * y, by
              have h1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule
                Γ(X, W.toOpens) Γ(E, W.toOpens) e
              simp only [pow_one] at h1
              simp only [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_two]
              exact Submodule.mul_mem_mul h1 h1⟩ = σ := hσ.symm
      exact h.trans (congrArg (DirectSum.of _ 2)
        (congrArg (fun s => (eqToHom
          (gradedSymmetricAlgebra_obj_obj_X D₀ 2).symm).app W.toOpens s) hσ'))
    rw [hstep]
  -- The chart point of `pt` over `W` in the relative Proj of `Sym E`, and its Veronese preimage.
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
  -- The Hodge and TauCeti chart Veronese isomorphisms agree on points.
  have hw0eq : (relativeProjVeroneseChartIso ((gradedSymmetricAlgebra X).obj D₀) 2 W).inv pt0 =
      w0 :=
    relativeProjVeroneseChartIso_inv_eq D₀ W pt0
  -- The point `z` is the image of `w0` under the chart map induced by `φ`.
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
    relativeProjVeroneseInv_cover_apply D₀ W pt0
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
  -- Forward basic-open chain from `qW` to `z`.
  have hmul : y * y ∉ qW.asHomogeneousIdeal.toIdeal := by
    intro hmem
    exact he ((qW.isPrime.mem_or_mem hmem).elim id id)
  have hqWmem : qW ∈ Proj.basicOpen (SymmetricAlgebra.grading Γ(X, W.toOpens)
      Γ(E, W.toOpens)) (y * y) :=
    (ProjectiveSpectrum.mem_basicOpen _ _ qW).mpr hmul
  have hpt0mem : pt0 ∈ Proj.basicOpen (A0.gradedSectionsGrading W.toOpens) (equiv0 (y * y)) := by
    have hpre := Proj.map_preimage_basicOpen (Stack.symmetricAlgebraSectionsGradedHomInv D₀
      W.toOpens W.property)
      (Stack.symmetricAlgebraSectionsGradedHomInv_irrelevant D₀ W.toOpens W.property)
      (equiv0 (y * y))
    have hinv : Stack.symmetricAlgebraSectionsGradedHomInv D₀ W.toOpens W.property
        (equiv0 (y * y)) = y * y := by
      show equiv0.symm (equiv0 (y * y)) = y * y
      exact AlgEquiv.symm_apply_apply _ _
    rw [hinv] at hpre
    have key : qW ∈ (Proj.map (Stack.symmetricAlgebraSectionsGradedHomInv D₀ W.toOpens
        W.property)
        (Stack.symmetricAlgebraSectionsGradedHomInv_irrelevant D₀ W.toOpens W.property)) ⁻¹ᵁ
        Proj.basicOpen (((gradedSymmetricAlgebra X).obj D₀).obj.gradedSectionsGrading
          W.toOpens) (equiv0 (y * y)) := by
      rw [hpre]
      exact hqWmem
    exact key
  have hw0mem : w0 ∈ Proj.basicOpen
      ((veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj D₀) 2).obj.gradedSectionsGrading
        W.toOpens)
      (φW (DirectSum.of (fun n ↦ Γ(A.X n, W.toOpens)) 1 u)) := by
    show w0 ∈ Proj.basicOpen ((A0.veronese 2).gradedSectionsGrading W.toOpens)
      (φW (DirectSum.of (fun n ↦ Γ(A.X n, W.toOpens)) 1 u))
    have hpre := A0.relativeProjVeroneseChartIso_hom_preimage_basicOpen 2 W.toOpens
      (φW (DirectSum.of (fun n ↦ Γ(A.X n, W.toOpens)) 1 u))
    rw [hG] at hpre
    have hhom : (A0.relativeProjVeroneseChartIso 2 W.toOpens).hom w0 = pt0 := by
      have h := congrFun (congrArg (fun f => f.base)
        (A0.relativeProjVeroneseChartIso 2 W.toOpens).inv_hom_id) pt0
      exact h
    rw [← hpre]
    show (A0.relativeProjVeroneseChartIso 2 W.toOpens).hom w0 ∈
      Proj.basicOpen (A0.gradedSectionsGrading W.toOpens) (equiv0 (y * y))
    rw [hhom]
    exact hpt0mem
  have hzmem : z ∈ Proj.basicOpen (A.gradedSectionsGrading W.toOpens)
      (DirectSum.of (fun n ↦ Γ(A.X n, W.toOpens)) 1 u) := by
    have hpre := Proj.map_preimage_basicOpen φW hirr
      (DirectSum.of (fun n ↦ Γ(A.X n, W.toOpens)) 1 u)
    rw [← hP]
    have key : w0 ∈ (Proj.map φW hirr) ⁻¹ᵁ Proj.basicOpen
        (((gradedSymmetricAlgebra X).obj
          ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj D₀.obj, inferInstance⟩).obj.gradedSectionsGrading
          W.toOpens)
        (DirectSum.of (fun n ↦ Γ(A.X n, W.toOpens)) 1 u) := by
      rw [hpre]
      exact hw0mem
    exact key
  exact (ProjectiveSpectrum.mem_basicOpen _ _ z).mp hzmem

end HodgeAtoms
