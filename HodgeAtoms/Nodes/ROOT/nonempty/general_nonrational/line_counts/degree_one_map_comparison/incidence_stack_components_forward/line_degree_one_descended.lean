module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_degree_one
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.descended_degree_open_top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.fibre_degree_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form_local
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_source_curve_iso
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

public section

open CategoryTheory AlgebraicGeometry Limits Opposite

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On a finite-type affine base, the marked joining line of a normalized line map to the smooth
cubic fourfold has descended degree-one open equal to the whole base. -/
theorem p1LineMarkedMap_descendedDegreeOpen_eq_top
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    let Y := («def.cubic_fourfold» F hF hhom hSmooth).2.1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (cubicHypersurface_isIntegral F hF hhom hSmooth).1
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Y.left
        isIntegral := inferInstanceAs (AlgebraicGeometry.IsIntegral Y.left)
        structureMap := Y.hom
        smooth := inferInstanceAs (AlgebraicGeometry.Smooth Y.hom)
        projective := inferInstanceAs (IsProjective Y.hom) }
    letI : AlgebraicGeometry.IsIntegral V.over.left := V.isIntegral
    letI : IsProjective V.over.hom := V.projective
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 V.over.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    let i : Y ⟶ (standardProjectiveO1 5).1 :=
      Over.homMk (cubicHypersurfaceInclusion F hF hhom) (by
        let h := cubicAmbientProjectiveSpaceComparison
        have hi := cubicHypersurfaceStructureMapFactorization F hF hhom
          (Classical.choose h) (Classical.choose_spec h)
        rw [Classical.choose_spec h] at hi
        letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
          MvPolynomial.gradedAlgebra
        rw [show (standardProjectiveO1 5).1.hom =
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
          change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
          rw [Proj.toSpecCoeff_def]]
        exact hi)
    letI : AlgebraicGeometry.IsClosedImmersion i.left :=
      cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let Ttop := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let HQ : ℕ → Type _ := fun k ↦
      ↥(Ttop.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
    let HC : ℕ → Type _ := fun k ↦
      ↥(Ttop.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
    letI : ∀ k, Module ℚ (HC k) := fun k ↦ Module.compHom _ (algebraMap ℚ ℂ)
    let P : HC 2 :=
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (HodgeAtoms.singularCochainULiftIso ℚ Ttop).1).inv ≫
        (HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) Ttop).1.2 2 ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (HodgeAtoms.singularCochainULiftIso ℂ Ttop).1).hom).hom
        (hyperplaneClass Y i : HQ 2)
    let degOne (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
        Prop :=
      (Ttop.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 P).hom
        (HodgeAtoms.integralToComplexHomology (ComplexPoint Y) 2
          (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β)) = 1
    ∀ (β₀ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)),
      degOne β₀ →
    ∀ {A : Type} [CommRing A] [Algebra ℂ A]
      [AlgebraicGeometry.LocallyOfFiniteType
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))]
      (a b : Fin 6 → A) (k l : Fin 6)
      (hai : a k = 1) (haj : a l = 0) (hbi : b k = 0) (hbj : b l = 1)
      (xj yi yj : A) (d : Aˣ) (hd : (d : A) = yj - xj * yi)
      (lV : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) ⟶ V.scheme)
      (hlV_base : lV ≫ V.structureMap =
        ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
      (hl : ∀ (B : Type) [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
        (v : Fin 2 → B) (hv : Ideal.span (Set.range v) = ⊤)
        (hw : Ideal.span (Set.range fun k =>
          v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) = ⊤),
        projectiveCoordinatePoint (R := A) v hv ≫ lV ≫
            (i.left ≫ (standardProjectiveComparison 5).hom) =
          projectiveCoordinatePoint (R := ℂ)
            (fun k => v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) hw),
      HodgeAtoms.Stack.markedMapDescendedDegreeOpen V.structureMap 2
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A))))
        (p1LineMarkedMap V lV hlV_base xj yi yj d hd) β₀ = ⊤ := by
  intro Y V iOver Ttop HQ HC Pdeg degOne β₀ hβ₀ A _ _ locP a b k l hai haj hbi hbj
    xj yi yj d hd lV hlV_base hl
  classical
  let sA : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℂ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℂ A))
  let P1A := ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A))
  let P1C := ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ))
  let T : Over (Spec (CommRingCat.of ℂ)) := Over.mk sA
  let ξ : HodgeAtoms.Stack.MarkedMapObject V.structureMap sA 2 :=
    p1LineMarkedMap V lV hlV_base xj yi yj d hd
  haveI : AlgebraicGeometry.LocallyOfFiniteType T.hom := locP
  haveI : QuasiCompact sA := by
    rw [AlgebraicGeometry.HasAffineProperty.iff_of_isAffine
      (P := @AlgebraicGeometry.QuasiCompact)]
    infer_instance
  have hfib : ∀ s : AlgebraicGeometry.ComplexPoint T,
      HodgeAtoms.markedMapFibreDegree V.scheme V.structureMap 2
        (((HodgeAtoms.Stack.markedMapSlicePseudofunctor V.structureMap 2).map
            s.op.toLoc).toFunctor.obj ξ) = β₀ := by
    intro s
    classical
    obtain ⟨φ, hφ⟩ : ∃ φ : A →+* ℂ, Spec.map (CommRingCat.ofHom φ) = s.left :=
      ⟨(Spec.preimage s.left).hom, by simp⟩
    have hs_w : s.left ≫ sA = 𝟙 (Spec (CommRingCat.of ℂ)) := Over.w s
    have hcomp : (CommRingCat.ofHom (algebraMap ℂ A) :
        CommRingCat.of ℂ ⟶ CommRingCat.of A) ≫ CommRingCat.ofHom φ =
        𝟙 (CommRingCat.of ℂ) := by
      apply Spec.map_injective
      calc
        Spec.map (CommRingCat.ofHom (algebraMap ℂ A) ≫ CommRingCat.ofHom φ)
            = Spec.map (CommRingCat.ofHom φ) ≫
                Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by rw [Spec.map_comp]
        _ = s.left ≫ sA := by rw [hφ]
        _ = 𝟙 (Spec (CommRingCat.of ℂ)) := hs_w
        _ = Spec.map (𝟙 (CommRingCat.of ℂ)) := by rw [Spec.map_id]
    have hφ_alg : ∀ c : ℂ, φ (algebraMap ℂ A c) = c := by
      intro c
      have h := ConcreteCategory.congr_hom hcomp c
      simpa using h
    let φC : A →ₐ[ℂ] ℂ := { toRingHom := φ, commutes' := hφ_alg }
    have hφC_apply : ∀ r : A, φC r = φ r := by
      intro r
      rfl
    letI : Algebra A ℂ := φ.toAlgebra
    have hAlgAC : ∀ r : A, algebraMap A ℂ r = φ r := by
      intro r
      exact congrFun (congrArg DFunLike.coe
        (RingHom.algebraMap_toAlgebra (R := A) (S := ℂ) (i := φ))) r
    let t : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap A ℂ))
    have ht_eq : s.left = t := by
      rw [← hφ]
    have ht_sA : t ≫ sA = 𝟙 (Spec (CommRingCat.of ℂ)) := by
      rw [← ht_eq]
      exact hs_w
    let iso := projectiveLineBaseChangeIso (A := A) (K := ℂ)
    have hpc_base : iso.hom ≫
        ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)) =
        pullback.snd (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) t := by
      simpa only [t, ProjectiveSpace, ProjectiveSpace.toBase] using
        (projectiveLineBaseChangeIso_hom_toBase (A := A) (K := ℂ))
    let lV_C : P1C ⟶ V.scheme :=
      iso.inv ≫ pullback.fst (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) t ≫ lV
    have hlV_C_base : lV_C ≫ V.structureMap = ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)) := by
      dsimp only [lV_C]
      calc
        (iso.inv ≫ pullback.fst _ _ ≫ lV) ≫ V.structureMap
            = iso.inv ≫ pullback.fst _ _ ≫ (lV ≫ V.structureMap) := by
                simp only [Category.assoc]
        _ = iso.inv ≫ pullback.fst _ _ ≫
              (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) ≫ sA) := by
                rw [hlV_base]
        _ = iso.inv ≫ (pullback.fst _ _
              ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) ≫ sA := by
                simp only [Category.assoc]
        _ = iso.inv ≫ (pullback.snd _ _ ≫ t) ≫ sA := by rw [pullback.condition]
        _ = iso.inv ≫ pullback.snd _ _ ≫ (t ≫ sA) := by simp only [Category.assoc]
        _ = iso.inv ≫ pullback.snd _ _ := by rw [ht_sA, Category.comp_id]
        _ = ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)) := by
              calc
                iso.inv ≫ pullback.snd _ _ =
                    iso.inv ≫ (iso.hom ≫
                      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))) := by
                    rw [← hpc_base]
                _ = ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)) := by
                    rw [← Category.assoc, iso.inv_hom_id, Category.id_comp]
    let aC : Fin 6 → ℂ := fun k => φC (a k)
    let bC : Fin 6 → ℂ := fun k => φC (b k)
    have haiC : aC k = 1 := by simp [aC, hai]
    have hajC : aC l = 0 := by simp [aC, haj]
    have hbiC : bC k = 0 := by simp [bC, hbi]
    have hbjC : bC l = 1 := by simp [bC, hbj]
    let dC : ℂˣ := Units.map φ.toMonoidHom d
    have hdC : (dC : ℂ) = φC yj - φC xj * φC yi := by
      have hval : (dC : ℂ) = φ (d : A) := rfl
      rw [hval, hd, hφC_apply yj, hφC_apply xj, hφC_apply yi]
      simp only [map_sub, map_mul]
    have hl_C : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (v : Fin 2 → B)
        (hv : Ideal.span (Set.range v) = ⊤)
        (hw : Ideal.span (Set.range fun k =>
          v 0 * algebraMap ℂ B (aC k) + v 1 * algebraMap ℂ B (bC k)) = ⊤),
        projectiveCoordinatePoint (R := ℂ) v hv ≫ lV_C ≫
            (iOver.left ≫ (standardProjectiveComparison 5).hom) =
          projectiveCoordinatePoint (R := ℂ)
            (fun k => v 0 * algebraMap ℂ B (aC k) + v 1 * algebraMap ℂ B (bC k)) hw := by
      intro B _ _ v hv hw
      letI : Algebra A B := ((algebraMap ℂ B).comp φC.toRingHom).toAlgebra
      have hcomp_alg : ∀ r : A, algebraMap A B r = algebraMap ℂ B (φC r) := by
        intro r
        have h := RingHom.algebraMap_toAlgebra (R := A) (S := B)
          (i := (algebraMap ℂ B).comp φC.toRingHom)
        exact congrFun (congrArg DFunLike.coe h) r
      haveI : IsScalarTower ℂ A B := by
        apply IsScalarTower.of_algebraMap_eq
        intro c
        rw [hcomp_alg (algebraMap ℂ A c)]
        have hc : φC (algebraMap ℂ A c) = c := by
          simpa using φC.commutes c
        rw [hc]
      haveI : IsScalarTower A ℂ B := by
        apply IsScalarTower.of_algebraMap_eq
        intro r
        rw [hcomp_alg r, hφC_apply r, hAlgAC r]
      have hw_fun : (fun k => v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) =
          (fun k => v 0 * algebraMap ℂ B (aC k) + v 1 * algebraMap ℂ B (bC k)) := by
        funext k
        simp only [aC, bC, hcomp_alg]
      have hwA : Ideal.span (Set.range fun k =>
          v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) = ⊤ := by
        rw [hw_fun]
        exact hw
      have hlB := hl B v hv hwA
      have hcomm : projectiveCoordinatePoint (R := A) v hv ≫
          ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) ≫ t := by
        rw [projectiveCoordinatePoint_toBase]
        dsimp only [t]
        rw [← Spec.map_comp]
        congr 1
      let c : Spec (CommRingCat.of B) ⟶
          pullback (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) t :=
        pullback.lift (projectiveCoordinatePoint (R := A) v hv)
          (Spec.map (CommRingCat.ofHom (algebraMap ℂ B))) hcomm
      have hc_fst : c ≫ pullback.fst (ProjectiveSpace.toBase (Fin 2)
          (Spec (CommRingCat.of A))) t = projectiveCoordinatePoint (R := A) v hv :=
        pullback.lift_fst _ _ _
      have hc_snd : c ≫ pullback.snd (ProjectiveSpace.toBase (Fin 2)
          (Spec (CommRingCat.of A))) t =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) :=
        pullback.lift_snd _ _ _
      have hc_point : c ≫ iso.hom = projectiveCoordinatePoint (R := ℂ) v hv :=
        HodgeAtoms.projectiveCoordinatePoint_baseChange_lift (A := A) (K := ℂ) (B := B)
          v hv c hc_fst hc_snd
      have hc_eq : c = projectiveCoordinatePoint (R := ℂ) v hv ≫ iso.inv := by
        calc
          c = c ≫ 𝟙 (pullback (ProjectiveSpace.toBase (Fin 2)
                (Spec (CommRingCat.of A))) t) := by
                rw [Category.comp_id]
          _ = c ≫ (iso.hom ≫ iso.inv) := by rw [iso.hom_inv_id]
          _ = (c ≫ iso.hom) ≫ iso.inv := by rw [Category.assoc]
          _ = projectiveCoordinatePoint (R := ℂ) v hv ≫ iso.inv := by rw [hc_point]
      have hpt_fst : (projectiveCoordinatePoint (R := ℂ) v hv ≫ iso.inv) ≫
          pullback.fst (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) t =
          projectiveCoordinatePoint (R := A) v hv := by
        rw [← hc_eq]
        exact hc_fst
      calc
        projectiveCoordinatePoint (R := ℂ) v hv ≫ lV_C ≫
            (iOver.left ≫ (standardProjectiveComparison 5).hom)
            = (projectiveCoordinatePoint (R := ℂ) v hv ≫ iso.inv) ≫
                pullback.fst (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) t ≫
                lV ≫ (iOver.left ≫ (standardProjectiveComparison 5).hom) := by
                simp only [lV_C, Category.assoc]
        _ = projectiveCoordinatePoint (R := A) v hv ≫ lV ≫
              (iOver.left ≫ (standardProjectiveComparison 5).hom) := by
                rw [show (projectiveCoordinatePoint (R := ℂ) v hv ≫ iso.inv) ≫
                      pullback.fst (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) t ≫
                      lV ≫ (iOver.left ≫ (standardProjectiveComparison 5).hom) =
                    ((projectiveCoordinatePoint (R := ℂ) v hv ≫ iso.inv) ≫
                        pullback.fst (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) t) ≫
                      (lV ≫ (iOver.left ≫ (standardProjectiveComparison 5).hom)) from
                  (Category.assoc _ _ _).symm]
                rw [hpt_fst]
        _ = projectiveCoordinatePoint (R := ℂ)
              (fun k => v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) hwA := hlB
        _ = projectiveCoordinatePoint (R := ℂ)
              (fun k => v 0 * algebraMap ℂ B (aC k) + v 1 * algebraMap ℂ B (bC k)) hw :=
              projectiveCoordinatePoint_congr _ _ hwA hw hw_fun
    let η : HodgeAtoms.Stack.MarkedMapObject V.structureMap
        (𝟙 (Spec (CommRingCat.of ℂ))) 2 :=
      p1LineMarkedMapC V lV_C hlV_C_base (φC xj) (φC yi) (φC yj) dC hdC
    let P := p1TwoMarkedFamily xj yi yj d hd
    let PC := p1TwoMarkedFamily (φC xj) (φC yi) (φC yj) dC hdC
    let hξc : ξ.of.obj.curve = P :=
      p1LineMarkedMap_curve V lV hlV_base xj yi yj d hd
    let hηc : η.of.obj.curve = PC :=
      p1LineMarkedMapC_curve V lV_C hlV_C_base (φC xj) (φC yi) (φC yj) dC hdC
    let hξtot : ξ.of.obj.curve.total = P1A :=
      (congrArg TauCeti.AlgebraicGeometry.PointedPrestableFamily.total hξc).trans
        (p1TwoMarkedFamily_total xj yi yj d hd)
    let hηtot : η.of.obj.curve.total = P1C :=
      (congrArg TauCeti.AlgebraicGeometry.PointedPrestableFamily.total hηc).trans
        (p1TwoMarkedFamily_total (φC xj) (φC yi) (φC yj) dC hdC)
    have htr : ∀ {X Y Z : Scheme.{0}} (h : X = Y) (f : X ⟶ Z),
        (h ▸ f) = eqToHom h.symm ≫ f := by
      intro X Y Z h f
      cases h
      simp
    have hPbase : P.toBase =
        eqToHom (p1TwoMarkedFamily_total xj yi yj d hd) ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) := by
      rw [p1TwoMarkedFamily_toBase, htr]
    have hPCbase : PC.toBase =
        eqToHom (p1TwoMarkedFamily_total (φC xj) (φC yi) (φC yj) dC hdC) ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)) := by
      rw [p1TwoMarkedFamily_toBase, htr]
    have hξbase : ξ.of.obj.curve.toBase = eqToHom hξtot ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) := by
      calc
        ξ.of.obj.curve.toBase = eqToHom (congrArg TauCeti.AlgebraicGeometry.PointedPrestableFamily.total hξc) ≫ P.toBase :=
          p1LineMarkedMap_toBase V lV hlV_base xj yi yj d hd
        _ = eqToHom (congrArg TauCeti.AlgebraicGeometry.PointedPrestableFamily.total hξc) ≫
              (eqToHom (p1TwoMarkedFamily_total xj yi yj d hd) ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) := by
                rw [hPbase]
        _ = (eqToHom (congrArg TauCeti.AlgebraicGeometry.PointedPrestableFamily.total hξc) ≫
              eqToHom (p1TwoMarkedFamily_total xj yi yj d hd)) ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) := by
                rw [Category.assoc]
        _ = eqToHom hξtot ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) := by
              rw [eqToHom_trans]
    have hcurve_toBase : ∀ {A' : Type} [CommRing A'] {n : ℕ}
        {P' Q' : TauCeti.AlgebraicGeometry.PointedPrestableFamily
          (Spec (CommRingCat.of A')) n} (h : P' = Q'),
        P'.toBase = eqToHom (congrArg TauCeti.AlgebraicGeometry.PointedPrestableFamily.total h) ≫
          Q'.toBase := by
      intro A' _ n P' Q' h
      cases h
      simp
    have hηbase : η.of.obj.curve.toBase = eqToHom hηtot ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)) := by
      calc
        η.of.obj.curve.toBase =
            eqToHom (congrArg TauCeti.AlgebraicGeometry.PointedPrestableFamily.total hηc) ≫ PC.toBase :=
          hcurve_toBase hηc
        _ = eqToHom (congrArg TauCeti.AlgebraicGeometry.PointedPrestableFamily.total hηc) ≫
              (eqToHom (p1TwoMarkedFamily_total (φC xj) (φC yi) (φC yj) dC hdC) ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))) := by
                rw [hPCbase]
        _ = (eqToHom (congrArg TauCeti.AlgebraicGeometry.PointedPrestableFamily.total hηc) ≫
              eqToHom (p1TwoMarkedFamily_total (φC xj) (φC yi) (φC yj) dC hdC)) ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)) := by
                rw [Category.assoc]
        _ = eqToHom hηtot ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)) := by
              rw [eqToHom_trans]
    let kmap : η.of.obj.curve.total ⟶ ξ.of.obj.curve.total :=
      eqToHom hηtot ≫ iso.inv ≫
        pullback.fst (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) t ≫
        eqToHom hξtot.symm
    have hξmap : ξ.of.obj.map ≫ pullback.fst V.structureMap sA =
        eqToHom hξtot ≫ lV := by
      calc
        ξ.of.obj.map ≫ pullback.fst V.structureMap sA =
            eqToHom (congrArg TauCeti.AlgebraicGeometry.PointedPrestableFamily.total hξc) ≫
              eqToHom (p1TwoMarkedFamily_total xj yi yj d hd) ≫ lV :=
          p1LineMarkedMap_map_fst V lV hlV_base xj yi yj d hd
        _ = (eqToHom (congrArg TauCeti.AlgebraicGeometry.PointedPrestableFamily.total hξc) ≫
              eqToHom (p1TwoMarkedFamily_total xj yi yj d hd)) ≫ lV := by
                rw [Category.assoc]
        _ = eqToHom hξtot ≫ lV := by
              rw [eqToHom_trans]
    have hηmap : η.of.obj.map ≫ pullback.fst V.structureMap
        (𝟙 (Spec (CommRingCat.of ℂ))) = eqToHom hηtot ≫ lV_C := by
      calc
        η.of.obj.map ≫ pullback.fst V.structureMap (𝟙 (Spec (CommRingCat.of ℂ))) =
            eqToHom (congrArg TauCeti.AlgebraicGeometry.PointedPrestableFamily.total hηc) ≫
              eqToHom (p1TwoMarkedFamily_total (φC xj) (φC yi) (φC yj) dC hdC) ≫ lV_C :=
          p1LineMarkedMapC_map_fst V lV_C hlV_C_base (φC xj) (φC yi) (φC yj) dC hdC
        _ = (eqToHom (congrArg TauCeti.AlgebraicGeometry.PointedPrestableFamily.total hηc) ≫
              eqToHom (p1TwoMarkedFamily_total (φC xj) (φC yi) (φC yj) dC hdC)) ≫ lV_C := by
                rw [Category.assoc]
        _ = eqToHom hηtot ≫ lV_C := by
              rw [eqToHom_trans]
    have hf : kmap ≫ ξ.of.obj.map ≫ pullback.fst V.structureMap sA =
        η.of.obj.map ≫ pullback.fst V.structureMap (𝟙 (Spec (CommRingCat.of ℂ))) := by
      have hcancelξ : eqToHom hξtot.symm ≫ eqToHom hξtot = 𝟙 P1A := by
        rw [eqToHom_trans, eqToHom_refl]
      calc
        kmap ≫ ξ.of.obj.map ≫ pullback.fst V.structureMap sA
            = kmap ≫ (ξ.of.obj.map ≫ pullback.fst V.structureMap sA) := by rw [Category.assoc]
        _ = kmap ≫ (eqToHom hξtot ≫ lV) := by rw [hξmap]
        _ = (eqToHom hηtot ≫ iso.inv ≫ pullback.fst _ _ ≫ eqToHom hξtot.symm) ≫
              (eqToHom hξtot ≫ lV) := rfl
        _ = eqToHom hηtot ≫ iso.inv ≫ pullback.fst _ _ ≫ lV := by
              simp only [Category.assoc]
              rw [show eqToHom hξtot.symm ≫ (eqToHom hξtot ≫ lV) =
                (eqToHom hξtot.symm ≫ eqToHom hξtot) ≫ lV from
                  (Category.assoc _ _ _).symm]
              rw [hcancelξ, Category.id_comp]
        _ = eqToHom hηtot ≫ lV_C := by
              simp only [lV_C, Category.assoc]
              rfl
        _ = η.of.obj.map ≫ pullback.fst V.structureMap (𝟙 (Spec (CommRingCat.of ℂ))) :=
              hηmap.symm
    have hp : IsPullback kmap η.of.obj.curve.toBase ξ.of.obj.curve.toBase s.left := by
      rw [hηbase, hξbase]
      let e₁ : pullback (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) t ≅
          η.of.obj.curve.total :=
        iso ≪≫ (eqToIso hηtot).symm
      let e₂ : P1A ≅ ξ.of.obj.curve.total := (eqToIso hξtot).symm
      have hcancelη : eqToHom hηtot.symm ≫ eqToHom hηtot = 𝟙 P1C := by
        rw [eqToHom_trans, eqToHom_refl]
      have hcancelξ' : eqToHom hξtot.symm ≫ eqToHom hξtot = 𝟙 P1A := by
        rw [eqToHom_trans, eqToHom_refl]
      have he1 : e₁.hom = iso.hom ≫ eqToHom hηtot.symm := by
        dsimp only [e₁]
        rw [Iso.trans_hom, Iso.symm_hom, eqToIso.inv]
      have he2 : e₂.hom = eqToHom hξtot.symm := by
        dsimp only [e₂]
        rw [Iso.symm_hom, eqToIso.inv]
      have hreflC : (Iso.refl (Spec (CommRingCat.of ℂ))).hom =
          𝟙 (Spec (CommRingCat.of ℂ)) := Iso.refl_hom _
      have hreflA : (Iso.refl (Spec (CommRingCat.of A))).hom =
          𝟙 (Spec (CommRingCat.of A)) := Iso.refl_hom _
      have commfst : pullback.fst (ProjectiveSpace.toBase (Fin 2)
          (Spec (CommRingCat.of A))) t ≫ e₂.hom = e₁.hom ≫ kmap := by
        rw [he1, he2]
        change pullback.fst _ _ ≫ eqToHom hξtot.symm =
          (iso.hom ≫ eqToHom hηtot.symm) ≫
            (eqToHom hηtot ≫ iso.inv ≫ pullback.fst _ _ ≫ eqToHom hξtot.symm)
        symm
        simp only [Category.assoc]
        rw [show eqToHom hηtot.symm ≫
              (eqToHom hηtot ≫ (iso.inv ≫ (pullback.fst _ _ ≫ eqToHom hξtot.symm))) =
            (eqToHom hηtot.symm ≫ eqToHom hηtot) ≫
              (iso.inv ≫ (pullback.fst _ _ ≫ eqToHom hξtot.symm)) from
              (Category.assoc _ _ _).symm]
        rw [hcancelη, Category.id_comp]
        rw [show iso.hom ≫ (iso.inv ≫ (pullback.fst _ _ ≫ eqToHom hξtot.symm)) =
            (iso.hom ≫ iso.inv) ≫ (pullback.fst _ _ ≫ eqToHom hξtot.symm) from
              (Category.assoc _ _ _).symm]
        rw [iso.hom_inv_id, Category.id_comp]
      have commsnd : pullback.snd (ProjectiveSpace.toBase (Fin 2)
          (Spec (CommRingCat.of A))) t ≫ (Iso.refl (Spec (CommRingCat.of ℂ))).hom =
          e₁.hom ≫ (eqToHom hηtot ≫
            ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))) := by
        rw [hreflC, Category.comp_id, he1]
        rw [show (iso.hom ≫ eqToHom hηtot.symm) ≫
              (eqToHom hηtot ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))) =
            iso.hom ≫ ((eqToHom hηtot.symm ≫ eqToHom hηtot) ≫
              ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))) from by
            simp only [Category.assoc]]
        rw [hcancelη, Category.id_comp]
        exact hpc_base.symm
      have commf : ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) ≫
          (Iso.refl (Spec (CommRingCat.of A))).hom =
          e₂.hom ≫ (eqToHom hξtot ≫
            ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) := by
        rw [hreflA, Category.comp_id, he2]
        rw [show eqToHom hξtot.symm ≫
              (eqToHom hξtot ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) =
            (eqToHom hξtot.symm ≫ eqToHom hξtot) ≫
              ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) from
              (Category.assoc _ _ _).symm]
        rw [hcancelξ', Category.id_comp]
      have commg : t ≫ (Iso.refl (Spec (CommRingCat.of A))).hom =
          (Iso.refl (Spec (CommRingCat.of ℂ))).hom ≫ s.left := by
        rw [hreflA, hreflC, Category.comp_id, Category.id_comp]
        exact ht_eq.symm
      exact CategoryTheory.IsPullback.of_iso
        (IsPullback.of_hasPullback (ProjectiveSpace.toBase (Fin 2)
          (Spec (CommRingCat.of A))) t)
        e₁ e₂ (Iso.refl _) (Iso.refl _) commfst commsnd commf commg
    have hslice : (((HodgeAtoms.Stack.markedMapSlicePseudofunctor V.structureMap 2).map
          s.op.toLoc).toFunctor.obj ξ) =
        (HodgeAtoms.Stack.markedMapPull V.structureMap 2 s).obj ξ :=
      HodgeAtoms.Stack.markedMapSlicePseudofunctor_map_obj
        (sY := V.structureMap) (n := 2) (a := s) ξ
    have hcart : HodgeAtoms.markedMapFibreDegree V.scheme V.structureMap 2
        ((HodgeAtoms.Stack.markedMapPull V.structureMap 2 s).obj ξ) =
        HodgeAtoms.markedMapFibreDegree V.scheme V.structureMap 2 η :=
      HodgeAtoms.Stack.markedMapFibreDegree_of_cartesian
        (sY := V.structureMap) (n := 2) (m := 2) (T := T)
        (ξ := ξ) (s := s) (η := η) (k := kmap) (hp := hp) (hf := hf)
    have hηdeg : degOne (HodgeAtoms.markedMapFibreDegree V.scheme V.structureMap 2 η) :=
      line_over_C_fibreDegree_degOne F hF hhom hSmooth aC bC k l haiC hajC hbiC hbjC
        (φC xj) (φC yi) (φC yj) dC hdC lV_C hlV_C_base hl_C
    have hdeg_eq : HodgeAtoms.markedMapFibreDegree V.scheme V.structureMap 2 η = β₀ :=
      degreeOneLineClassUnique F hF hhom hSmooth
        (HodgeAtoms.markedMapFibreDegree V.scheme V.structureMap 2 η) β₀ hηdeg hβ₀
    calc
      HodgeAtoms.markedMapFibreDegree V.scheme V.structureMap 2
          (((HodgeAtoms.Stack.markedMapSlicePseudofunctor V.structureMap 2).map
            s.op.toLoc).toFunctor.obj ξ)
          = HodgeAtoms.markedMapFibreDegree V.scheme V.structureMap 2
              ((HodgeAtoms.Stack.markedMapPull V.structureMap 2 s).obj ξ) := by rw [hslice]
      _ = HodgeAtoms.markedMapFibreDegree V.scheme V.structureMap 2 η := hcart
      _ = β₀ := hdeg_eq
  exact HodgeAtoms.Stack.descendedDegreeOpen_top_of_fibreDegree
    (Y := V.scheme) (sY := V.structureMap) (n := 2) (T := T) (ξ := ξ) (β := β₀) hfib

end HodgeAtoms

