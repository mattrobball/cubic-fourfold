module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.weight_line_frame.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.weight_line_frame.value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.projective_line_tangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_point_projection
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Modules.Differentials.ProjectiveLine
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Relative
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.OpenImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.puncturedPlaneCoordinate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.ClassifiesDescent.ExistsClassifies
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Factorization
import StacksFrontier.AlgebraicGeometry.IdealOfClosedSubscheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import StacksFrontier.CategoryTheory.Sites.Simplicial.CartesianDerivedOfSystem
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Ratio
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Basic
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.OverBase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.horizontal_sections.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.puncturedPlane
public noncomputable section
open AlgebraicGeometry CategoryTheory Scheme.Modules MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.ComplexProjectiveSpace
open Stacks.AlgebraicGeometry (pullbackGlobalSections)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
attribute [local instance] ULift.algebra'

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The functional on the dual line bundle determined by a section of the line bundle. -/
def seidelHorizontalAlpha {X : Scheme.{0}} (L : InvertibleSheaf X)
    (σ : 𝟙_ X.Modules ⟶ L.obj) : (InvertibleSheaf.dual L).obj ⟶ 𝟙_ X.Modules :=
  (λ_ (InvertibleSheaf.dual L).obj).inv ≫ (σ ▷ (InvertibleSheaf.dual L).obj) ≫
    (InvertibleSheaf.evaluationDualIso L).hom

/-- The projection from the punctured plane to the projective line. -/
theorem exists_puncturedPlane_toProjectiveLine :
    ∃ π : puncturedPlane ⟶ P₁, ∀ u : ComplexPoint puncturedPlane,
      u ≫ π = vectorToComplexPoint (n := 1)
        (puncturedPlaneVector u).val (puncturedPlaneVector u).property := by
  let s : Fin 2 → Γ(Stacks.Ample.unitModule puncturedPlane.left, ⊤) := fun i =>
    puncturedPlaneOpen.ι.appTop (AffineSpace.coord S ⟨i⟩)
  have hs := puncturedPlane_coord_generates
  let g' : puncturedPlane.left ⟶ (P₁).left :=
    Stacks.ProjectiveFromSections.toProjectiveSpaceOver
      (L := Stacks.Ample.unitModule puncturedPlane.left) (n := 1) s hs puncturedPlane.hom
  refine ⟨Over.homMk g' (by exact
    Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst s hs _), fun u => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (puncturedPlaneVector u).property
  obtain ⟨w, hw, hchart⟩ := puncturedPlane_chartFactor u i hi s (fun j => rfl)
  exact puncturedPlane_point s hs u i hi w hw hchart

/-- The relative differentials of the projective line are the inverse tensor square of
the hyperplane line bundle. -/
theorem exists_iso_relativeDifferentials_dualTensor (e : projectiveLine ℂ ≅ (P₁).left)
    (he : e.hom ≫ (P₁).hom = projectiveLine ℂ ↘ S) (L : InvertibleSheaf (P₁).left)
    (hLdeg : InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback e.hom).obj L) = 1) :
    letI : (P₁).left.Over S := ⟨(P₁).hom⟩
    Nonempty ((P₁).left.relativeDifferentials ℂ ≅
      (InvertibleSheaf.tensorProduct (InvertibleSheaf.dual L) (InvertibleSheaf.dual L)).obj) := by
  let : (P₁).left.Over S := ⟨(P₁).hom⟩
  obtain ⟨e₂, -⟩ := schemeDifferentialPair_overSpec_iso_relativeDifferentials
    (P₁).left (P₁).hom rfl
  let τM : (P₁).left.relativeDifferentials ℂ ≅ Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (P₁).hom :=
    e₂.symm ≪≫ (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
      (Stacks.AlgebraicGeometry.inverseImageStructureMap (P₁).hom)).symm
  obtain ⟨iP⟩ := nonempty_relativeDifferentials_projectiveLine_iso
  have he' : e.inv ≫ (projectiveLine ℂ ↘ S) = (P₁).hom ≫ 𝟙 S := by
    rw [← he, Iso.inv_hom_id_assoc, Category.comp_id]
  have hisoMap := Stacks.AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialsMap_of_isIso
    e.inv (projectiveLine ℂ ↘ S) (P₁).hom (𝟙 S) he'
  have hKdeg : InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback e.hom).obj
      (InvertibleSheaf.tensorProduct (InvertibleSheaf.dual L) (InvertibleSheaf.dual L))) = -2 := by
    simp only [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
      LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk,
      LineBundleClass.pullback_mul, LineBundleClass.pullback_inv]
    rw [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mul_of_isIntegral,
      projectiveLine.eulerDegree_inv, LineBundleClass.eulerDegree_mk, hLdeg]
    norm_num
  obtain ⟨iK⟩ := (projectiveLine.nonempty_iso_twistingSheaf_iff ℂ _ (-2)).mpr hKdeg
  let K := InvertibleSheaf.tensorProduct (InvertibleSheaf.dual L) (InvertibleSheaf.dual L)
  let tK : (pullback e.inv).obj (((InvertibleSheaf.pullback e.hom).obj K).obj) ≅ K.obj :=
    (pullback e.inv).mapIso (eqToIso (InvertibleSheaf.pullback_obj_obj e.hom K)) ≪≫
      asIso ((Scheme.Modules.pullbackComp e.inv e.hom).hom.app K.obj) ≪≫
      eqToIso (congrArg (fun g => (Scheme.Modules.pullback g).obj K.obj) (Iso.inv_hom_id e)) ≪≫
      asIso ((Scheme.Modules.pullbackId _).hom.app K.obj)
  let φM : (P₁).left.relativeDifferentials ℂ ≅ K.obj := τM ≪≫
    (asIso (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap e.inv
      (projectiveLine ℂ ↘ S) (P₁).hom (𝟙 S) he')).symm ≪≫
    (pullback e.inv).mapIso iP ≪≫ (pullback e.inv).mapIso iK.symm ≪≫ tK
  exact ⟨φM⟩

/-- Pulling a section back to a point and evaluating in a frame there gives scalar
multiplication by the frame value. -/
theorem seidelEndpointSmul {X : Scheme.{0}} (f : S ⟶ X) {L : X.Modules}
    (σ : 𝟙_ X.Modules ⟶ L) (Φ : (pullback f).obj L ⟶ 𝟙_ (S).Modules) (t : Γ(L, ⊤))
    (r : Γ(S, ⊤)) (hσ1 : σ.app ⊤ (1 : Γ(X, ⊤)) = t)
    (hΦ : Φ.app ⊤ (pullbackGlobalSections f L t) = r) :
    (pullbackObjUnitIso f).inv ≫ (pullback f).map σ ≫ Φ =
      globalSectionsSmul (𝟙_ (S).Modules) r := by
  have hunit : (pullbackObjUnitIso f).inv.app ⊤ (1 : Γ(S, ⊤)) =
      pullbackGlobalSections f (𝟙_ X.Modules) (1 : Γ(X, ⊤)) := by
    apply (ConcreteCategory.bijective_of_isIso ((pullbackObjUnitIso f).hom.app ⊤)).1
    have hid : ((pullbackObjUnitIso f).hom).app ⊤
        (((pullbackObjUnitIso f).inv).app ⊤ (1 : Γ(S, ⊤))) = (1 : Γ(S, ⊤)) := by
      simp only [← CategoryTheory.ConcreteCategory.comp_apply,
        ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id, Scheme.Modules.Hom.id_app,
        CategoryTheory.ConcreteCategory.id_apply]
    rw [hid, pullbackObjUnitIso_hom]
    exact (map_one (f.app ⊤).hom).symm.trans
      (Stacks.Divisors.pullbackGlobalSections_unit_appTop f (1 : Γ(X, ⊤))).symm
  have hsub : ((pullback f).map σ).app ⊤
      ((pullbackObjUnitIso f).inv.app ⊤ (1 : Γ(S, ⊤))) =
      pullbackGlobalSections f L t := by
    rw [hunit]
    have H := ConcreteCategory.congr_hom
      (Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality_app
        f σ) (1 : Γ(X, ⊤))
    refine H.trans ?_
    simp only [CategoryTheory.ConcreteCategory.comp_apply, hσ1]
  apply (unitHomEquivTop _).injective
  rw [Scheme.Modules.unitHomEquivTop_apply, Scheme.Modules.unitHomEquivTop_apply]
  change ((pullbackObjUnitIso f).inv ≫ (pullback f).map σ ≫ Φ).app ⊤ (1 : Γ(S, ⊤)) =
    (globalSectionsSmul (𝟙_ (S).Modules) r).app ⊤ (1 : Γ(S, ⊤))
  rw [globalSectionsSmul_app_top_apply, smul_eq_mul, mul_one]
  change Φ.app ⊤ (((pullback f).map σ).app ⊤
    ((pullbackObjUnitIso f).inv.app ⊤ (1 : Γ(S, ⊤)))) = r
  rw [hsub]
  exact hΦ

/-- At the scaling endpoints, the section pulled back from the hyperplane bundle is an
isomorphism at its own endpoint and zero at the other. -/
theorem seidelEndpointSection {L : InvertibleSheaf (P₁).left}
    (iL : L.obj ≅ (Stacks.ProjectiveSpaceModuli.universalTupleOver 1 S).bundle)
    (π : puncturedPlane ⟶ P₁)
    (hπ : ∀ u : ComplexPoint puncturedPlane,
      u ≫ π = vectorToComplexPoint (n := 1)
        (puncturedPlaneVector u).val (puncturedPlaneVector u).property)
    (eA : (pullback π.left).obj
        (Stacks.ProjectiveSpaceModuli.universalTupleOver 1 S).bundle ≅
      Stacks.Ample.unitModule puncturedPlane.left)
    (heA : ∀ (u : ComplexPoint puncturedPlane) (j : Fin 2),
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.left.appTop
        (Scheme.Modules.Hom.app eA.hom ⊤
          (pullbackGlobalSections π.left
            (Stacks.ProjectiveSpaceModuli.universalTupleOver 1 S).bundle
            ((Stacks.ProjectiveSpaceModuli.universalTupleOver 1 S).coord j)))) =
        (puncturedPlaneVector u).val j)
    (j : Fin 2) :
    ∀ m : Fin 2, (m = j → IsIso ((pullback ((scalingActionEndpoint (B := S) m).left)).map
        ((unitHomEquivTop L.obj).symm
          (iL.inv.app ⊤ ((Stacks.ProjectiveSpaceModuli.universalTupleOver 1 S).coord j))))) ∧
      (m ≠ j → (pullback ((scalingActionEndpoint (B := S) m).left)).map
        ((unitHomEquivTop L.obj).symm
          (iL.inv.app ⊤ ((Stacks.ProjectiveSpaceModuli.universalTupleOver 1 S).coord j))) = 0) := by
  let A := Stacks.ProjectiveSpaceModuli.universalTupleOver 1 S
  let t : Γ(L.obj, ⊤) := iL.inv.app ⊤ (A.coord j)
  let σ : 𝟙_ (P₁).left.Modules ⟶ L.obj := (unitHomEquivTop L.obj).symm t
  let eL : (pullback π.left).obj L.obj ≅ Stacks.Ample.unitModule puncturedPlane.left :=
    (pullback π.left).mapIso iL ≪≫ eA
  intro m
  obtain ⟨u, hu⟩ := puncturedPlaneVector_surjective
    (⟨(Pi.single m (1 : ℂ) : Fin 2 → ℂ), Pi.single_ne_zero_iff.mpr one_ne_zero⟩ : SeidelVector)
  have hval : ∀ k : Fin 2, (puncturedPlaneVector u).val k = (Pi.single m (1 : ℂ) : Fin 2 → ℂ) k :=
    fun k => by rw [hu]
  have hπu : u ≫ π = scalingActionEndpoint (B := S) m := by
    rw [hπ u, scalingActionEndpoint_eq_vector m]
    congr 1
    exact funext hval
  have huπ : u.left ≫ π.left = ((scalingActionEndpoint (B := S) m).left) := congrArg (fun f => f.left) hπu
  have hframe := pointedFrameValue_section eL u.left huπ u.w t
  let Φ : (pullback (((scalingActionEndpoint (B := S) m).left))).obj L.obj ⟶ 𝟙_ (S).Modules :=
    (pointedFrameValue (eL ≪≫ (pullbackObjUnitIso puncturedPlane.hom).symm)
      u.left huπ u.w).hom ≫ (pullbackObjUnitIso (𝟙 S)).hom
  have hΦ : IsIso Φ :=
    inferInstanceAs (IsIso ((pointedFrameValue (eL ≪≫
      (pullbackObjUnitIso puncturedPlane.hom).symm) u.left huπ u.w).hom ≫
      (pullbackObjUnitIso (𝟙 S)).hom))
  have hRHS : u.left.appTop (eL.hom.app ⊤ (pullbackGlobalSections π.left L.obj t)) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((Pi.single m (1 : ℂ) : Fin 2 → ℂ) j) := by
    have ht : ((pullback π.left).map iL.hom).app ⊤
        (pullbackGlobalSections π.left L.obj t) =
        pullbackGlobalSections π.left A.bundle (A.coord j) := by
      have H := ConcreteCategory.congr_hom
        (Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality_app
          π.left iL.hom) t
      refine H.trans ?_
      have hi : iL.hom.app ⊤ t = A.coord j := by
        change (iL.inv ≫ iL.hom).app ⊤ _ = _
        rw [iL.inv_hom_id]
        rfl
      change pullbackGlobalSections π.left A.bundle (iL.hom.app ⊤ t) = _
      rw [hi]
    have h1 : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (u.left.appTop (eL.hom.app ⊤ (pullbackGlobalSections π.left L.obj t))) =
        (Pi.single m (1 : ℂ) : Fin 2 → ℂ) j := by
      change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.left.appTop
        (eA.hom.app ⊤ (((pullback π.left).map iL.hom).app ⊤
          (pullbackGlobalSections π.left L.obj t)))) = _
      rw [ht]
      exact (heA u j).trans (hval j)
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).1
    exact h1.trans (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)) _).symm
  have hvalΦ : Φ.app ⊤ (pullbackGlobalSections (((scalingActionEndpoint (B := S) m).left)) L.obj t) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((Pi.single m (1 : ℂ) : Fin 2 → ℂ) j) :=
    hframe.trans hRHS
  have hσ1 : σ.app ⊤ (1 : Γ((P₁).left, ⊤)) = t := by
    have h := Scheme.Modules.unitHomEquivTop_apply (M := L.obj) (f := σ)
    rw [show σ = (unitHomEquivTop L.obj).symm t from rfl] at h
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  have hσsmul : (pullbackObjUnitIso (((scalingActionEndpoint (B := S) m).left))).inv ≫
        (pullback (((scalingActionEndpoint (B := S) m).left))).map σ ≫ Φ =
      globalSectionsSmul (𝟙_ (S).Modules) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
        ((Pi.single m (1 : ℂ) : Fin 2 → ℂ) j)) :=
    seidelEndpointSmul _ σ Φ t _ hσ1 hvalΦ
  constructor
  · intro hm
    subst hm
    have hsmul : (pullbackObjUnitIso (((scalingActionEndpoint (B := S) m).left))).inv ≫ (pullback (((scalingActionEndpoint (B := S) m).left))).map σ ≫ Φ = 𝟙 _ := by
      rw [hσsmul, Pi.single_eq_same]
      simp [globalSectionsSmul_one]
    have : IsIso ((pullbackObjUnitIso (((scalingActionEndpoint (B := S) m).left))).inv ≫ (pullback (((scalingActionEndpoint (B := S) m).left))).map σ ≫ Φ) := by
      rw [hsmul]; infer_instance
    have : IsIso (((pullbackObjUnitIso (((scalingActionEndpoint (B := S) m).left))).inv ≫ (pullback (((scalingActionEndpoint (B := S) m).left))).map σ) ≫ Φ) := by
      rw [Category.assoc]; infer_instance
    have := hΦ
    have : IsIso ((pullback (((scalingActionEndpoint (B := S) m).left))).map σ ≫ Φ) :=
      IsIso.of_isIso_comp_left (pullbackObjUnitIso (((scalingActionEndpoint (B := S) m).left))).inv _
    exact IsIso.of_isIso_comp_right _ Φ
  · intro hm
    have hsmul : (pullbackObjUnitIso (((scalingActionEndpoint (B := S) m).left))).inv ≫ (pullback (((scalingActionEndpoint (B := S) m).left))).map σ ≫ Φ = 0 := by
      rw [hσsmul]
      simp [Pi.single_eq_of_ne hm.symm]
    rw [← cancel_epi (pullbackObjUnitIso (((scalingActionEndpoint (B := S) m).left))).inv, ← cancel_mono Φ, Category.assoc,
      Category.assoc, hsmul]
    simp

/-- At the scaling endpoints, evaluating the section on the dual line bundle is an
isomorphism at its own endpoint and zero at the other. -/
theorem seidelEndpointAlpha {X : Scheme.{0}} (L : InvertibleSheaf X)
    (σ : 𝟙_ X.Modules ⟶ L.obj) (z : Fin 2 → (S ⟶ X)) (j : Fin 2)
    (hσ : ∀ m, (m = j → IsIso ((pullback (z m)).map σ)) ∧
      (m ≠ j → (pullback (z m)).map σ = 0)) :
    ∀ m, (m = j → IsIso ((pullback (z m)).map (seidelHorizontalAlpha L σ))) ∧
      (m ≠ j → (pullback (z m)).map (seidelHorizontalAlpha L σ) = 0) := by
  intro m
  unfold seidelHorizontalAlpha
  rw [Functor.map_comp, Functor.map_comp, Functor.Monoidal.map_whiskerRight]
  constructor
  · intro hm
    have : IsIso ((pullback (z m)).map σ) := (hσ m).1 hm
    infer_instance
  · intro hm
    rw [(hσ m).2 hm]
    simp

set_option quotPrecheck false in
/-- Horizontal sections of the relative differentials on the projective line separate the
two endpoints of the scaling action. -/
@[blueprint "HodgeAtoms.seidelHorizontalSections"]
theorem seidelHorizontalSections :
    letI : (P₁).left.Over S := ⟨(P₁).hom⟩
    let z := fun j => (scalingActionEndpoint (B := S) j).left
    let M := (P₁).left.relativeDifferentials ℂ
    ∀ j, ∃ a : M ⟶ 𝟙_ (P₁).left.Modules, IsIso ((pullback (z j)).map a) ∧
      ∀ m, m ≠ j → (pullback (z m)).map a = 0 := by
  let : (P₁).left.Over S := ⟨(P₁).hom⟩
  intro z M j
  have hP := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.isPullback_projectiveLine_terminal ℂ
  let e : projectiveLine ℂ ≅ (P₁).left := hP.isoPullback
  have he : e.hom ≫ (P₁).hom = projectiveLine ℂ ↘ S := hP.isoPullback_hom_fst
  obtain ⟨L, ⟨iL⟩, hLdeg⟩ := seidelHyperplaneDegree e he
  obtain ⟨φM⟩ := exists_iso_relativeDifferentials_dualTensor e he L hLdeg
  let A := Stacks.ProjectiveSpaceModuli.universalTupleOver 1 S
  let t : Γ(L.obj, ⊤) := iL.inv.app ⊤ (A.coord j)
  let σ : 𝟙_ (P₁).left.Modules ⟶ L.obj := (unitHomEquivTop L.obj).symm t
  let a : M ⟶ 𝟙_ (P₁).left.Modules := φM.hom ≫
    (InvertibleSheaf.tensorProductObjIso (InvertibleSheaf.dual L)
      (InvertibleSheaf.dual L)).hom ≫
    (seidelHorizontalAlpha L σ ⊗ₘ seidelHorizontalAlpha L σ) ≫
      (λ_ (𝟙_ (P₁).left.Modules)).hom
  obtain ⟨π, hπ⟩ := exists_puncturedPlane_toProjectiveLine
  obtain ⟨eA, heA⟩ := seidelPlaneCoordinateFrame π hπ
  have hσ := seidelEndpointSection iL π hπ eA heA j
  have hαpull := seidelEndpointAlpha L σ (fun m => (scalingActionEndpoint (B := S) m).left) j hσ
  have ht : ∀ m : Fin 2,
      (pullback ((scalingActionEndpoint (B := S) m).left)).map
          (seidelHorizontalAlpha L σ ⊗ₘ seidelHorizontalAlpha L σ) =
        (Functor.Monoidal.μIso (pullback ((scalingActionEndpoint (B := S) m).left)) _ _).inv ≫
          ((pullback ((scalingActionEndpoint (B := S) m).left)).map (seidelHorizontalAlpha L σ) ⊗ₘ
            (pullback ((scalingActionEndpoint (B := S) m).left)).map (seidelHorizontalAlpha L σ)) ≫
            (Functor.Monoidal.μIso (pullback ((scalingActionEndpoint (B := S) m).left)) _ _).hom := by
    intro m
    simp [Functor.Monoidal.μIso_hom, Functor.LaxMonoidal.μ_natural]
  refine ⟨a, ?_, ?_⟩
  · have : IsIso ((pullback (z j)).map (seidelHorizontalAlpha L σ)) := (hαpull j).1 rfl
    show IsIso ((pullback (z j)).map (φM.hom ≫
      (InvertibleSheaf.tensorProductObjIso (InvertibleSheaf.dual L)
        (InvertibleSheaf.dual L)).hom ≫
      (seidelHorizontalAlpha L σ ⊗ₘ seidelHorizontalAlpha L σ) ≫
        (λ_ (𝟙_ (P₁).left.Modules)).hom))
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ht j]
    infer_instance
  · intro m hm
    have hα0 : (pullback (z m)).map (seidelHorizontalAlpha L σ) = 0 := (hαpull m).2 hm
    show (pullback (z m)).map (φM.hom ≫
      (InvertibleSheaf.tensorProductObjIso (InvertibleSheaf.dual L)
        (InvertibleSheaf.dual L)).hom ≫
      (seidelHorizontalAlpha L σ ⊗ₘ seidelHorizontalAlpha L σ) ≫
        (λ_ (𝟙_ (P₁).left.Modules)).hom) = 0
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ht m, hα0]
    simp

end HodgeAtoms
