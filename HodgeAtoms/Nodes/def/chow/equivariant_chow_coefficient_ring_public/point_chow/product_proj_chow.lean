module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.product_proj_structure
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.Tower
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.Map
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.TowerChow
public import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.IteratedChernCap
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassHigher.ProjectiveBundleRelation
public import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.ChowSteps
public import StacksFrontier.AlgebraicGeometry.Chow.BoundedDeltaDimension
public import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.LciGysinCompletedCap
public import StacksFrontier.AlgebraicGeometry.Chow.Degrees.ZeroCycleDegree
public import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.LciGysinFundamentalClass
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.FirstChernComm
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.BivariantChernCap
public import StacksFrontier.AlgebraicGeometry.Chow.ChernCapDivisorInduction
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassHigher.Transport
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.TowerBaseChange
public import StacksFrontier.AlgebraicGeometry.WeilDeRham.ProjectiveSpacePointClass
public import StacksFrontier.AlgebraicGeometry.Blowup.TwistDegreeOne
public import StacksFrontier.AlgebraicGeometry.ProjIdealSheaf.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothProjectiveVariety
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import StacksFrontier.AlgebraicGeometry.Spaces.ChowLemma.SelfProdUnderlying
public import StacksFrontier.AlgebraicGeometry.Curves.PrescribedLowCohomologyFieldExtension
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Integral
public import StacksFrontier.AlgebraicGeometry.Chow.VoevodskyNilpotence.SmashPowerChernCap
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.proj_model_tower
import StacksFrontier.AlgebraicGeometry.Blowup.ProjBaseChangeGlobal
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural
import StacksFrontier.AlgebraicGeometry.Morphisms.Open.OverField
import StacksFrontier.AlgebraicGeometry.Chow.FibreCycles.EmbeddedPointCounterexample
import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.CapPowCommute
import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.GlobalTop
import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.Formula

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped Bicategory

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack

universe u

/-- The polynomial projective space model with coordinates indexed by `ULift (Fin (n+1))` is
isomorphic over `Spec K` to the base-change model of projective space. -/
theorem P_std_exists_iso_projectiveSpaceOverRing (K : Type u) [Field K] (n : ℕ) :
    ∃ e : (P_std K n).left ≅
        Stacks.AlgebraicGeometry.projectiveSpaceOverRing n (CommRingCat.of K),
      e.hom ≫ pullback.fst (terminal.from (AlgebraicGeometry.Spec (CommRingCat.of K)))
        (terminal.from (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n)) =
        (P_std K n).hom := by
  classical
  let A := MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 1))) K
  let B := Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading K n
  let p : AlgebraicGeometry.Proj A ⟶ AlgebraicGeometry.Spec (CommRingCat.of K) :=
    AlgebraicGeometry.Proj.toSpecZero A ≫ AlgebraicGeometry.Spec.map (CommRingCat.ofHom
      (ProjectiveSpace.degreeZeroEquiv (ULift.{u} (Fin (n + 1))) K).symm.toRingHom)
  let eAtoB : MvPolynomial (ULift.{u} (Fin (n + 1))) K ≃ₐ[K]
      MvPolynomial (Fin (n + 1)) K := MvPolynomial.renameEquiv K Equiv.ulift
  let g : B →+*ᵍ A :=
    { toRingHom := eAtoB.symm.toRingHom
      map_mem := fun {i x} hx =>
        (MvPolynomial.mem_homogeneousSubmodule i _).2
          ((MvPolynomial.mem_homogeneousSubmodule i _).1 hx |>.rename_isHomogeneous) }
  let gInv : A →+*ᵍ B :=
    { toRingHom := eAtoB.toRingHom
      map_mem := fun {i x} hx =>
        (MvPolynomial.mem_homogeneousSubmodule i _).2
          ((MvPolynomial.mem_homogeneousSubmodule i _).1 hx |>.rename_isHomogeneous) }
  have hcomp : ∀ x : MvPolynomial (Fin (n + 1)) K, gInv (g x) = x := by
    intro x
    change eAtoB (eAtoB.symm x) = x
    exact eAtoB.apply_symm_apply x
  have hcomp' : ∀ x : MvPolynomial (ULift.{u} (Fin (n + 1))) K, g (gInv x) = x := by
    intro x
    change eAtoB.symm (eAtoB x) = x
    exact eAtoB.symm_apply_apply x
  have hgg : g.comp gInv = GradedRingHom.id A := by
    apply GradedRingHom.ext
    intro x
    exact hcomp' x
  have hgg' : gInv.comp g = GradedRingHom.id B := by
    apply GradedRingHom.ext
    intro x
    exact hcomp x
  have hgIrr : HomogeneousIdeal.irrelevant A ≤ (HomogeneousIdeal.irrelevant B).map g :=
    HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range g
      (fun d hd h hh => ⟨gInv h, hcomp' h⟩)
  have hgInvIrr : HomogeneousIdeal.irrelevant B ≤ (HomogeneousIdeal.irrelevant A).map gInv :=
    HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range gInv
      (fun d hd h hh => ⟨g h, hcomp h⟩)
  haveI : IsIso (AlgebraicGeometry.Proj.map g hgIrr) :=
    Stacks.AlgebraicGeometry.Proj.isIso_map hgIrr hgInvIrr hgg' hgg
  let e1 : AlgebraicGeometry.Proj A ≅ AlgebraicGeometry.Proj B :=
    asIso (AlgebraicGeometry.Proj.map g hgIrr)
  have hscalar :
      Stacks.ProjectiveCohomology.polyDegreeZeroHom K n ≫
          CommRingCat.ofHom g.gradedZeroRingHom =
        CommRingCat.ofHom
          (ProjectiveSpace.degreeZeroEquiv (ULift.{u} (Fin (n + 1))) K).symm.toRingHom := by
    rw [Stacks.ProjectiveCohomology.polyDegreeZeroHom_eq_ofHom_algebraMap]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    apply Subtype.ext
    change (MvPolynomial.renameEquiv K Equiv.ulift.symm)
      (MvPolynomial.C r : MvPolynomial (Fin (n + 1)) K) = MvPolynomial.C r
    simp
  have he1 : e1.hom ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff K n = p := by
    have hmap := AlgebraicGeometry.Proj.map_toSpecZero g hgIrr
    have hproj : Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff K n =
        AlgebraicGeometry.Proj.toSpecZero B ≫
          AlgebraicGeometry.Spec.map (Stacks.ProjectiveCohomology.polyDegreeZeroHom K n) := by
      rw [Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.projToSpecCoeff_eq_projModelToSpec K n,
        Stacks.ProjectiveCohomology.projModelToSpec_eq]
    change AlgebraicGeometry.Proj.map g hgIrr ≫
      Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff K n = p
    rw [hproj, ← Category.assoc]
    rw [hmap]
    rw [Category.assoc]
    rw [← AlgebraicGeometry.Spec.map_comp]
    rw [hscalar]
  let e2 := Stacks.ProjectiveCohomology.projModelIso K n
  have he2 : e2.hom ≫ pullback.fst (terminal.from (AlgebraicGeometry.Spec (CommRingCat.of K)))
      (terminal.from (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n)) =
      Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff K n := by
    rw [Stacks.ProjectiveCohomology.projModelIso_hom_structureMorphism]
    exact (Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.projToSpecCoeff_eq_projModelToSpec K n).symm
  refine ⟨e1 ≪≫ e2, ?_⟩
  simp only [Iso.trans_hom, Category.assoc]
  rw [he2]
  change e1.hom ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff K n = p
  exact he1

theorem P_std_geometricallyIntegral (K : Type u) [Field K] (n : ℕ) :
    AlgebraicGeometry.GeometricallyIntegral (P_std K n).hom := by
  rw [Stacks.AlgebraicGeometry.geometricallyIntegral_iff_isIntegral_pullback]
  intro L _ _
  obtain ⟨e, he⟩ := P_std_exists_iso_projectiveSpaceOverRing K n
  let S := AlgebraicGeometry.Spec (CommRingCat.of K)
  let T := AlgebraicGeometry.Spec (CommRingCat.of L)
  let q : T ⟶ S := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap K L))
  let pY : Stacks.AlgebraicGeometry.projectiveSpaceOverRing n (CommRingCat.of K) ⟶ S :=
    pullback.fst (terminal.from S)
      (terminal.from (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n))
  let eMap := pullback.map (P_std K n).hom q pY q e.hom (𝟙 T) (𝟙 S)
    (by rw [Category.comp_id, he])
    (by rw [Category.comp_id, Category.id_comp])
  haveI : IsIso eMap := by
    dsimp [eMap]
    exact pullback.map_isIso (P_std K n).hom q pY q e.hom (𝟙 T) (𝟙 S)
      (by rw [Category.comp_id, he]) (by rw [Category.comp_id, Category.id_comp])
  let ePb : pullback (P_std K n).hom q ≅ pullback pY q := asIso eMap
  have hIntT : AlgebraicGeometry.IsIntegral
      (Stacks.AlgebraicGeometry.projectiveSpaceOver n T) :=
    Stacks.AlgebraicGeometry.projectiveSpaceOverRing.isIntegral (R := L) (n := n)
  let eBC := Stacks.AlgebraicGeometry.projectiveSpaceOverBaseChangeIso (n := n) q
  have hBC : AlgebraicGeometry.IsIntegral (pullback pY q) :=
    @AlgebraicGeometry.IsIntegral.of_isIso _ _ hIntT eBC.inv (Iso.isIso_inv eBC)
  have hPb : AlgebraicGeometry.IsIntegral (pullback (P_std K n).hom q) :=
    @AlgebraicGeometry.IsIntegral.of_isIso _ _ hBC ePb.inv (Iso.isIso_inv ePb)
  exact hPb

theorem P_std_flat (K : Type u) [Field K] (n : ℕ) :
    AlgebraicGeometry.Flat (P_std K n).hom := by
  obtain ⟨_, hFlat, _⟩ :=
    Stacks.WeilDeRham.locallyOfFiniteType_flat_relativeDimension_of_isProjectiveTower
      (isProjectiveTower_projMvPolynomial K n)
  exact hFlat

/-- The twisting sheaf pulled back from the zeroth factor agrees with the twist pulled back along
the projection onto the standard projective space. -/
noncomputable def productProjLineZeroTowerIso (K : Type u) [Field K] (n r : ℕ) :
    productProjLine K n (r + 1) 0 ≅
      (Scheme.Modules.pullback (productProjPr₂ K n r)).obj
        (AlgebraicGeometry.Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 1))) K) 1) := by
  rw [productProjPr₂_eq_pi_zero]
  rw [productProjLine_eq]

/-- The twist pulled back along `productProjPr₂` is invertible. -/
instance productProjLineZeroTower_isInvertible (K : Type u) [Field K] (n r : ℕ) :
    Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      (X_r K n (r + 1)).sheaf.obj (X_r K n (r + 1)).ringCatSheaf.property
      ((Scheme.Modules.pullback (productProjPr₂ K n r)).obj
        (AlgebraicGeometry.Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 1))) K) 1)) :=
  Stacks.UFDExtensionGlobal.isInvertible_of_iso (productProjLineZeroTowerIso K n r)
    (productProjLine_isInvertible K n (r + 1) 0)

/-- The twisting sheaf pulled back from the `(i.succ)`-th factor of the `(r+1)`-fold product is
the pullback along `productProjPr₁` of the twisting sheaf from the `i`-th factor. -/
noncomputable def productProjLineSuccIso (K : Type u) [Field K] (n r : ℕ) (i : Fin r) :
    productProjLine K n (r + 1) i.succ ≅
      (Scheme.Modules.pullback (productProjPr₁ K n r)).obj
        (productProjLine K n r i) := by
  let A := MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 1))) K
  let M : (P_std K n).left.Modules := AlgebraicGeometry.Proj.twistingSheaf A 1
  have hpi : productProjPi K n (r + 1) i.succ =
      productProjPr₁ K n r ≫ productProjPi K n r i :=
    (productProjPr₁_comp_pi K n r i).symm
  rw [productProjLine_eq (K := K) (n := n) (r := r + 1) (j := i.succ),
    productProjLine_eq (K := K) (n := n) (r := r) (j := i)]
  exact ((Scheme.Modules.pullbackCongr hpi).app M).trans
    ((Scheme.Modules.pullbackComp (productProjPr₁ K n r)
      (productProjPi K n r i)).symm.app M)

/-- A product of a geometrically integral flat morphism and an integral locally noetherian
scheme is integral. -/
theorem productProj_isIntegral (K : Type u) [Field K] (n r : ℕ) :
    AlgebraicGeometry.IsIntegral (X_r K n r) := by
  induction r with
  | zero =>
      have hterm : IsTerminal (productProjOver K n 0) := by
        let F : Discrete (ULift.{u} (Fin 0)) ⥤
            Over (AlgebraicGeometry.Spec (CommRingCat.of K)) :=
          Discrete.functor (fun _ : ULift.{u} (Fin 0) => P_std K n)
        exact (CategoryTheory.Limits.isLimitEquivIsTerminalOfIsEmpty
          (C := Over (AlgebraicGeometry.Spec (CommRingCat.of K)))
          (F := F)
          (Fan.mk (∏ᶜ fun _ : ULift.{u} (Fin 0) => P_std K n)
            (Pi.π (fun _ : ULift.{u} (Fin 0) => P_std K n)))).toFun
          (productIsProduct (fun _ : ULift.{u} (Fin 0) => P_std K n))
      haveI : IsIso (sX_r K n 0) := Stacks.CategoryTheory.Over.isIso_hom_of_isTerminal hterm
      haveI : AlgebraicGeometry.IsIntegral (AlgebraicGeometry.Spec (CommRingCat.of K)) := by
        haveI : Stacks.AlgebraicGeometry.IsVariety K
            (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of K))) :=
          Stacks.Chow.isVariety_id_spec K
        exact (Stacks.AlgebraicGeometry.IsVariety.toIsIntegral
          (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of K))))
      exact AlgebraicGeometry.IsIntegral.of_isIso (asIso (sX_r K n 0)).symm.hom
  | succ r ih =>
      haveI : AlgebraicGeometry.Flat (P_std K n).hom := P_std_flat K n
      haveI : AlgebraicGeometry.UniversallyOpen (P_std K n).hom :=
        Stacks.AlgebraicGeometry.universallyOpen_of_field K (P_std K n).hom
      haveI : AlgebraicGeometry.GeometricallyIntegral (P_std K n).hom :=
        P_std_geometricallyIntegral K n
      haveI : AlgebraicGeometry.IsIntegral (X_r K n r) := ih
      haveI : AlgebraicGeometry.IsLocallyNoetherian (X_r K n r) := by
        haveI : AlgebraicGeometry.IsLocallyNoetherian
            (AlgebraicGeometry.Spec (CommRingCat.of K)) := by infer_instance
        exact AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian (sX_r K n r)
      haveI : AlgebraicGeometry.IsIntegral (pullback (P_std K n).hom (sX_r K n r)) :=
        inferInstance
      let eStep : X_r K n (r + 1) ≅ pullback (P_std K n).hom (sX_r K n r) :=
        (Over.forget _).mapIso (productProjStepOverIso K n r) ≪≫
          Over.prodLeftIsoPullback (P_std K n) (productProjOver K n r)
      exact AlgebraicGeometry.IsIntegral.of_isIso eStep.symm.hom

theorem productProj_schemeDeltaDimension_le (K : Type u) [Field K] (n r : ℕ) :
    Stacks.Chow.schemeDeltaDimension (Stacks.Chow.fieldChowSituation K) (sX_r K n r) ≤
      ((r * n : ℕ) : EInt) := by
  let C := Stacks.Chow.fieldChowSituation K
  induction r with
  | zero =>
      have hterm : IsTerminal (productProjOver K n 0) := by
        let F : Discrete (ULift.{u} (Fin 0)) ⥤
            Over (AlgebraicGeometry.Spec (CommRingCat.of K)) :=
          Discrete.functor (fun _ : ULift.{u} (Fin 0) => P_std K n)
        exact (CategoryTheory.Limits.isLimitEquivIsTerminalOfIsEmpty
          (C := Over (AlgebraicGeometry.Spec (CommRingCat.of K)))
          (F := F)
          (Fan.mk (∏ᶜ fun _ : ULift.{u} (Fin 0) => P_std K n)
            (Pi.π (fun _ : ULift.{u} (Fin 0) => P_std K n)))).toFun
          (productIsProduct (fun _ : ULift.{u} (Fin 0) => P_std K n))
      haveI : IsIso (sX_r K n 0) := Stacks.CategoryTheory.Over.isIso_hom_of_isTerminal hterm
      let e0 : X_r K n 0 ≅ (Stacks.Chow.fieldChowSituation K).S := asIso (sX_r K n 0)
      have hbase : Stacks.Chow.schemeDeltaDimension C (sX_r K n 0) =
          Stacks.Chow.schemeDeltaDimension C (𝟙 (Stacks.Chow.fieldChowSituation K).S) := by
        have h := Stacks.Chow.schemeDeltaDimension_comp_iso C e0
          (𝟙 (Stacks.Chow.fieldChowSituation K).S)
        have heq : e0.hom ≫ 𝟙 (Stacks.Chow.fieldChowSituation K).S = sX_r K n 0 := by simp [e0]
        exact (Stacks.Chow.schemeDeltaDimension_congr C heq).symm.trans h
      have hle : Stacks.Chow.schemeDeltaDimension C
          (𝟙 (Stacks.Chow.fieldChowSituation K).S) ≤
          (((0 * n : ℕ) : ℤ) : EInt) := by
        apply Stacks.Chow.schemeDeltaDimension_le_of_forall_point_le
        intro t
        rw [Stacks.Chow.relativeDimension_id_fieldChowSituation_eq_zero K t]
        simp
      exact hbase.trans_le hle
  | succ r ih =>
      let A := MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 1))) K
      have hP : Stacks.Chow.IsProjectiveTower n (P_std K n).hom
          (AlgebraicGeometry.Proj.twistingSheaf A 1) :=
        isProjectiveTower_projMvPolynomial K n
      have hTower : Stacks.Chow.IsProjectiveTower n (productProjPr₁ K n r)
          ((Scheme.Modules.pullback (productProjPr₂ K n r)).obj
            (AlgebraicGeometry.Proj.twistingSheaf A 1)) :=
        hP.of_isPullback (productProjPr_isPullback K n r) (Iso.refl _)
      obtain ⟨hLft, hFlat, hRel⟩ :=
        Stacks.WeilDeRham.locallyOfFiniteType_flat_relativeDimension_of_isProjectiveTower hTower
      haveI : AlgebraicGeometry.Flat (productProjPr₁ K n r) := hFlat
      haveI : AlgebraicGeometry.LocallyOfFiniteType (productProjPr₁ K n r) := hLft
      have heq : sX_r K n (r + 1) = productProjPr₁ K n r ≫ sX_r K n r :=
        (productProjPr₁_comp_sX K n r).symm
      have hcongr : Stacks.Chow.schemeDeltaDimension C (sX_r K n (r + 1)) =
          Stacks.Chow.schemeDeltaDimension C (productProjPr₁ K n r ≫ sX_r K n r) :=
        Stacks.Chow.schemeDeltaDimension_congr C heq
      rw [hcongr]
      have h := Stacks.Chow.SectionZeroScheme.schemeDeltaDimension_le_of_flat C
        (sX_r K n r) (productProjPr₁ K n r) n hRel ih
      have hbound : WithBotTop.coe (((r * n : ℕ) : ℤ) + (n : ℤ)) ≤
          (((r + 1) * n : ℕ) : EInt) := by
        have hInt : ((r * n : ℕ) : ℤ) + (n : ℤ) = (((r + 1) * n : ℕ) : ℤ) := by
          push_cast
          ring
        rw [hInt]
        exact le_rfl
      exact h.trans hbound

/-- The structure morphism of the empty product to `Spec K` is an isomorphism. -/
theorem isIso_sX_r_zero (K : Type u) [Field K] (n : ℕ) : IsIso (sX_r K n 0) := by
  have hterm : IsTerminal (productProjOver K n 0) := by
    let F : Discrete (ULift.{u} (Fin 0)) ⥤
        Over (AlgebraicGeometry.Spec (CommRingCat.of K)) :=
      Discrete.functor (fun _ : ULift.{u} (Fin 0) => P_std K n)
    exact (CategoryTheory.Limits.isLimitEquivIsTerminalOfIsEmpty
      (C := Over (AlgebraicGeometry.Spec (CommRingCat.of K)))
      (F := F)
      (Fan.mk (∏ᶜ fun _ : ULift.{u} (Fin 0) => P_std K n)
        (Pi.π (fun _ : ULift.{u} (Fin 0) => P_std K n)))).toFun
      (productIsProduct (fun _ : ULift.{u} (Fin 0) => P_std K n))
  exact Stacks.CategoryTheory.Over.isIso_hom_of_isTerminal hterm

/-- Transporting a fundamental class along an equality of degrees. -/
theorem chowGroupCast_fundamentalChowClass (C : Stacks.Chow.ChowSituation.{u})
    {T : Scheme.{u}} (sT : T ⟶ C.S) [AlgebraicGeometry.LocallyOfFiniteType sT]
    {k l : ℤ} (h : k = l) :
    Stacks.Chow.chowGroupCast C sT h (Stacks.Chow.fundamentalChowClass C sT k) =
      Stacks.Chow.fundamentalChowClass C sT l :=
  eq_of_heq ((Stacks.Chow.chowGroupCast_heq C sT h _).trans
    (Stacks.Chow.fundamentalChowClass_heq C sT h))

/-- The Chow basis statement in degree zero product. -/
theorem productProj_chowBasis_zero (K : Type u) [Field K] (n : ℕ) (d : ℤ) :
    let I := {α : Fin 0 → Fin (n + 1) //
      ((0 * n : ℕ) : ℤ) - ∑ j, ((α j : ℕ) : ℤ) = d}
    Function.Bijective
      (Finsupp.linearCombination ℤ (fun α : I =>
        Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K) (sX_r K n 0) α.2
          (monomialCap K n 0 (fun j => (α.1 j).val)
            (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K) (sX_r K n 0)
              ((0 * n : ℕ) : ℤ))))) := by
  dsimp only
  let C := Stacks.Chow.fieldChowSituation K
  have hδ : ∀ x : C.S, C.dimensionFunction x = 0 :=
    Stacks.Chow.fieldChowSituation_dimensionFunction K
  haveI : AlgebraicGeometry.IsIntegral C.S := by
    haveI : Stacks.AlgebraicGeometry.IsVariety K (𝟙 C.S) :=
      Stacks.Chow.isVariety_id_spec K
    exact Stacks.AlgebraicGeometry.IsVariety.toIsIntegral (𝟙 C.S)
  haveI : IsIso (sX_r K n 0) := isIso_sX_r_zero K n
  let e0 : X_r K n 0 ≅ C.S := asIso (sX_r K n 0)
  have he0 : e0.hom ≫ 𝟙 C.S = sX_r K n 0 := by
    simp [e0]
  by_cases hd : d = 0
  · subst d
    let α0 : {α : Fin 0 → Fin (n + 1) //
        ((0 * n : ℕ) : ℤ) - ∑ j, ((α j : ℕ) : ℤ) = 0} :=
      ⟨Fin.elim0, by simp⟩
    haveI : Unique {α : Fin 0 → Fin (n + 1) //
        ((0 * n : ℕ) : ℤ) - ∑ j, ((α j : ℕ) : ℤ) = 0} :=
      uniqueOfSubsingleton α0
    let v : {α : Fin 0 → Fin (n + 1) //
        ((0 * n : ℕ) : ℤ) - ∑ j, ((α j : ℕ) : ℤ) = 0} →
        Stacks.Chow.chowGroup C (sX_r K n 0) 0 :=
      fun α => Stacks.Chow.chowGroupCast C (sX_r K n 0) α.2
        (monomialCap K n 0 (fun j => (α.1 j).val)
          (Stacks.Chow.fundamentalChowClass C (sX_r K n 0) ((0 * n : ℕ) : ℤ)))
    have hv : v α0 = Stacks.Chow.fundamentalChowClass C (sX_r K n 0) 0 := by
      show Stacks.Chow.chowGroupCast C (sX_r K n 0) α0.2
        (monomialCap K n 0 (fun j => (α0.1 j).val)
          (Stacks.Chow.fundamentalChowClass C (sX_r K n 0) ((0 * n : ℕ) : ℤ))) =
        Stacks.Chow.fundamentalChowClass C (sX_r K n 0) 0
      rw [monomialCap_zero_apply]
      change Stacks.Chow.chowGroupCast C (sX_r K n 0) _
          (Stacks.Chow.chowGroupCast C (sX_r K n 0) _
            (Stacks.Chow.fundamentalChowClass C (sX_r K n 0) ((0 * n : ℕ) : ℤ))) = _
      rw [Stacks.Chow.chowGroupCast_chowGroupCast]
      exact chowGroupCast_fundamentalChowClass C (sX_r K n 0) _
    let pt : C.S := Classical.choice (show Nonempty C.S from inferInstance)
    let deg : Stacks.Chow.chowGroup C (sX_r K n 0) 0 ≃+ ℤ :=
      (Stacks.Chow.chowGroupEquivOfIso C (sX_r K n 0) (𝟙 C.S) e0.hom he0 0).trans
        (Stacks.Chow.chowGroupBaseEquivInt C hδ pt)
    have hdegv : deg (v default) = 1 := by
      rw [show (default : {α : Fin 0 → Fin (n + 1) //
          ((0 * n : ℕ) : ℤ) - ∑ j, ((α j : ℕ) : ℤ) = 0}) = α0 from
        Subsingleton.elim _ _]
      rw [hv]
      change Stacks.Chow.chowGroupBaseEquivInt C hδ pt
        (Stacks.Chow.chowPushforwardOfIso C (sX_r K n 0) (𝟙 C.S) e0.hom he0 0
          (Stacks.Chow.fundamentalChowClass C (sX_r K n 0) 0)) = 1
      rw [Stacks.Chow.chowPushforwardOfIso_fundamentalChowClass C (sX_r K n 0) (𝟙 C.S)
        e0.hom he0 0]
      exact Stacks.Chow.chowGroupBaseEquivInt_fundamentalChowClass C hδ pt
    change Function.Bijective (Finsupp.linearCombination ℤ v)
    have hdegF : ∀ l : _ →₀ ℤ,
        deg (Finsupp.linearCombination ℤ v l) = l default := by
      intro l
      rw [Finsupp.linearCombination_unique ℤ l v, map_zsmul, hdegv]
      simp
    constructor
    · intro a b hab
      have h := congrArg deg hab
      rw [hdegF a, hdegF b] at h
      apply Finsupp.ext
      intro i
      have hi : i = default := Subsingleton.elim i default
      rw [hi]
      exact h
    · intro y
      refine ⟨Finsupp.single (default : {α : Fin 0 → Fin (n + 1) //
        ((0 * n : ℕ) : ℤ) - ∑ j, ((α j : ℕ) : ℤ) = 0}) (deg y), ?_⟩
      apply deg.injective
      rw [hdegF]
      simp
  · haveI hI : IsEmpty {α : Fin 0 → Fin (n + 1) //
        ((0 * n : ℕ) : ℤ) - ∑ j, ((α j : ℕ) : ℤ) = d} :=
      ⟨fun α => hd (by simpa using α.2.symm)⟩
    haveI : Subsingleton ({α : Fin 0 → Fin (n + 1) //
        ((0 * n : ℕ) : ℤ) - ∑ j, ((α j : ℕ) : ℤ) = d} →₀ ℤ) := by
      constructor
      intro a b
      ext i
      exact (hI.false i).elim
    haveI : Subsingleton (Stacks.Chow.chowGroup C (sX_r K n 0) d) := by
      constructor
      intro x y
      let eqv := Stacks.Chow.chowGroupEquivOfIso C (sX_r K n 0) (𝟙 C.S) e0.hom he0 d
      apply eqv.injective
      have hzero : ∀ z : Stacks.Chow.chowGroup C (𝟙 C.S) d, z = 0 := by
        intro z
        exact Stacks.Chow.chowGroup_eq_zero C (𝟙 C.S)
          (fun x hx => by
            rw [Stacks.Chow.relativeDimension_id_fieldChowSituation_eq_zero K x] at hx
            exact hd hx.symm) z
      rw [hzero (eqv x), hzero (eqv y)]
    constructor
    · intro a b _
      exact Subsingleton.elim a b
    · intro y
      exact ⟨0, Subsingleton.elim _ _⟩

theorem tailSum_map_succ (r : ℕ) (a : ℕ) (β : Fin r → ℕ) (l : List (Fin r)) :
    ((l.map Fin.succ).map (fun j : Fin (r + 1) =>
      ((Fin.cons (α := fun _ => ℕ) a β j : ℕ) : ℤ))).sum =
      (l.map (fun j : Fin r => (β j : ℤ))).sum := by
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  simp [Fin.cons_succ]

theorem bundlePullback_capPow_line_succ (K : Type u) [Field K] (n r : ℕ) (i : Fin r)
    [AlgebraicGeometry.LocallyOfFiniteType (productProjPr₁ K n r)]
    [AlgebraicGeometry.Flat (productProjPr₁ K n r)]
    (hsP : productProjPr₁ K n r ≫ sX_r K n r = sX_r K n (r + 1))
    (hRel : Stacks.AlgebraicGeometry.RelativeDimension (productProjPr₁ K n r) n)
    (s : ℕ) (a m : ℤ) (h : a = m + s)
    (x : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) (sX_r K n r) a) :
    Stacks.Chow.bundlePullback (Stacks.Chow.fieldChowSituation K)
        (sX_r K n r) (sX_r K n (r + 1)) (productProjPr₁ K n r) hsP n hRel m
        (Stacks.Chow.capPow (Stacks.Chow.fieldChowSituation K) (sX_r K n r)
          (Stacks.Chow.invCap (Stacks.Chow.fieldChowSituation K) (sX_r K n r)
            (productProjLine K n r i)) s a m h x) =
      Stacks.Chow.capPow (Stacks.Chow.fieldChowSituation K) (sX_r K n (r + 1))
        (Stacks.Chow.invCap (Stacks.Chow.fieldChowSituation K) (sX_r K n (r + 1))
          (productProjLine K n (r + 1) i.succ))
        s (a + n) (m + n) (by omega)
        (Stacks.Chow.bundlePullback (Stacks.Chow.fieldChowSituation K)
          (sX_r K n r) (sX_r K n (r + 1)) (productProjPr₁ K n r) hsP n hRel a x) := by
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      (X_r K n (r + 1)).sheaf.obj (X_r K n (r + 1)).ringCatSheaf.property
      ((Scheme.Modules.pullback (productProjPr₁ K n r)).obj (productProjLine K n r i)) :=
    Stacks.RelativeProj.isInvertible_pullback_obj (productProjPr₁ K n r)
      (productProjLine K n r i) (productProjLine_isInvertible K n r i)
  change Stacks.Chow.flatPullbackChowOfRelativeDimension (Stacks.Chow.fieldChowSituation K)
      (sX_r K n (r + 1)) (sX_r K n r) (productProjPr₁ K n r) hsP n hRel m
      (Stacks.Chow.capPow (Stacks.Chow.fieldChowSituation K) (sX_r K n r)
        (Stacks.Chow.invCap (Stacks.Chow.fieldChowSituation K) (sX_r K n r)
          (productProjLine K n r i)) s a m h x) =
    Stacks.Chow.capPow (Stacks.Chow.fieldChowSituation K) (sX_r K n (r + 1))
      (Stacks.Chow.invCap (Stacks.Chow.fieldChowSituation K) (sX_r K n (r + 1))
        (productProjLine K n (r + 1) i.succ))
      s (a + n) (m + n) (by omega)
      (Stacks.Chow.flatPullbackChowOfRelativeDimension (Stacks.Chow.fieldChowSituation K)
        (sX_r K n (r + 1)) (sX_r K n r) (productProjPr₁ K n r) hsP n hRel a x)
  have h1 := Stacks.Chow.flatPullbackChowOfRelativeDimension_capPow
    (Stacks.Chow.fieldChowSituation K) (sX_r K n (r + 1)) (sX_r K n r)
    (productProjPr₁ K n r) hsP n hRel (productProjLine K n r i) s a m h x
  rw [h1]
  exact Stacks.Chow.GenuineChern.capPow_invCap_congr
    (Stacks.Chow.fieldChowSituation K) (sX_r K n (r + 1))
    (productProjLineSuccIso K n r i).symm s (a + n) (m + n) (by omega)
    (Stacks.Chow.flatPullbackChowOfRelativeDimension (Stacks.Chow.fieldChowSituation K)
      (sX_r K n (r + 1)) (sX_r K n r) (productProjPr₁ K n r) hsP n hRel a x)

theorem bundlePullback_monomialCapAux_tail (K : Type u) [Field K] (n r : ℕ)
    [AlgebraicGeometry.LocallyOfFiniteType (productProjPr₁ K n r)]
    [AlgebraicGeometry.Flat (productProjPr₁ K n r)]
    (hsP : productProjPr₁ K n r ≫ sX_r K n r = sX_r K n (r + 1))
    (hRel : Stacks.AlgebraicGeometry.RelativeDimension (productProjPr₁ K n r) n)
    (a : ℕ) (β : Fin r → ℕ) (l : List (Fin r)) (d : ℤ)
    (x : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) (sX_r K n r) d) :
    Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K) (sX_r K n (r + 1))
        (by
          have hsum := tailSum_map_succ r a β l
          rw [hsum]
          ring)
        (Stacks.Chow.bundlePullback (Stacks.Chow.fieldChowSituation K)
          (sX_r K n r) (sX_r K n (r + 1)) (productProjPr₁ K n r) hsP n hRel
          (d - (l.map (fun j => (β j : ℤ))).sum)
          (monomialCapAux K n r β l d x)) =
      monomialCapAux K n (r + 1)
        (Fin.cons (α := fun _ => ℕ) a β)
        (l.map Fin.succ) (d + n)
        (Stacks.Chow.bundlePullback (Stacks.Chow.fieldChowSituation K)
          (sX_r K n r) (sX_r K n (r + 1)) (productProjPr₁ K n r) hsP n hRel d x) := by
  induction l generalizing d with
  | nil =>
      dsimp only [List.map]
      rw [monomialCapAux_nil]
      rw [monomialCapAux_nil]
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
      rw [Stacks.Chow.bundlePullback_chowGroupCast]
      rw [Stacks.Chow.chowGroupCast_chowGroupCast]
  | cons j l ih =>
      dsimp only [List.map]
      rw [monomialCapAux_cons]
      rw [monomialCapAux_cons]
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
      rw [Stacks.Chow.bundlePullback_chowGroupCast]
      rw [Stacks.Chow.chowGroupCast_chowGroupCast]
      rw [bundlePullback_capPow_line_succ K n r j hsP hRel (β j)
        (d - (l.map (fun i => (β i : ℤ))).sum)
        ((d - (l.map (fun i => (β i : ℤ))).sum) - (β j : ℤ)) (by ring)
        ((monomialCapAux K n r β l d) x)]
      rw [← ih d x]
      rw [Stacks.Chow.capPow_cast]
      rw [Stacks.Chow.chowGroupCast_eq_iff]
      rw [Stacks.Chow.chowGroupCast_chowGroupCast]
      rw [Stacks.Chow.chowGroupCast_capPow]
      rfl

theorem chowGroupCast_eq_of_heq (K : Type u) [Field K] {X : Scheme.{u}}
    (q : X ⟶ (Stacks.Chow.fieldChowSituation K).S)
    [AlgebraicGeometry.LocallyOfFiniteType q]
    {k l m : ℤ} {h1 : k = m} {h2 : l = m}
    {x : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) q k}
    {y : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) q l}
    (hxy : x ≍ y) :
    Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K) q h1 x =
      Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K) q h2 y := by
  apply eq_of_heq
  exact (Stacks.Chow.chowGroupCast_heq (C := Stacks.Chow.fieldChowSituation K) q h1 x).trans
    (hxy.trans (Stacks.Chow.chowGroupCast_heq (C := Stacks.Chow.fieldChowSituation K) q h2 y).symm)

theorem heq_of_heq_chowGroupCast_right (K : Type u) [Field K] {X : Scheme.{u}}
    (q : X ⟶ (Stacks.Chow.fieldChowSituation K).S)
    [AlgebraicGeometry.LocallyOfFiniteType q]
    {k l m : ℤ} (h : k = l)
    {x : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) q m}
    {y : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) q k}
    (hxy : x ≍ y) :
    x ≍ Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K) q h y :=
  hxy.trans (Stacks.Chow.chowGroupCast_heq (C := Stacks.Chow.fieldChowSituation K) q h y).symm

theorem heq_of_chowGroupCast_left (K : Type u) [Field K] {X : Scheme.{u}}
    (q : X ⟶ (Stacks.Chow.fieldChowSituation K).S)
    [AlgebraicGeometry.LocallyOfFiniteType q]
    {k l m : ℤ} (h : k = l)
    {x : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) q k}
    {y : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) q m}
    (hxy : x ≍ y) :
    Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K) q h x ≍ y :=
  (Stacks.Chow.chowGroupCast_heq (C := Stacks.Chow.fieldChowSituation K) q h x).trans hxy

theorem monomialCapAux_heq (K : Type u) [Field K] (n r : ℕ)
    (α : Fin r → ℕ) (l : List (Fin r)) {d d' : ℤ} (hd : d = d')
    {x : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) (sX_r K n r) d}
    {x' : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) (sX_r K n r) d'}
    (hx : x ≍ x') :
    monomialCapAux K n r α l d x ≍ monomialCapAux K n r α l d' x' := by
  subst hd
  rw [eq_of_heq hx]

theorem monomialCapAux_heq_of_list_eq (K : Type u) [Field K] (n r : ℕ)
    (α : Fin r → ℕ) {l l' : List (Fin r)} (hl : l = l') (d : ℤ)
    (x : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) (sX_r K n r) d) :
    monomialCapAux K n r α l d x ≍ monomialCapAux K n r α l' d x := by
  cases hl
  exact HEq.rfl

theorem monomialCapAux_heq_of_alpha_eq (K : Type u) [Field K] (n r : ℕ)
    {α α' : Fin r → ℕ} (hα : α = α') (l : List (Fin r)) (d : ℤ)
    (x : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) (sX_r K n r) d) :
    monomialCapAux K n r α l d x ≍ monomialCapAux K n r α' l d x := by
  cases hα
  exact HEq.rfl

theorem bundlePullback_monomialCap_heq (K : Type u) [Field K] (n q : ℕ)
    [AlgebraicGeometry.LocallyOfFiniteType (productProjPr₁ K n (q + 1))]
    [AlgebraicGeometry.Flat (productProjPr₁ K n (q + 1))]
    (hsP : productProjPr₁ K n (q + 1) ≫ sX_r K n (q + 1) = sX_r K n ((q + 1) + 1))
    (hRel : Stacks.AlgebraicGeometry.RelativeDimension (productProjPr₁ K n (q + 1)) n)
    (a : Fin (n + 1)) (β : Fin (q + 1) → Fin (n + 1))
    (x : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K)
      (sX_r K n (q + 1)) (((q + 1) * n : ℕ) : ℤ)) :
    Stacks.Chow.bundlePullback (Stacks.Chow.fieldChowSituation K)
      (sX_r K n (q + 1)) (sX_r K n ((q + 1) + 1)) (productProjPr₁ K n (q + 1))
      hsP n hRel
      ((((q + 1) * n : ℕ) : ℤ) - ∑ j : Fin (q + 1), (((β j : ℕ) : ℤ)))
      (monomialCap K n (q + 1) (fun j => (β j).val) x) ≍
    monomialCapAux K n ((q + 1) + 1)
      (Fin.cons (α := fun _ => ℕ) (a : ℕ) (fun j => (β j).val))
      ((0 :: (List.finRange q).map Fin.succ).map Fin.succ)
      ((((q + 1) * n : ℕ) : ℤ) + (n : ℤ))
      (Stacks.Chow.bundlePullback (Stacks.Chow.fieldChowSituation K)
        (sX_r K n (q + 1)) (sX_r K n ((q + 1) + 1)) (productProjPr₁ K n (q + 1))
        hsP n hRel (((q + 1) * n : ℕ) : ℤ) x) := by
  let L : List (Fin (q + 1)) := 0 :: (List.finRange q).map Fin.succ
  have hstep1 : Stacks.Chow.bundlePullback (Stacks.Chow.fieldChowSituation K)
        (sX_r K n (q + 1)) (sX_r K n ((q + 1) + 1)) (productProjPr₁ K n (q + 1))
        hsP n hRel
        ((((q + 1) * n : ℕ) : ℤ) - ∑ j : Fin (q + 1), (((β j : ℕ) : ℤ)))
        (monomialCap K n (q + 1) (fun j => (β j).val) x) ≍
      Stacks.Chow.bundlePullback (Stacks.Chow.fieldChowSituation K)
        (sX_r K n (q + 1)) (sX_r K n ((q + 1) + 1)) (productProjPr₁ K n (q + 1))
        hsP n hRel
        ((((q + 1) * n : ℕ) : ℤ) -
          (L.map (fun j => ((((fun j => (β j).val) j : ℕ) : ℤ)))).sum)
        (monomialCapAux K n (q + 1) (fun j => (β j).val) L
          (((q + 1) * n : ℕ) : ℤ) x) := by
    rw [monomialCap_succ]
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [Stacks.Chow.bundlePullback_chowGroupCast]
    apply heq_of_chowGroupCast_left
    rfl
  have htail := bundlePullback_monomialCapAux_tail K n (q + 1) hsP hRel (a : ℕ)
    (fun j => (β j).val) L (((q + 1) * n : ℕ) : ℤ) x
  have htail_heq : Stacks.Chow.bundlePullback (Stacks.Chow.fieldChowSituation K)
        (sX_r K n (q + 1)) (sX_r K n ((q + 1) + 1)) (productProjPr₁ K n (q + 1))
        hsP n hRel
        ((((q + 1) * n : ℕ) : ℤ) -
          (L.map (fun j => ((((fun j => (β j).val) j : ℕ) : ℤ)))).sum)
        (monomialCapAux K n (q + 1) (fun j => (β j).val) L
          (((q + 1) * n : ℕ) : ℤ) x) ≍
      monomialCapAux K n ((q + 1) + 1)
        (Fin.cons (α := fun _ => ℕ) (a : ℕ) (fun j => (β j).val))
        (L.map Fin.succ)
        ((((q + 1) * n : ℕ) : ℤ) + (n : ℤ))
        (Stacks.Chow.bundlePullback (Stacks.Chow.fieldChowSituation K)
          (sX_r K n (q + 1)) (sX_r K n ((q + 1) + 1)) (productProjPr₁ K n (q + 1))
          hsP n hRel (((q + 1) * n : ℕ) : ℤ) x) := by
    exact (Stacks.Chow.chowGroupCast_heq (C := Stacks.Chow.fieldChowSituation K)
      (sP := sX_r K n ((q + 1) + 1)) _ _).symm.trans (heq_of_eq htail)
  exact hstep1.trans htail_heq

theorem productProj_bundleTerm_basis (K : Type u) [Field K] (n r : ℕ)
    [AlgebraicGeometry.LocallyOfFiniteType (productProjPr₁ K n r)]
    [AlgebraicGeometry.Flat (productProjPr₁ K n r)]
    (hsP : productProjPr₁ K n r ≫ sX_r K n r = sX_r K n (r + 1))
    (hRel : Stacks.AlgebraicGeometry.RelativeDimension (productProjPr₁ K n r) n)
    (d : ℤ) (a : Fin (n + 1))
    (β : {β : Fin r → Fin (n + 1) //
      ((r * n : ℕ) : ℤ) - ∑ j, ((β j : ℕ) : ℤ) = (d - (n : ℤ)) + ((a : ℕ) : ℤ)}) :
    (Stacks.Chow.bundleTerm (Stacks.Chow.fieldChowSituation K)
        (sX_r K n r) (sX_r K n (r + 1)) (productProjPr₁ K n r) hsP n hRel
        (Stacks.Chow.invCap (Stacks.Chow.fieldChowSituation K) (sX_r K n (r + 1))
          (productProjLine K n (r + 1) 0)) (d - (n : ℤ)) (a : ℕ)
        (Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K) (sX_r K n r) β.2
          (monomialCap K n r (fun j => (β.1 j).val)
            (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
              (sX_r K n r) ((r * n : ℕ) : ℤ))))) ≍
      monomialCap K n (r + 1)
        (fun j => (Fin.cons (α := fun _ => Fin (n + 1)) a β.1 j).val)
        (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
          (sX_r K n (r + 1)) (((r + 1) * n : ℕ) : ℤ)) := by
  cases r with
  | zero =>
      have hδ0 : (d - (n : ℤ)) + ((a : ℕ) : ℤ) = 0 := by
        have hβ := β.2
        simp at hβ
        exact hβ.symm
      have hz0 : Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K)
            (sX_r K n 0) β.2
            (monomialCap K n 0 (fun j => (β.1 j).val)
              (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
                (sX_r K n 0) ((0 * n : ℕ) : ℤ))) =
          Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
            (sX_r K n 0) ((d - (n : ℤ)) + ((a : ℕ) : ℤ)) := by
        rw [monomialCap_zero_apply]
        simp only [AddEquiv.coe_toAddMonoidHom]
        rw [Stacks.Chow.chowGroupCast_chowGroupCast]
        rw [chowGroupCast_fundamentalChowClass]
      have hdim : Stacks.Chow.schemeDeltaDimension (Stacks.Chow.fieldChowSituation K)
            (sX_r K n 0) ≤ (((d - (n : ℤ)) + ((a : ℕ) : ℤ) : ℤ) : EInt) := by
        rw [hδ0]
        have h := productProj_schemeDeltaDimension_le K n 0
        norm_num at h ⊢
        exact h
      have hbp : Stacks.Chow.bundlePullback (Stacks.Chow.fieldChowSituation K)
            (sX_r K n 0) (sX_r K n 1) (productProjPr₁ K n 0) hsP n hRel
            ((d - (n : ℤ)) + ((a : ℕ) : ℤ))
            (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
              (sX_r K n 0) ((d - (n : ℤ)) + ((a : ℕ) : ℤ))) =
          Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
            (sX_r K n 1) (((d - (n : ℤ)) + ((a : ℕ) : ℤ)) + (n : ℤ)) := by
        change Stacks.Chow.flatPullbackChowOfRelativeDimension
            (Stacks.Chow.fieldChowSituation K) (sX_r K n 1) (sX_r K n 0)
            (productProjPr₁ K n 0) hsP n hRel ((d - (n : ℤ)) + ((a : ℕ) : ℤ))
            (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
              (sX_r K n 0) ((d - (n : ℤ)) + ((a : ℕ) : ℤ))) =
          Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
            (sX_r K n 1) (((d - (n : ℤ)) + ((a : ℕ) : ℤ)) + (n : ℤ))
        exact Stacks.Chow.flatPullbackChowOfRelativeDimension_fundamentalChowClass
          (C := Stacks.Chow.fieldChowSituation K) (sX' := sX_r K n 1)
          (sX := sX_r K n 0) (f := productProjPr₁ K n 0)
          (hbase := hsP) (r := n) (hf := hRel)
          (k := (d - (n : ℤ)) + ((a : ℕ) : ℤ)) hdim
      dsimp only [Stacks.Chow.bundleTerm, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      rw [hz0, hbp]
      -- RHS reduce monomialCap 1
      rw [monomialCap_succ]
      simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      apply heq_of_heq_chowGroupCast_right
      rw [monomialCapAux_cons]
      simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      apply heq_of_heq_chowGroupCast_right
      have hlist : List.map Fin.succ (List.finRange 0) = ([] : List (Fin 1)) := by
        rw [List.finRange_zero]
        rfl
      have hnil : monomialCapAux K n 1 (fun j : Fin 1 => (Fin.cons (α := fun _ => Fin (n + 1)) a β.1 j).val)
          (List.map Fin.succ (List.finRange 0)) (((0 + 1) * n : ℕ) : ℤ)
          (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
            (sX_r K n 1) (((0 + 1) * n : ℕ) : ℤ)) ≍
          Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
            (sX_r K n 1) (((0 + 1) * n : ℕ) : ℤ) := by
        refine (monomialCapAux_heq_of_list_eq K n 1
          (fun j : Fin 1 => (Fin.cons (α := fun _ => Fin (n + 1)) a β.1 j).val) hlist
          (((0 + 1) * n : ℕ) : ℤ)
          (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
            (sX_r K n 1) (((0 + 1) * n : ℕ) : ℤ))).trans ?_
        rw [monomialCapAux_nil]
        simp only [AddEquiv.coe_toAddMonoidHom]
        exact Stacks.Chow.chowGroupCast_heq
          (C := Stacks.Chow.fieldChowSituation K) (sP := sX_r K n 1) _ _
      have hfundP : Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
            (sX_r K n 1) ((d - (n : ℤ)) + ((a : ℕ) : ℤ) + (n : ℤ)) ≍
          Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
            (sX_r K n 1) (((0 + 1) * n : ℕ) : ℤ) := by
        have hdeg : (((0 + 1) * n : ℕ) : ℤ) =
            (d - (n : ℤ)) + ((a : ℕ) : ℤ) + (n : ℤ) := by
          rw [hδ0]
          push_cast
          ring
        rw [← chowGroupCast_fundamentalChowClass
          (C := Stacks.Chow.fieldChowSituation K) (sT := sX_r K n 1) hdeg]
        exact Stacks.Chow.chowGroupCast_heq
          (C := Stacks.Chow.fieldChowSituation K) (sP := sX_r K n 1) hdeg _
      refine Stacks.Chow.GenuineChern.capPow_heq
        (C := Stacks.Chow.fieldChowSituation K) (sP := sX_r K n 1)
        (O := Stacks.Chow.invCap (Stacks.Chow.fieldChowSituation K)
          (sX_r K n 1) (productProjLine K n 1 0))
        (h := by ring) (h' := by ring) (hs := by simp) (ha := ?_) (hm := ?_) ?_
      · simp [hδ0]
      · simp [hδ0]
        omega
      · exact hfundP.trans hnil.symm
  | succ q =>
      dsimp only [Stacks.Chow.bundleTerm, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      rw [Stacks.Chow.bundlePullback_chowGroupCast]
      rw [Stacks.Chow.capPow_cast]
      let L : List (Fin (q + 1)) := 0 :: (List.finRange q).map Fin.succ
      let βval : Fin (q + 1) → ℕ := fun j => (β.1 j).val
      let dU : ℤ := (((q + 1) * n : ℕ) : ℤ)
      let dP : ℤ := ((((q + 1) + 1) * n : ℕ) : ℤ)
      let αfun : Fin ((q + 1) + 1) → ℕ := fun j =>
        (Fin.cons (α := fun _ => Fin (n + 1)) a β.1 j).val
      have hL : L = List.finRange (q + 1) := (List.finRange_succ (n := q)).symm
      have hsumL : (L.map (fun j : Fin (q + 1) => ((βval j : ℕ) : ℤ))).sum =
          ∑ j : Fin (q + 1), ((βval j : ℕ) : ℤ) := by
        rw [hL, ← Fin.sum_univ_def]
      have hβ2 : dU - ∑ j : Fin (q + 1), ((βval j : ℕ) : ℤ) =
          (d - (n : ℤ)) + ((a : ℕ) : ℤ) := by
        simpa only [dU, βval] using β.2
      have htailSum : ((L.map Fin.succ).map (fun j : Fin ((q + 1) + 1) =>
            (((Fin.cons (α := fun _ => ℕ) (a : ℕ) βval) j : ℕ) : ℤ))).sum =
          ∑ j : Fin (q + 1), ((βval j : ℕ) : ℤ) := by
        rw [tailSum_map_succ (q + 1) (a : ℕ) βval L, hsumL]
      have hαfun : αfun = Fin.cons (α := fun _ => ℕ) (a : ℕ) βval := by
        funext j
        refine Fin.cases ?_ ?_ j
        · rfl
        · intro i
          rfl
      have hsumAlpha : ((L.map Fin.succ).map (fun j : Fin ((q + 1) + 1) =>
            ((αfun j : ℕ) : ℤ))).sum =
          ∑ j : Fin (q + 1), ((βval j : ℕ) : ℤ) := by
        rw [hαfun]
        exact htailSum
      have harg := bundlePullback_monomialCap_heq K n q hsP hRel a β.1
        (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
          (sX_r K n (q + 1)) dU)
      refine (Stacks.Chow.GenuineChern.capPow_heq
        (C := Stacks.Chow.fieldChowSituation K)
        (sP := sX_r K n ((q + 1) + 1))
        (O := Stacks.Chow.invCap (Stacks.Chow.fieldChowSituation K)
          (sX_r K n ((q + 1) + 1)) (productProjLine K n ((q + 1) + 1) 0))
        (h := by
          calc
            (dU - ∑ j : Fin (q + 1), ((βval j : ℕ) : ℤ)) + (n : ℤ) =
                (d - (n : ℤ) + ((a : ℕ) : ℤ)) + (n : ℤ) := by rw [hβ2]
            _ = ((d - (n : ℤ)) + (n : ℤ)) + ((a : ℕ) : ℤ) := by ring)
        (h' := by
          rw [htailSum]
          calc
            (dU + (n : ℤ) - ∑ j : Fin (q + 1), ((βval j : ℕ) : ℤ)) =
                (dU - ∑ j : Fin (q + 1), ((βval j : ℕ) : ℤ)) + (n : ℤ) := by ring
            _ = (d - (n : ℤ) + ((a : ℕ) : ℤ)) + (n : ℤ) := by rw [hβ2]
            _ = ((d - (n : ℤ)) + (n : ℤ)) + ((a : ℕ) : ℤ) := by ring)
        (hs := rfl)
        (ha := by
          rw [htailSum]
          ring)
        (hm := rfl) harg).trans ?_
      have hdimU : Stacks.Chow.schemeDeltaDimension (Stacks.Chow.fieldChowSituation K)
          (sX_r K n (q + 1)) ≤ (dU : EInt) := by
        have h := productProj_schemeDeltaDimension_le K n (q + 1)
        change Stacks.Chow.schemeDeltaDimension (Stacks.Chow.fieldChowSituation K)
          (sX_r K n (q + 1)) ≤ (((q + 1) * n : ℕ) : EInt)
        exact h
      have hbpU : Stacks.Chow.bundlePullback (Stacks.Chow.fieldChowSituation K)
            (sX_r K n (q + 1)) (sX_r K n ((q + 1) + 1))
            (productProjPr₁ K n (q + 1)) hsP n hRel dU
            (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
              (sX_r K n (q + 1)) dU) =
          Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
            (sX_r K n ((q + 1) + 1)) (dU + (n : ℤ)) := by
        change Stacks.Chow.flatPullbackChowOfRelativeDimension
            (Stacks.Chow.fieldChowSituation K) (sX_r K n ((q + 1) + 1))
            (sX_r K n (q + 1)) (productProjPr₁ K n (q + 1)) hsP n hRel dU
            (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
              (sX_r K n (q + 1)) dU) = _
        exact Stacks.Chow.flatPullbackChowOfRelativeDimension_fundamentalChowClass
          (C := Stacks.Chow.fieldChowSituation K) (sX' := sX_r K n ((q + 1) + 1))
          (sX := sX_r K n (q + 1)) (f := productProjPr₁ K n (q + 1))
          (hbase := hsP) (r := n) (hf := hRel) (k := dU) hdimU
      have hdegP : dP = dU + (n : ℤ) := by
        dsimp only [dP, dU]
        push_cast
        ring
      have hfund_heq : Stacks.Chow.fundamentalChowClass
            (Stacks.Chow.fieldChowSituation K) (sX_r K n ((q + 1) + 1))
            (dU + (n : ℤ)) ≍
          Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
            (sX_r K n ((q + 1) + 1)) dP := by
        rw [← chowGroupCast_fundamentalChowClass
          (C := Stacks.Chow.fieldChowSituation K)
          (sT := sX_r K n ((q + 1) + 1)) hdegP]
        exact Stacks.Chow.chowGroupCast_heq
          (C := Stacks.Chow.fieldChowSituation K)
          (sP := sX_r K n ((q + 1) + 1)) hdegP _
      have hbpU_heq : Stacks.Chow.bundlePullback
            (Stacks.Chow.fieldChowSituation K)
            (sX_r K n (q + 1)) (sX_r K n ((q + 1) + 1))
            (productProjPr₁ K n (q + 1)) hsP n hRel dU
            (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
              (sX_r K n (q + 1)) dU) ≍
          Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
            (sX_r K n ((q + 1) + 1)) dP := by
        rw [hbpU]
        exact hfund_heq
      have hα_heq : monomialCapAux K n ((q + 1) + 1)
            (Fin.cons (α := fun _ => ℕ) (a : ℕ) βval) (L.map Fin.succ)
            (dU + (n : ℤ))
            (Stacks.Chow.bundlePullback (Stacks.Chow.fieldChowSituation K)
              (sX_r K n (q + 1)) (sX_r K n ((q + 1) + 1))
              (productProjPr₁ K n (q + 1)) hsP n hRel dU
              (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
                (sX_r K n (q + 1)) dU)) ≍
          monomialCapAux K n ((q + 1) + 1) αfun (L.map Fin.succ) dP
            (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
              (sX_r K n ((q + 1) + 1)) dP) := by
        exact (monomialCapAux_heq_of_alpha_eq K n ((q + 1) + 1) hαfun.symm
          (L.map Fin.succ) (dU + (n : ℤ))
          (Stacks.Chow.bundlePullback (Stacks.Chow.fieldChowSituation K)
            (sX_r K n (q + 1)) (sX_r K n ((q + 1) + 1))
            (productProjPr₁ K n (q + 1)) hsP n hRel dU
            (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
              (sX_r K n (q + 1)) dU))).trans
          (monomialCapAux_heq K n ((q + 1) + 1) αfun (L.map Fin.succ)
            hdegP.symm hbpU_heq)
      have hB : monomialCap K n ((q + 1) + 1) αfun
          (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
            (sX_r K n ((q + 1) + 1)) dP) ≍
          Stacks.Chow.capPow (Stacks.Chow.fieldChowSituation K)
            (sX_r K n ((q + 1) + 1))
            (Stacks.Chow.invCap (Stacks.Chow.fieldChowSituation K)
              (sX_r K n ((q + 1) + 1))
              (productProjLine K n ((q + 1) + 1) 0))
            (a : ℕ)
            (dP - ((L.map Fin.succ).map (fun j : Fin ((q + 1) + 1) =>
              ((αfun j : ℕ) : ℤ))).sum)
            (dP - ((L.map Fin.succ).map (fun j : Fin ((q + 1) + 1) =>
              ((αfun j : ℕ) : ℤ))).sum - (a : ℕ))
            (by ring)
            (monomialCapAux K n ((q + 1) + 1) αfun (L.map Fin.succ) dP
              (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
                (sX_r K n ((q + 1) + 1)) dP)) := by
        rw [monomialCap_succ]
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
        apply heq_of_chowGroupCast_left
        have hL2 : 0 :: (List.finRange (q + 1)).map Fin.succ =
            0 :: L.map Fin.succ := by
          rw [← hL]
        refine (monomialCapAux_heq_of_list_eq K n ((q + 1) + 1) αfun hL2 dP _).trans ?_
        rw [monomialCapAux_cons]
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
        apply heq_of_chowGroupCast_left
        rfl
      refine HEq.trans ?_ hB.symm
      refine Stacks.Chow.GenuineChern.capPow_heq
        (C := Stacks.Chow.fieldChowSituation K)
        (sP := sX_r K n ((q + 1) + 1))
        (O := Stacks.Chow.invCap (Stacks.Chow.fieldChowSituation K)
          (sX_r K n ((q + 1) + 1)) (productProjLine K n ((q + 1) + 1) 0))
        (h := by
          rw [htailSum]
          calc
            (dU + (n : ℤ) - ∑ j : Fin (q + 1), ((βval j : ℕ) : ℤ)) =
                (dU - ∑ j : Fin (q + 1), ((βval j : ℕ) : ℤ)) + (n : ℤ) := by ring
            _ = (d - (n : ℤ) + ((a : ℕ) : ℤ)) + (n : ℤ) := by rw [hβ2]
            _ = ((d - (n : ℤ)) + (n : ℤ)) + ((a : ℕ) : ℤ) := by ring)
        (h' := by ring)
        (hs := rfl)
        (ha := by
          rw [htailSum, hsumAlpha, hdegP])
        (hm := by
          rw [hsumAlpha]
          calc
            (d - (n : ℤ)) + (n : ℤ) =
                (d - (n : ℤ) + ((a : ℕ) : ℤ)) + (n : ℤ) - ((a : ℕ) : ℤ) := by ring
            _ = (dU - ∑ j : Fin (q + 1), ((βval j : ℕ) : ℤ)) + (n : ℤ) -
                ((a : ℕ) : ℤ) := by rw [← hβ2]
            _ = (dU + (n : ℤ)) - ∑ j : Fin (q + 1), ((βval j : ℕ) : ℤ) -
                ((a : ℕ) : ℤ) := by ring
            _ = dP - ∑ j : Fin (q + 1), ((βval j : ℕ) : ℤ) - ((a : ℕ) : ℤ) := by
                rw [← hdegP])
        hα_heq

theorem productProj_chowBasis_bijective (K : Type u) [Field K] (n r : ℕ) (d : ℤ) :
    let I := {α : Fin r → Fin (n + 1) //
      ((r * n : ℕ) : ℤ) - ∑ j, ((α j : ℕ) : ℤ) = d}
    Function.Bijective
      (Finsupp.linearCombination ℤ (fun α : I =>
        Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K) (sX_r K n r) α.2
          (monomialCap K n r (fun j => (α.1 j).val)
            (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K) (sX_r K n r)
              ((r * n : ℕ) : ℤ))))) := by
  induction r generalizing d with
  | zero =>
      dsimp only
      exact productProj_chowBasis_zero K n d
  | succ r ih =>
      dsimp only
      let A := MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 1))) K
      have hP : Stacks.Chow.IsProjectiveTower n (P_std K n).hom
          (AlgebraicGeometry.Proj.twistingSheaf A 1) :=
        isProjectiveTower_projMvPolynomial K n
      have hTower : Stacks.Chow.IsProjectiveTower n (productProjPr₁ K n r)
          (productProjLine K n (r + 1) 0) :=
        hP.of_isPullback (productProjPr_isPullback K n r)
          (productProjLineZeroTowerIso K n r)
      obtain ⟨hLft, hFlat, hRel⟩ :=
        Stacks.WeilDeRham.locallyOfFiniteType_flat_relativeDimension_of_isProjectiveTower hTower
      haveI : AlgebraicGeometry.LocallyOfFiniteType (productProjPr₁ K n r) := hLft
      haveI : AlgebraicGeometry.Flat (productProjPr₁ K n r) := hFlat
      haveI : AlgebraicGeometry.IsProper (productProjPr₁ K n r) := hTower.isProper
      have hsP : productProjPr₁ K n r ≫ sX_r K n r = sX_r K n (r + 1) :=
        productProjPr₁_comp_sX K n r
      have hbij : Function.Bijective
          (Stacks.Chow.bundleMap (Stacks.Chow.fieldChowSituation K)
            (sX_r K n r) (sX_r K n (r + 1)) (productProjPr₁ K n r) hsP n hRel
            (Stacks.Chow.invCap (Stacks.Chow.fieldChowSituation K) (sX_r K n (r + 1))
              (productProjLine K n (r + 1) 0)) (d - (n : ℤ))) :=
        ⟨Stacks.Chow.IsLocallyProjectiveTower.bundleMap_injective
            (Stacks.Chow.fieldChowSituation K) hTower.isLocallyProjectiveTower
            (sX_r K n r) (sX_r K n (r + 1)) hsP hRel (d - (n : ℤ)),
          Stacks.Chow.IsProjectiveTower.bundleMap_surjective
            (Stacks.Chow.fieldChowSituation K)
            (Stacks.Chow.affineBundleSurjectivity (Stacks.Chow.fieldChowSituation K))
            hTower (sX_r K n r) (sX_r K n (r + 1)) hsP hRel (d - (n : ℤ))⟩
      let Ir : ℤ → Type := fun δ =>
        {β : Fin r → Fin (n + 1) // ((r * n : ℕ) : ℤ) - ∑ j, ((β j : ℕ) : ℤ) = δ}
      let Is : Type :=
        {α : Fin (r + 1) → Fin (n + 1) //
          (((r + 1) * n : ℕ) : ℤ) - ∑ j, ((α j : ℕ) : ℤ) = d}
      let vr : (δ : ℤ) → Ir δ →
          Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) (sX_r K n r) δ :=
        fun δ β => Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K) (sX_r K n r) β.2
          (monomialCap K n r (fun j => (β.1 j).val)
            (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
              (sX_r K n r) ((r * n : ℕ) : ℤ)))
      let vs : Is → Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K)
          (sX_r K n (r + 1)) d :=
        fun α => Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K)
          (sX_r K n (r + 1)) α.2
          (monomialCap K n (r + 1) (fun j => (α.1 j).val)
            (Stacks.Chow.fundamentalChowClass (Stacks.Chow.fieldChowSituation K)
              (sX_r K n (r + 1)) (((r + 1) * n : ℕ) : ℤ)))
      change Function.Bijective (Finsupp.linearCombination ℤ vs)
      let e : (Σ a : Fin (n + 1), Ir ((d - (n : ℤ)) + ((a : ℕ) : ℤ))) ≃ Is :=
        { toFun := fun x => ⟨Fin.cons x.1 x.2.1, by
              have hx := x.2.2
              rw [Fin.sum_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ]
              have hcast : (((r + 1) * n : ℕ) : ℤ) =
                  ((r * n : ℕ) : ℤ) + (n : ℤ) := by
                push_cast
                ring
              rw [hcast]
              linarith⟩
          invFun := fun α => ⟨α.1 0, ⟨fun j => α.1 j.succ, by
              have hα := α.2
              rw [Fin.sum_univ_succ] at hα
              have hcast : (((r + 1) * n : ℕ) : ℤ) =
                  ((r * n : ℕ) : ℤ) + (n : ℤ) := by
                push_cast
                ring
              linarith⟩⟩
          left_inv := by
            rintro ⟨a, β⟩
            apply Sigma.ext rfl
            apply heq_of_eq
            apply Subtype.ext
            funext j
            rfl
          right_inv := fun α => by
            apply Subtype.ext
            exact Fin.cons_self_tail (q := α.1) }
      let hidx : ∀ δ : ℤ, (Ir δ →₀ ℤ) ≃+
          Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) (sX_r K n r) δ :=
        fun δ => AddEquiv.ofBijective (Finsupp.linearCombination ℤ (vr δ)) (ih δ)
      have hidx_apply : ∀ (δ : ℤ) (β : Ir δ) (c : ℤ),
          hidx δ (Finsupp.single β c) = c • vr δ β := by
        intro δ β c
        change Finsupp.linearCombination ℤ (vr δ) (Finsupp.single β c) = c • vr δ β
        rw [Finsupp.linearCombination_single]
      let Ψ : (Is →₀ ℤ) ≃+
          (∀ a : Fin (n + 1),
            Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) (sX_r K n r)
              ((d - (n : ℤ)) + ((a : ℕ) : ℤ))) :=
        ((Finsupp.domCongr e.symm).trans
            Finsupp.sigmaFinsuppAddEquivPiFinsupp).trans
          (AddEquiv.piCongrRight fun a => hidx ((d - (n : ℤ)) + ((a : ℕ) : ℤ)))
      let BM : (∀ a : Fin (n + 1),
            Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) (sX_r K n r)
              ((d - (n : ℤ)) + ((a : ℕ) : ℤ))) →+
          Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) (sX_r K n (r + 1)) d :=
        (Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K)
            (sX_r K n (r + 1)) (by ring : (d - (n : ℤ)) + (n : ℤ) = d)).toAddMonoidHom.comp
          (Stacks.Chow.bundleMap (Stacks.Chow.fieldChowSituation K)
            (sX_r K n r) (sX_r K n (r + 1)) (productProjPr₁ K n r) hsP n hRel
            (Stacks.Chow.invCap (Stacks.Chow.fieldChowSituation K) (sX_r K n (r + 1))
              (productProjLine K n (r + 1) 0)) (d - (n : ℤ)))
      let FK : (Is →₀ ℤ) →+
          Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) (sX_r K n (r + 1)) d :=
        (Finsupp.linearCombination ℤ vs).toAddMonoidHom
      have hbasis : ∀ (a : Fin (n + 1))
          (β : Ir ((d - (n : ℤ)) + ((a : ℕ) : ℤ))),
          (Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K)
              (sX_r K n (r + 1)) (by ring : (d - (n : ℤ)) + (n : ℤ) = d))
            (Stacks.Chow.bundleTerm (Stacks.Chow.fieldChowSituation K)
              (sX_r K n r) (sX_r K n (r + 1)) (productProjPr₁ K n r) hsP n hRel
              (Stacks.Chow.invCap (Stacks.Chow.fieldChowSituation K) (sX_r K n (r + 1))
                (productProjLine K n (r + 1) 0)) (d - (n : ℤ)) (a : ℕ)
              (vr ((d - (n : ℤ)) + ((a : ℕ) : ℤ)) β)) =
          vs (e ⟨a, β⟩) := by
        intro a β
        refine chowGroupCast_eq_of_heq K (sX_r K n (r + 1)) ?_
        exact productProj_bundleTerm_basis K n r hsP hRel d a β
      have hΨ_apply : ∀ (a : Fin (n + 1))
          (β : Ir ((d - (n : ℤ)) + ((a : ℕ) : ℤ))) (c : ℤ),
          Ψ (Finsupp.single (e ⟨a, β⟩) c) =
            Pi.single a (c • vr ((d - (n : ℤ)) + ((a : ℕ) : ℤ)) β) := by
        intro a β c
        funext a'
        have hdom : (Finsupp.domCongr e.symm) (Finsupp.single (e ⟨a, β⟩) c) =
            Finsupp.single (⟨a, β⟩ : Σ a : Fin (n + 1),
              Ir ((d - (n : ℤ)) + ((a : ℕ) : ℤ))) c := by
          rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_single, e.symm_apply_apply]
        by_cases h : a' = a
        · subst a'
          have hsig : Finsupp.sigmaFinsuppAddEquivPiFinsupp
              (Finsupp.single (⟨a, β⟩ : Σ a : Fin (n + 1),
                Ir ((d - (n : ℤ)) + ((a : ℕ) : ℤ))) c) a = Finsupp.single β c := by
            ext i
            simp [Finsupp.sigmaFinsuppAddEquivPiFinsupp_apply, Finsupp.single_apply]
          rw [show Ψ (Finsupp.single (e ⟨a, β⟩) c) a =
              hidx ((d - (n : ℤ)) + ((a : ℕ) : ℤ))
                (Finsupp.sigmaFinsuppAddEquivPiFinsupp
                  ((Finsupp.domCongr e.symm) (Finsupp.single (e ⟨a, β⟩) c)) a) from rfl]
          rw [hdom, hsig, hidx_apply]
          simp [Pi.single_apply]
        · have hzero : Finsupp.sigmaFinsuppAddEquivPiFinsupp
              (Finsupp.single (⟨a, β⟩ : Σ a : Fin (n + 1),
                Ir ((d - (n : ℤ)) + ((a : ℕ) : ℤ))) c) a' = 0 := by
            ext i
            simp [Finsupp.sigmaFinsuppAddEquivPiFinsupp_apply, h]
          rw [show Ψ (Finsupp.single (e ⟨a, β⟩) c) a' =
              hidx ((d - (n : ℤ)) + ((a' : ℕ) : ℤ))
                (Finsupp.sigmaFinsuppAddEquivPiFinsupp
                  ((Finsupp.domCongr e.symm) (Finsupp.single (e ⟨a, β⟩) c)) a') from rfl]
          rw [hdom, hzero, map_zero]
          simp [Pi.single_apply, h]
      have hBM_single : ∀ (a : Fin (n + 1))
          (y : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) (sX_r K n r)
            ((d - (n : ℤ)) + ((a : ℕ) : ℤ))),
          BM (Pi.single a y) =
            (Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K)
              (sX_r K n (r + 1)) (by ring : (d - (n : ℤ)) + (n : ℤ) = d))
              (Stacks.Chow.bundleTerm (Stacks.Chow.fieldChowSituation K)
                (sX_r K n r) (sX_r K n (r + 1)) (productProjPr₁ K n r) hsP n hRel
                (Stacks.Chow.invCap (Stacks.Chow.fieldChowSituation K) (sX_r K n (r + 1))
                  (productProjLine K n (r + 1) 0)) (d - (n : ℤ)) (a : ℕ) y) := by
        intro a y
        dsimp only [BM]
        rw [AddMonoidHom.comp_apply]
        have hinner : (Stacks.Chow.bundleMap (Stacks.Chow.fieldChowSituation K)
            (sX_r K n r) (sX_r K n (r + 1)) (productProjPr₁ K n r) hsP n hRel
            (Stacks.Chow.invCap (Stacks.Chow.fieldChowSituation K) (sX_r K n (r + 1))
              (productProjLine K n (r + 1) 0)) (d - (n : ℤ))) (Pi.single a y) =
            Stacks.Chow.bundleTerm (Stacks.Chow.fieldChowSituation K)
              (sX_r K n r) (sX_r K n (r + 1)) (productProjPr₁ K n r) hsP n hRel
              (Stacks.Chow.invCap (Stacks.Chow.fieldChowSituation K) (sX_r K n (r + 1))
                (productProjLine K n (r + 1) 0)) (d - (n : ℤ)) (a : ℕ) y := by
          unfold Stacks.Chow.bundleMap
          rw [AddMonoidHom.finsetSum_apply]
          simp only [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply]
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hb
            simp [Pi.single_apply, hb]
          · intro ha
            exact absurd (Finset.mem_univ a) ha
        rw [hinner]
        rfl
      have hcomm : FK = BM.comp Ψ.toAddMonoidHom := by
        apply Finsupp.addHom_ext'
        intro α
        apply AddMonoidHom.ext
        intro c
        cases hx : e.symm α with
        | mk a β =>
          have hα : e (⟨a, β⟩ : Σ a : Fin (n + 1),
              Ir ((d - (n : ℤ)) + ((a : ℕ) : ℤ))) = α := by
            rw [← hx]
            exact e.apply_symm_apply α
          rw [← hα]
          calc
            FK (Finsupp.single (e ⟨a, β⟩) c)
                = c • vs (e ⟨a, β⟩) := by
              change Finsupp.linearCombination ℤ vs (Finsupp.single (e ⟨a, β⟩) c) = _
              rw [Finsupp.linearCombination_single]
            _ = BM (Ψ (Finsupp.single (e ⟨a, β⟩) c)) := by
              rw [hΨ_apply, hBM_single]
              rw [map_zsmul]
              rw [map_zsmul]
              rw [hbasis a β]
      change Function.Bijective FK
      rw [hcomm]
      have hBM : Function.Bijective BM := by
        have hcastbij : Function.Bijective
            (Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K)
              (sX_r K n (r + 1)) (by ring : (d - (n : ℤ)) + (n : ℤ) = d)) :=
          (Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K)
            (sX_r K n (r + 1)) (by ring : (d - (n : ℤ)) + (n : ℤ) = d)).bijective
        have hcomp := hcastbij.comp hbij
        change Function.Bijective (fun x =>
          Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K)
            (sX_r K n (r + 1)) (by ring : (d - (n : ℤ)) + (n : ℤ) = d)
            ((Stacks.Chow.bundleMap (Stacks.Chow.fieldChowSituation K)
              (sX_r K n r) (sX_r K n (r + 1)) (productProjPr₁ K n r) hsP n hRel
              (Stacks.Chow.invCap (Stacks.Chow.fieldChowSituation K) (sX_r K n (r + 1))
                (productProjLine K n (r + 1) 0)) (d - (n : ℤ))) x))
        exact hcomp
      exact hBM.comp ⟨Ψ.injective, Ψ.surjective⟩

end HodgeAtoms.Stack
