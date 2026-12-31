module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import HodgeAtoms.Nodes.def.integral_line_first_chern_class
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.master_infinity_restriction_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.projective_integral_line_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.hyperplane_ideal_linearization_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_pullback_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_line_singular_pullback_of_fiberwise
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action
import HodgeAtoms.Nodes.«def».analytic_line_linearization.lift_nonempty
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.action_squares
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import Hironaka.Scheme.Smooth.ExceptionalBaseChange

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

set_option quotPrecheck false in
local notation "W[" X "," I "]" => masterBlowup X I

open scoped Bundle

local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "pull₂(" f ")" =>
  TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
    (TopCat.ofHom (Point.continuousMap f)) 2

private theorem integralLinePullbackClass {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) (L : Z → Type) [∀ z, AddCommGroup (L z)] [∀ z, Module ℂ (L z)]
    [∀ z, TopologicalSpace (L z)] [TopologicalSpace (Bundle.TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] :
    TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
      (TopCat.ofHom f) 2 (integralLineFirstChernClass Z ℂ L (Module.finrank_self ℂ)) =
      integralLineFirstChernClass Y ℂ ((⇑f) *ᵖ L) (Module.finrank_self ℂ) := by
  let (z : Z) : Module ℝ (L z) := Module.restrictScalars ℝ ℂ (L z)
  have tower (z : Z) : IsScalarTower ℝ ℂ (L z) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  rw [integralLineFirstChernClass_eq Z ℂ L,
    ← TauCeti.firstChernClass_eq_lineFirstChernClass (Module.finrank_self ℂ)]
  exact integralLineFirstChernClass_singularMap_pullback_of_fiberwise
    (g := f) (E := L) (E' := (⇑f) *ᵖ L)
    (e := fun _ => ContinuousLinearEquiv.refl ℂ _) continuous_id

private theorem infinityIdealLinearization :
    ∃ hInf : (scalingActionEndpoint (B := Base) 1).left.ker.IsEffectiveCartier,
      Nonempty (@CoherentLinearizationGeneral Base (Grp.X Ttor) inferInstance (Pline).left
        (Pline).hom (projectiveLineChartAction (k := ℂ) (index := Fin 1))
        hInf.toInvertibleSheaf.obj) := by
  let i := scalingActionEndpoint (B := Base) 1
  have hi : i.left ≫ (Pline).hom = 𝟙 Base := Over.w i
  have hsm : SmoothOfRelativeDimension 1 (Pline).hom := projective_space_smooth_relative_dimension 1
  have hproj : IsProjective (Pline).hom :=
    ⟨⟨{ ambientDimension := 1, immersion := 𝟙 (Pline).left, immersion_toBase := Category.id_comp _ }⟩⟩
  have hclosed : IsClosedImmersion i.left := Scheme.Hom.isClosedImmersion_of_comp_eq_id _ hi
  have htop : SmoothOfRelativeDimension 1 ((⊤ : (Pline).left.Opens).ι ≫ (Pline).hom) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) ((⊤ : (Pline).left.Opens).ι ≫ (Pline).hom))
  have hInf := Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id _ hi ⊤ (Set.subset_univ _)
  let : ModObj (Grp.X Ttor) (𝟙_ (Over Base)) := ModObj.trivialAction _ _
  let : ModObj (Grp.X Ttor) Pline := projectiveLineChartAction (k := ℂ) (index := Fin 1)
  have heq : IsModHom (Grp.X Ttor) i := by
    constructor
    change snd (Grp.X Ttor) (𝟙_ (Over Base)) ≫ i = (Grp.X Ttor ◁ i) ≫
      (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul
    rw [projectiveLineChartAction_smul]
    exact (scalingActionEndpoint_fixed (k := ℂ) (index := Fin 1) 1).symm
  have hflat : Flat (Grp.X Ttor).hom := AlgebraicGeometry.flat_of_field _
  have hnoeth : IsLocallyNoetherian (Pline).left := LocallyOfFiniteType.isLocallyNoetherian (Pline).hom
  obtain ⟨hq, ha, _⟩ := equivariantActionSquares (G := Grp.X Ttor) i
  refine ⟨hInf, @invariantCartierIdealLinearization Base (Pline).left (Grp.X Ttor)
    inferInstance hflat hnoeth (Pline).hom
    (projectiveLineChartAction (k := ℂ) (index := Fin 1)) i.left.ker hInf ?_⟩
  exact (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i.left ha).symm.trans
    (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i.left hq)

/-- Ordinary integral generation on the master blowup: every integral degree-two singular
cohomology class of the complex points of the master blowup, with coefficients in `ℤ`, lies in
the subgroup generated by the integral first Chern classes of the complex line bundles on the
complex points that admit a continuous fibrewise complex-linear `ℂˣ`-action. -/
@[blueprint "master_numerical_pairing_kernel.kernel_torsion_evaluation_ordinary_generation"]
theorem masterNumericalPairingKernel_kernelTorsionEvaluation_ordinaryGeneration
    (X : Over Base) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := W[X,I]
    letI : ModObj (Grp.X Ttor) W := g.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W) := complexPoint_continuousSMul W
    ∀ x : (TopCat.of (ComplexPoint W)).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2,
      x ∈ AddSubgroup.closure
        { c : (TopCat.of (ComplexPoint W)).singularCohomology
            (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 |
          ∃ (L : ComplexPoint W → Type)
            (_ : ∀ y, AddCommGroup (L y)) (_ : ∀ y, Module ℂ (L y))
            (_ : ∀ y, TopologicalSpace (L y)) (_ : TopologicalSpace (Bundle.TotalSpace ℂ L))
            (_ : FiberBundle ℂ L) (_ : VectorBundle ℂ ℂ L)
            (ρ : ∀ (t : ℂˣ) (y : ComplexPoint W), L y →L[ℂ] L (t • y))
            (hρ_one : ∀ (y : ComplexPoint W) (v : L y),
              (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : Bundle.TotalSpace ℂ L) = ⟨y, v⟩)
            (hρ_mul : ∀ (s t : ℂˣ) (y : ComplexPoint W) (v : L y),
              (⟨(s * t) • y, ρ (s * t) y v⟩ : Bundle.TotalSpace ℂ L) =
                ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
            (hρ_cont : Continuous (fun p : ℂˣ × Bundle.TotalSpace ℂ L =>
              (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : Bundle.TotalSpace ℂ L))),
            c = integralLineFirstChernClass (ComplexPoint W) ℂ L (Module.finrank_self ℂ) } := by
  intro W x
  let : ModObj (Grp.X Ttor) W := g.action
  let : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  let : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W) := complexPoint_continuousSMul W
  generalize hK : AddSubgroup.closure (G := ↑((TopCat.of (ComplexPoint W)).singularCohomology
    (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2)) _ = K
  -- An equivariant pullback contributes a generator, with integral coefficients.
  have gen {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
      (f : C(ComplexPoint W, Z)) (hf : ∀ (t : ℂˣ) y, f (t • y) = t • f y)
      (L : Z → Type) [∀ z, AddCommGroup (L z)] [∀ z, Module ℂ (L z)]
      [∀ z, TopologicalSpace (L z)] [TopologicalSpace (Bundle.TotalSpace ℂ L)]
      [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
      (ρ : ∀ (t : ℂˣ) (z : Z), L z →L[ℂ] L (t • z))
      (hone : ∀ z (v : L z), (⟨(1 : ℂˣ) • z, ρ 1 z v⟩ : Bundle.TotalSpace ℂ L) = ⟨z, v⟩)
      (hmul : ∀ (s t : ℂˣ) z (v : L z),
        (⟨(s * t) • z, ρ (s * t) z v⟩ : Bundle.TotalSpace ℂ L) =
          ⟨s • t • z, ρ s (t • z) (ρ t z v)⟩)
      (hcont : Continuous (fun p : ℂˣ × Bundle.TotalSpace ℂ L =>
        (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : Bundle.TotalSpace ℂ L))) :
      TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (TopCat.ofHom f) 2 (integralLineFirstChernClass Z ℂ L (Module.finrank_self ℂ)) ∈ K := by
    obtain ⟨σ, _, h1, h2, h3⟩ := equivariantPullbackAction f hf L ρ hone hmul hcont
    rw [← hK]
    apply AddSubgroup.subset_closure
    exact ⟨(⇑f) *ᵖ L, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, σ, h1, h2, h3, integralLinePullbackClass f L⟩
  have alg {Y : Scheme} (p : Y ⟶ Base) [act : ModObj (Grp.X Ttor) (Over.mk p)]
      (f : W ⟶ Over.mk p) (hf : IsModHom (Grp.X Ttor) f)
      (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y)
      (lin : CoherentLinearizationGeneral (G := Grp.X Ttor) p L.obj) :
      let F := topologicalLineBundleOnPoints (Over.mk p) L.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)
      pull₂(f) (integralLineFirstChernClass (ComplexPoint (Over.mk p)) ℂ F.Fiber
        (Module.finrank_self ℂ)) ∈ K := by
    intro F
    let : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint (Over.mk p)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    let : MulAction ℂˣ (ComplexPoint (Over.mk p)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    let : ContinuousSMul ℂˣ (ComplexPoint (Over.mk p)) := complexPoint_continuousSMul _
    obtain ⟨A⟩ := analyticLineLinearization_nonempty p act L lin
    exact gen (Point.continuousMap f)
      (fun t y => IsModHom.map_smul f (ClosedPointAction.pointsEquiv.symm t) y)
      F.Fiber A.lift A.lift_one A.lift_mul A.lift_continuous
  let b := masterBlowupBlowdown X I
  let pX := b ≫ fst X Pline
  let pL := b ≫ snd X Pline
  let actL : ModObj (Grp.X Ttor) Pline := projectiveLineChartAction (k := ℂ) (index := Fin 1)
  let actProd := projectiveLineScalingProductAction X actL
  have hb : IsModHom (Grp.X Ttor) b := g.blowdown_equivariant
  have hfst : actProd.smul ≫ fst X Pline = snd (Grp.X Ttor) (X ⊗ Pline) ≫ fst X Pline := by
    rw [projectiveLineScalingProductAction_smul, projectiveLineScalingProductMorphism_def, lift_fst]
  have hsnd : IsModHom (Grp.X Ttor) (snd X Pline) := by
    constructor
    change actProd.smul ≫ snd X Pline = (Grp.X Ttor ◁ snd X Pline) ≫ actL.smul
    rw [projectiveLineScalingProductAction_smul, projectiveLineScalingProductMorphism_def, lift_snd]
    congr 1
  have hpL : IsModHom (Grp.X Ttor) pL :=
    CategoryTheory.instIsModHomComp (Grp.X Ttor) b (snd X Pline)
  -- The infinity section splits the ordinary pullback from X.
  let a := pull₂(g.infinityComponent) x
  have hret : g.infinityComponent ≫ pX = 𝟙 X := by
    rw [show pX = masterBlowupBlowdown X I ≫ fst X Pline from rfl,
      ← Category.assoc, g.infinity_over, lift_fst]
  have htop : TopCat.ofHom (Point.continuousMap g.infinityComponent) ≫
      TopCat.ofHom (Point.continuousMap pX) = 𝟙 (TopCat.of (ComplexPoint X)) := by
    apply ConcreteCategory.hom_ext
    intro y
    change (y ≫ g.infinityComponent) ≫ pX = y
    rw [Category.assoc, hret, Category.comp_id]
  have hx : pull₂(g.infinityComponent) (x - pull₂(pX) a) = 0 := by
    rw [map_sub, ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
      htop, TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply]
    exact sub_self a
  have ha : pull₂(pX) a ∈ K := by
    obtain ⟨L, h1, h2, h3, h4, h5, h6, he⟩ := projectiveIntegralLineRealization X a
    rw [he]
    let : MulAction ℂˣ (ComplexPoint X) :=
      { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    let : ContinuousSMul ℂˣ (ComplexPoint X) := ⟨continuous_snd⟩
    have hp : ∀ (t : ℂˣ) (y : ComplexPoint W),
        Point.continuousMap pX (t • y) = t • Point.continuousMap pX y := by
      intro t y
      let u := ClosedPointAction.pointsEquiv.symm t
      change (u • y) ≫ b ≫ fst X Pline = y ≫ b ≫ fst X Pline
      rw [← Category.assoc, IsModHom.map_smul b, CategoryTheory.Hom.smul_def,
        Category.assoc, hfst, lift_snd_assoc, Category.assoc]
    exact gen (Point.continuousMap pX) hp L (fun _ z => ContinuousLinearMap.id ℂ (L z))
      (fun _ _ => rfl) (fun _ _ _ _ => rfl) continuous_snd
  -- The two remaining directions come from invariant Cartier ideals.
  obtain ⟨hInf, ⟨linInf⟩⟩ := infinityIdealLinearization
  obtain ⟨m, n, hmn⟩ := masterInfinityRestrictionKernel X I r hr hcodim g hInf _ hx
  let B := Over.mk ((masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom)
  have hproj : IsProjective B.hom := (masterBlowup_exists_ample X I).1
  have hnoeth : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  have hmon : IsMonHom (Iso.refl (Grp.X Ttor)).hom :=
    show IsMonHom (𝟙 (Grp.X Ttor)) from inferInstance
  let e : W ≅ B := masterBlowupIso X I
  let actB : ModObj (Grp.X Ttor) B := ModObj.ofIso (Iso.refl (Grp.X Ttor)) e
  have he : IsModHom (Grp.X Ttor) e.hom := by
    constructor
    change g.action.smul ≫ e.hom = (Grp.X Ttor ◁ e.hom) ≫ actB.smul
    have hact : actB.smul = (Grp.X Ttor ◁ e.inv) ≫ g.action.smul ≫ e.hom := by
      simp [actB, ModObj.ofIso_smul]
    rw [hact, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, e.hom_inv_id]
    simp
  obtain ⟨linE, _⟩ := hyperplaneIdealLinearizationExists X I
    ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
  have hrest : x - pull₂(pX) a ∈ K := by
    rw [hmn]
    exact K.add_mem
      (K.zsmul_mem (alg (act := actL) (Pline).hom pL hpL hInf.toInvertibleSheaf linInf) m)
      (K.zsmul_mem (alg (act := actB) B.hom e.hom he g.deformationCartier.toInvertibleSheaf linE) n)
  exact (sub_add_cancel x (pull₂(pX) a)) ▸ K.add_mem hrest ha

end HodgeAtoms
