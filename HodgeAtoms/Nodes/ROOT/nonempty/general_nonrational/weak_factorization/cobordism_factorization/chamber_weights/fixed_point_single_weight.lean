module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1_public.ofLinearization
import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.exists_summand_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.eval_linear_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_chart_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.chart_eigen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_of_pullback_id
import Oka.AlgebraicGeometry.Modules.QuasicoherentSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_coproduct_is_iso.weight_proj_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import Hironaka.Scheme.ProjectiveBundle.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_single_weight.translation_section_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_single_weight.torus_section_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation
import StacksFrontier.AlgebraicGeometry.Variety.Curve.RamificationAlgebraicClosure
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.QuasiCompact
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.proj_quotient_points
import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
import Hironaka.Algebra.SymmetricAlgebra.Away
import StacksFrontier.AlgebraicGeometry.Intersection.Projections.DualClosedPoints
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricPowerSheafification
import StacksFrontier.AlgebraicGeometry.Variety.Projective.ProjectiveSpectrumSurjection
import StacksFrontier.LinearAlgebra.SymmetricPower.BaseChange
import TauCeti.RingTheory.TensorProduct.Quotient
import StacksFrontier.AlgebraicGeometry.Constructions.ProjToSpecZero

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj TensorProduct

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "H[" R "]" => MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))
local notation "χ" b => Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- The torus action obtained from a coherent linearization acts on chart sections by the weight
characters on summands, and a point of the projective bundle fixed by every translation is fixed
by the induced chart maps. -/
private theorem exists_chartEigenAction_mapHom_eq
    {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ Spec (CommRingCat.of R))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (Over.mk p)]
    (E : X.Modules) [E.IsQuasicoherent]
    (L : @CoherentLinearizationGeneral (Spec (CommRingCat.of R))
      (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) inferInstance X p inferInstance E)
    (haq : (Over.forget (Spec (CommRingCat.of R))).map
        (ModObj.smul (M := Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (X := Over.mk p)) =
      (Over.forget (Spec (CommRingCat.of R))).map
        (snd (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq)
    (U : X.affineOpens) (q : affineProjectiveBundle Γ(X, U) Γ(E, U))
    [Module R Γ(E, U)] [Algebra R Γ(X, U)] [IsScalarTower R Γ(X, U) Γ(E, U)]
    (halg : ((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app
        (op (U : X.Opens))).hom = algebraMap R Γ(X, U))
    (act : ModObj (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1)))
      (Over.mk (E.projectiveBundleπ ≫ p)))
    (hpb : (Over.forget (Spec (CommRingCat.of R))).map
        (snd (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1)))
          (Over.mk (E.projectiveBundleπ ≫ p))) ≫ E.projectiveBundleπ =
      (Over.forget (Spec (CommRingCat.of R))).map
        ((Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) ◁
          (Over.homMk E.projectiveBundleπ rfl :
            Over.mk (E.projectiveBundleπ ≫ p) ⟶ Over.mk p)) ≫
        (Over.forget (Spec (CommRingCat.of R))).map
          (snd (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (Over.mk p)))
    (hact : letI := act
      (Over.forget (Spec (CommRingCat.of R))).map
          (ModObj.smul (M := Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1)))
            (X := Over.mk (E.projectiveBundleπ ≫ p))) =
        Limits.pullback.lift
          ((Over.forget (Spec (CommRingCat.of R))).map
            (snd (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1)))
              (Over.mk (E.projectiveBundleπ ≫ p))))
          ((Over.forget (Spec (CommRingCat.of R))).map
            ((Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) ◁
              (Over.homMk E.projectiveBundleπ rfl :
                Over.mk (E.projectiveBundleπ ≫ p) ⟶ Over.mk p))) hpb ≫
          inducedProjectiveBundleAction p E L)
    (hptfix : letI := act
      ∀ t : Rˣ, (ClosedPointAction.translation (E.projectiveBundleπ ≫ p) t).hom.left
          ((projectiveBundleGluingData E).cover.f U q) =
        (projectiveBundleGluingData E).cover.f U q) :
    ∃ T : Rˣ → (Γ(E, U) →ₗ[Γ(X, U)] Γ(E, U)),
      (∀ (t : Rˣ) (b : ℤ) (s : Γ((D.summand b).toSheafOfModules, U)),
        T t (Scheme.Modules.Hom.app (D.summand b).ι U s) =
          ((t ^ b : Rˣ) : R) • Scheme.Modules.Hom.app (D.summand b).ι U s) ∧
      (∀ t : Rˣ, ∃ hs : Submodule.span Γ(X, U) (Set.range ⇑(T t)) = ⊤,
        (affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, U))) (T t) hs) q =
          q) := by
  classical
  letI : X.Over (S[R]) := ⟨p⟩
  letI : Module Γ(X, U) (E.val.obj (op (U : X.Opens))) :=
    (E.val.obj (op (U : X.Opens))).isModule
  -- Prefer the statement `Module R` on sections when it is already `sectionsBaseModule`
  -- (= `Module.compHom` along the base-ring map); otherwise fall back to that `compHom`.
  letI : Module R (E.val.obj (op (U : X.Opens))) :=
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op (U : X.Opens))).hom
  obtain ⟨ρ, κ, hκ, hL, hrange, hproj⟩ := D.on_affines
  let Ua : {V : X.Opens // IsAffineOpen V} := ⟨(U : X.Opens), U.2⟩
  letI : TauCeti.Comodule R (H[R]) (E.val.obj (op (U : X.Opens))) := ρ Ua
  let P (b : ℤ) : Γ(E, U) →ₗ[Γ(X, U)] Γ(E, U) := by
    let ιapp := ConcreteCategory.hom (Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens))
    let πapp := ConcreteCategory.hom (Scheme.Modules.Hom.app (D.projection b) (U : X.Opens))
    letI : Module Γ(X, U) Γ((D.summand b).toSheafOfModules, U) :=
      (((D.summand b).toSheafOfModules).val.obj (op (U : X.Opens))).isModule
    exact
      { toFun := fun s => ιapp (πapp s)
        map_add' := fun x y => by
          change ιapp (πapp (x + y)) = ιapp (πapp x) + ιapp (πapp y)
          rw [map_add πapp, map_add ιapp]
        map_smul' := fun r s => by
          change ιapp (πapp (r • s)) = r • ιapp (πapp s)
          have hπ : πapp (r • s) = r • πapp s := by
            simpa [πapp] using Scheme.Modules.Hom.app_smul (D.projection b) r s
          have hι : ιapp (r • πapp s) = r • ιapp (πapp s) := by
            simpa [ιapp] using Scheme.Modules.Hom.app_smul (D.summand b).ι r (πapp s)
          rw [hπ, hι] }
  let gPoint (t : Rˣ) : WithConv (H[R] →ₐ[R] R) :=
    ClosedPointAction.firstStage (R := R) (ClosedPointAction.pointsEquiv (R := R) |>.symm t)
  let T_R (t : Rˣ) : E.val.obj (op (U : X.Opens)) →ₗ[R] E.val.obj (op (U : X.Opens)) :=
    let φ := TauCeti.Comodule.pointsAction (E.val.obj (op (U : X.Opens))) (gPoint t)
    let lid := TensorProduct.lid R (E.val.obj (op (U : X.Opens)))
    lid.toLinearMap ∘ₗ φ.toLinearMap ∘ₗ lid.symm.toLinearMap
  have hT_R_weight (t : Rˣ) (b : ℤ) (v : E.val.obj (op (U : X.Opens)))
      (hv : v ∈ TauCeti.DiagonalizableGroup.weightSpace (E.val.obj (op (U : X.Opens)))
        (CoalgHom.id R (H[R])) (χ b)) :
      T_R t v = ((t ^ b : Rˣ) : R) • v :=
    chartEigen_pointsAction_smul_of_mem_weightSpace (V := E.val.obj (op (U : X.Opens))) t hv
  -- Keep projectors/hproj available for the O_X-linearity and fixedness steps.
  have _P := P
  have _hproj := hproj
  have hP_eq_weightProj (b : ℤ) (s : Γ(E, U)) :
      P b s =
        TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1))
          (E.val.obj (op (U : X.Opens))) (χ b) s :=
    hproj b Ua s
  have hP_mem_weight (b : ℤ) (s : Γ(E, U)) :
      (P b s : E.val.obj (op (U : X.Opens))) ∈
        TauCeti.DiagonalizableGroup.weightSpace (E.val.obj (op (U : X.Opens)))
          (CoalgHom.id R (H[R])) (χ b) := by
    have hmem : P b s ∈ Set.range (Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens)) :=
      ⟨Scheme.Modules.Hom.app (D.projection b) (U : X.Opens) s, rfl⟩
    rwa [hrange b Ua] at hmem
  let T (t : Rˣ) : Γ(E, U) →ₗ[Γ(X, U)] Γ(E, U) :=
    { toFun := fun s => T_R t s
      map_add' := fun x y => map_add (T_R t) x y
      map_smul' := fun c s => by
        change T_R t (c • s) = c • T_R t s
        classical
        obtain ⟨supp, _, hsum⟩ :=
          comodule_eq_sum_weightProj_rankOne (R := R) (E.val.obj (op (U : X.Opens))) s
        have hs : s = ∑ b ∈ supp, P b s := by
          refine Eq.trans hsum ?_
          refine Finset.sum_congr rfl fun b _ => (hP_eq_weightProj b s).symm
        -- Expand both sides over the weight support (nth_rw so RHS keeps P b s).
        have hL :
            T_R t (c • s) = ∑ b ∈ supp, T_R t (c • P b s) := by
          nth_rw 1 [hs]
          rw [Finset.smul_sum]
          exact map_sum (T_R t) (fun b => c • P b s) supp
        have hR :
            c • T_R t s = ∑ b ∈ supp, c • T_R t (P b s) := by
          refine (congrArg (fun z => c • T_R t z) hs).trans ?_
          refine (congrArg (fun z => c • z)
            (map_sum (T_R t) (fun b => P b s) supp)).trans ?_
          exact Finset.smul_sum
        rw [hL, hR]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hw := hP_mem_weight b s
        letI : Module Γ(X, U) Γ((D.summand b).toSheafOfModules, U) :=
          (((D.summand b).toSheafOfModules).val.obj (op (U : X.Opens))).isModule
        have hcw :
            (c • P b s : E.val.obj (op Ua.1)) ∈
              TauCeti.DiagonalizableGroup.weightSpace (E.val.obj (op Ua.1))
                (CoalgHom.id R (H[R])) (χ b) := by
          have hmem :
              P b s ∈ Set.range (Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens)) := by
            rw [hrange b Ua]; exact hw
          obtain ⟨s', hs'⟩ := hmem
          have hsmul :
              c • P b s =
                Scheme.Modules.Hom.app (D.summand b).ι Ua.1 (c • s') := by
            rw [← hs']
            exact (Scheme.Modules.Hom.app_smul (D.summand b).ι c s').symm
          rw [hsmul]
          have hmem' :
              Scheme.Modules.Hom.app (D.summand b).ι Ua.1 (c • s') ∈
                Set.range (Scheme.Modules.Hom.app (D.summand b).ι Ua.1) :=
            ⟨c • s', rfl⟩
          have hmemW := hrange b Ua ▸ hmem'
          exact hmemW
        have h1 := hT_R_weight t b (c • P b s) hcw
        have h2 := hT_R_weight t b (P b s) hw
        rw [h1, h2]
        -- Module.compHom R-smul is baseRing-map then O_X-smul; those commute.
        change
          (((X.baseRingToStructurePresheaf R).app (op (U : X.Opens))).hom
              ((t ^ b : Rˣ) : R)) • (c • P b s) =
            c • ((((X.baseRingToStructurePresheaf R).app (op (U : X.Opens))).hom
              ((t ^ b : Rˣ) : R)) • P b s)
        exact smul_comm _ c (P b s) }
  refine ⟨T, ?_, ?_⟩
  · intro t b s
    let v : E.val.obj (op (U : X.Opens)) :=
      Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens) s
    have hvSet :
        v ∈ (TauCeti.DiagonalizableGroup.weightSpace (E.val.obj (op (U : X.Opens)))
          (CoalgHom.id R (H[R])) (χ b) : Set _) := by
      have hmem : v ∈ Set.range (Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens)) :=
        ⟨s, rfl⟩
      rwa [hrange b Ua] at hmem
    have hTR := hT_R_weight t b v hvSet
    have h1 :
        T t (Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens) s) = T_R t v :=
      rfl
    rw [h1, hTR]
    exact chartEigen_compHom_smul_eq_sections_smul
      (X := X) (R := R) (E := E) (U := (U : X.Opens)) halg ((t ^ b : Rˣ) : R) v
  · intro t
    have hinv (x : Γ(E, U)) : T t (T t⁻¹ x) = x := by
      change T_R t (T_R t⁻¹ x) = x
      let lid := TensorProduct.lid R (E.val.obj (op (U : X.Opens)))
      let φ (u : Rˣ) :=
        TauCeti.Comodule.pointsAction (E.val.obj (op (U : X.Opens))) (gPoint u)
      have hmul : gPoint t * gPoint t⁻¹ = 1 := by
        dsimp [gPoint]
        rw [← map_mul (ClosedPointAction.firstStage (R := R)),
          ← map_mul (ClosedPointAction.pointsEquiv (R := R)).symm,
          mul_inv_cancel, map_one, map_one]
      have h1 : φ t * φ t⁻¹ = 1 := by
        dsimp [φ]
        rw [← map_mul (TauCeti.Comodule.pointsAction (E.val.obj (op (U : X.Opens)))),
          hmul, map_one]
      have hcomp : (φ t).toLinearMap ∘ₗ (φ t⁻¹).toLinearMap = LinearMap.id :=
        congrArg LinearEquiv.toLinearMap h1
      have hx :
          T_R t (T_R t⁻¹ x) =
            lid ((φ t) ((φ t⁻¹) (lid.symm x))) := by
        change lid ((φ t) (lid.symm (lid ((φ t⁻¹) (lid.symm x))))) = _
        rw [LinearEquiv.symm_apply_apply]
      rw [hx]
      change lid (((φ t).toLinearMap ∘ₗ (φ t⁻¹).toLinearMap) (lid.symm x)) = x
      rw [hcomp, LinearMap.id_apply]
      exact lid.apply_symm_apply x
    have hspan : Submodule.span Γ(X, U) (Set.range ⇑(T t)) = ⊤ := by
      ext x
      simp only [Submodule.mem_top, iff_true]
      exact Submodule.subset_span ⟨T t⁻¹ x, hinv x⟩
    refine ⟨hspan, ?_⟩
    -- Translation by `t` is the section `x ↦ (t, x)` followed by the induced action, which on the
    -- chart over `U` is the affine map of `T t`; `q` is fixed since the chart is injective.
    letI := act
    have hb : 𝟙 E.projectiveBundle ≫ E.projectiveBundleπ =
        (E.projectiveBundleπ ≫
          (lift (toUnit (Over.mk p) ≫ ClosedPointAction.pointsEquiv.symm t) (𝟙 (Over.mk p))).left) ≫
          (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)) := by
      have hsec : (lift (toUnit (Over.mk p) ≫ ClosedPointAction.pointsEquiv.symm t)
          (𝟙 (Over.mk p))).left ≫ (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)) = 𝟙 X :=
        congrArg CommaMorphism.left
          (lift_snd (toUnit (Over.mk p) ≫ ClosedPointAction.pointsEquiv.symm t) (𝟙 (Over.mk p)))
      exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
        ((congrArg (E.projectiveBundleπ ≫ ·) hsec.symm).trans (Category.assoc _ _ _).symm))
    have htr := translation_left_eq_sectionLift_comp_action p E.projectiveBundleπ
      (inducedProjectiveBundleAction p E L) hpb hact (ClosedPointAction.pointsEquiv.symm t) hb
    have hch := projectiveBundle_cover_comp_sectionLift_torusAction p E L haq D U t (T t) hspan
      (fun b y => hT_R_weight t b _ (by
        have hmem : Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens) y ∈
            Set.range (Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens)) := ⟨y, rfl⟩
        rwa [hrange b Ua] at hmem)) hb
    have hfix := hptfix t
    rw [ClosedPointAction.translation_eq, htr] at hfix
    haveI : IsOpenImmersion ((projectiveBundleGluingData E).cover.f U) :=
      (projectiveBundleGluingData E).cover.map_prop U
    apply ((projectiveBundleGluingData E).cover.f U).isOpenEmbedding.injective
    exact (congrArg (fun f => f q) hch).symm.trans hfix

/-- A closed point of the compactification fixed by the torus has exactly one occurring character
weight in the projective bundle. -/
@[blueprint "fixed_point_single_weight"]
theorem fixedPoint_occurringWeights_singleton
    {V : Scheme} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (data : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B) :
    let C := data.nativeCompactification
    letI := C.actionVbar
    letI := C.actionX₂
    letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
    letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
    let W := CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization
      C.actionX₂_trivial
    letI := ClosedPointAction.action C.compactification.p
    ∀ ξ : closedPoints C.compactification.Xbar,
      ξ ∈ MulAction.fixedPoints Kˣ (closedPoints C.compactification.Xbar) →
        ∃ b : ℤ, occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
          (C.projectiveEmbedding.left ξ.val) = {b} := by
  dsimp only
  intro ξ hξ
  let C := data.nativeCompactification
  letI := C.actionX₂
  letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
  letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  let W := CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization
    C.actionX₂_trivial
  letI := C.actionVbar
  letI := ClosedPointAction.action C.compactification.p
  have hptclosed : IsClosed ({C.projectiveEmbedding.left ξ.val} : Set C.E.projectiveBundle) := by
    have h1 : IsClosed ({ξ.val} : Set C.compactification.Xbar) :=
      mem_closedPoints_iff.mp ξ.property
    have h2 := C.projectiveEmbedding_closedImmersion.isClosedEmbedding.isClosedMap _ h1
    rwa [Set.image_singleton] at h2
  haveI : C.E.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType C.E
  haveI : IsProper C.E.projectiveBundleπ := Scheme.Modules.isProper_projectiveBundleπ C.E
  have hyclosed : IsClosed
      ({C.E.projectiveBundleπ (C.projectiveEmbedding.left ξ.val)} : Set X₂) := by
    have h := Scheme.Hom.isClosedMap C.E.projectiveBundleπ _ hptclosed
    rwa [Set.image_singleton] at h
  have hchart_rep : ∀ {F : X₂.Modules} [F.IsQuasicoherent] (U : X₂.affineOpens)
      (pt' : F.projectiveBundle),
      F.projectiveBundleπ pt' ∈ Set.range (X₂.directedAffineCover.f U) →
      ∃ q : affineProjectiveBundle Γ(X₂, U) Γ(F, U),
        (projectiveBundleGluingData F).cover.f U q = pt' := by
    intro F _ U pt' hbase'
    have h := Scheme.Cover.RelativeGluingData.preimage_toBase_eq_range_ι
      (projectiveBundleGluingData F) U
    have hbase'' : (projectiveBundleGluingData F).toBase pt' ∈
        Set.range (X₂.directedAffineCover.f U) := hbase'
    obtain ⟨q, hq⟩ := (Set.ext_iff.mp h pt').mp hbase''
    exact ⟨q, hq⟩
  have hcov : C.E.projectiveBundleπ (C.projectiveEmbedding.left ξ.val) ∈
      ⋃ i, Set.range (X₂.directedAffineCover.f i) := by
    rw [X₂.directedAffineCover.iUnion_range]
    exact Set.mem_univ _
  obtain ⟨U₀, hU⟩ := Set.mem_iUnion.mp hcov
  let U : X₂.affineOpens := U₀
  obtain ⟨q, hq⟩ := hchart_rep U _ hU
  letI : X₂.Over 𝐒 := ⟨x₂⟩
  letI : Module K Γ(C.E, U) := Scheme.Modules.sectionsBaseModule K C.E U.1
  letI : Algebra K Γ(X₂, U) :=
    RingHom.toAlgebra ((X₂.baseRingToStructurePresheaf K).app (Opposite.op U.1)).hom
  letI : IsScalarTower K Γ(X₂, U) Γ(C.E, U) :=
    IsScalarTower.of_algebraMap_smul fun r x => rfl
  obtain ⟨ev, hmaxev, hqev, hevev⟩ : ∃ ev : Γ(X₂, U) →+* K,
      ∃ hmax : (RingHom.ker ev).IsMaximal,
        (affineProjectiveBundle.π Γ(X₂, U) Γ(C.E, U)) q =
          (⟨RingHom.ker ev, hmax.isPrime⟩ : PrimeSpectrum Γ(X₂, U)) ∧
        (∀ k : K, ev (algebraMap K Γ(X₂, U) k) = k) := by
    have hUaff : IsAffineOpen (U : X₂.Opens) := U.2
    have hcomm : hUaff.fromSpec
          ((affineProjectiveBundle.π Γ(X₂, U) Γ(C.E, U)) q) =
        C.E.projectiveBundleπ (C.projectiveEmbedding.left ξ.val) := by
      have hw := (projectiveBundleGluingData C.E).isPullback_natTrans_ι_toBase U |>.w
      have h2 := congrArg (fun f => f (q : (projectiveBundleGluingData C.E).functor.obj U₀)) hw
      rw [← Scheme.Cover.RelativeGluingData.cover_f] at h2
      rw [← hq]
      exact h2
    have hyU : C.E.projectiveBundleπ (C.projectiveEmbedding.left ξ.val) ∈ (U : X₂.Opens) := by
      rw [← hcomm]
      exact hUaff.range_fromSpec.subset ⟨_, rfl⟩
    set y := C.E.projectiveBundleπ (C.projectiveEmbedding.left ξ.val) with hydef
    set 𝔭 := hUaff.primeIdealOf ⟨y, hyU⟩ with h𝔭def
    have h𝔭eq : 𝔭 = (affineProjectiveBundle.π Γ(X₂, U) Γ(C.E, U)) q := by
      apply hUaff.fromSpec.isOpenEmbedding.injective
      rw [h𝔭def, hUaff.fromSpec_primeIdealOf]
      exact hcomm.symm
    have hev0 : ∀ a : Γ(X₂, U),
        (X₂.evaluation (U : X₂.Opens) y hyU) a = 0 ↔ a ∈ 𝔭.asIdeal := by
      intro a
      rw [X₂.evaluation_eq_zero_iff_notMem_basicOpen y hyU a]
      have h := IsAffineOpen.mem_basicOpen_iff_notMem_primeIdealOf hUaff ⟨y, hyU⟩ a
      exact (not_iff_not.mpr h).trans not_not
    have h𝔭closed : IsClosed ({𝔭} : Set (PrimeSpectrum Γ(X₂, U))) := by
      have h1 : IsClosed ({⟨y, hyU⟩} : Set (U : X₂.Opens)) := by
        have hpre := hyclosed.preimage
          (continuous_subtype_val (p := fun x : X₂ => x ∈ (U : X₂.Opens)))
        have hset : Subtype.val ⁻¹' {y} = ({⟨y, hyU⟩} : Set (U : X₂.Opens)) := by
          ext ⟨z, hz⟩
          constructor
          · intro hzz
            have hzy : z = y := hzz
            subst hzy
            exact Set.mem_singleton _
          · intro hzz
            have hzy : z = y := congrArg Subtype.val hzz
            subst hzy
            exact Set.mem_singleton _
        exact hset ▸ hpre
      have h2 : IsClosed ({(⟨y, hyU⟩ : (U : X₂.Opens).toScheme)} :
          Set (U : X₂.Opens).toScheme) := h1
      have h3 := h2.preimage hUaff.isoSpec.inv.continuous
      have hset : hUaff.isoSpec.inv ⁻¹' {(⟨y, hyU⟩ : (U : X₂.Opens).toScheme)} = {𝔭} := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hz
          have h4 := congrArg (fun f => f z) hUaff.isoSpec.inv_hom_id
          rw [Scheme.Hom.comp_apply] at h4
          rw [hz] at h4
          exact h4.symm
        · intro hz
          rw [hz, h𝔭def]
          have h4 := congrArg (fun f => f (⟨y, hyU⟩ : (U : X₂.Opens).toScheme))
            hUaff.isoSpec.hom_inv_id
          exact h4
      exact hset ▸ h3
    have h𝔭max : 𝔭.asIdeal.IsMaximal :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal 𝔭).mp h𝔭closed
    letI : Algebra K (X₂.residueField y) :=
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ x₂.appTop ≫ X₂.Γevaluation y).hom.toAlgebra
    haveI : Module.Finite K (X₂.residueField y) :=
      Stacks.AlgebraicGeometry.residueField_finite_of_closed_point K x₂ y hyclosed
    haveI : Algebra.IsAlgebraic K (X₂.residueField y) := inferInstance
    haveI : Algebra.IsIntegral K (X₂.residueField y) :=
      Algebra.isAlgebraic_iff_isIntegral.mp inferInstance
    let iso := RingEquiv.ofBijective (algebraMap K (X₂.residueField y))
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := X₂.residueField y))
    have hker : RingHom.ker
          (iso.symm.toRingHom.comp (X₂.evaluation (U : X₂.Opens) y hyU).hom) =
          𝔭.asIdeal := by
      ext a
      simp only [RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, ne_eq, EquivLike.apply_eq_iff_eq]
      constructor
      · intro ha
        exact (hev0 a).mp (by simpa using ha)
      · intro ha
        have h0 : (X₂.evaluation (U : X₂.Opens) y hyU).hom a = 0 := (hev0 a).mpr ha
        rw [h0]
        exact map_zero _
    refine ⟨iso.symm.toRingHom.comp (X₂.evaluation (U : X₂.Opens) y hyU).hom, ?_, ?_, ?_⟩
    · rw [hker]
      exact h𝔭max
    · rw [← h𝔭eq]
      apply PrimeSpectrum.ext
      exact hker.symm
    · intro k
      have hiso : iso k = algebraMap K (X₂.residueField y) k :=
        RingEquiv.ofBijective_apply _ _ k
      have heval : (X₂.evaluation (U : X₂.Opens) y hyU).hom
            (algebraMap K Γ(X₂, U) k) = algebraMap K (X₂.residueField y) k := by
        have h1 : algebraMap K Γ(X₂, U) k =
            X₂.presheaf.map (U : X₂.Opens).leTop.op
              (Scheme.Modules.baseRingToGlobalSections K X₂ k) := by
          rw [RingHom.algebraMap_toAlgebra]
          simp [Scheme.baseRingToStructurePresheaf_app]
        have h2 : (X₂.evaluation (U : X₂.Opens) y hyU).hom
              (X₂.presheaf.map (U : X₂.Opens).leTop.op
                (Scheme.Modules.baseRingToGlobalSections K X₂ k)) =
            X₂.Γevaluation y (Scheme.Modules.baseRingToGlobalSections K X₂ k) := by
          simp [Scheme.evaluation, Scheme.Γevaluation]
        have h3 : X₂.Γevaluation y (Scheme.Modules.baseRingToGlobalSections K X₂ k) =
            algebraMap K (X₂.residueField y) k := by
          rw [RingHom.algebraMap_toAlgebra]
          have hover : (X₂ ↘ Spec (CommRingCat.of K)) = x₂ := rfl
          simp only [Scheme.Modules.baseRingToGlobalSections_apply]
          rw [hover]
          simp
        rw [h1, h2, h3]
      simp [heval, ← hiso]
  haveI : IsOpenImmersion ((projectiveBundleGluingData C.E).cover.f U) :=
    (projectiveBundleGluingData C.E).cover.map_prop U
  have hqclosed : IsClosed ({q} : Set (affineProjectiveBundle Γ(X₂, U) Γ(C.E, U))) := by
    have hpre := hptclosed.preimage ((projectiveBundleGluingData C.E).cover.f U).continuous
    have hset : (projectiveBundleGluingData C.E).cover.f U ⁻¹'
        {C.projectiveEmbedding.left ξ.val} = {q} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hx
        exact ((projectiveBundleGluingData C.E).cover.f U).isOpenEmbedding.injective
          (hx.trans hq.symm)
      · intro hx
        rw [hx]
        exact hq
    exact hset ▸ hpre
  haveI : Module.Finite Γ(X₂, U) Γ(C.E, U) :=
    (affine_finite_generation (U : X₂.Opens) U.2 C.E (Or.inl C.isCoherentE)).1
  obtain ⟨ℓ, hℓ⟩ := exists_evalLinearForm_chart U q hqclosed ev hmaxev hevev hqev
  letI := C.actionBundle
  have hptfix : ∀ t : Kˣ,
      (ClosedPointAction.translation (C.E.projectiveBundleπ ≫ x₂) t).hom.left
        (C.projectiveEmbedding.left ξ.val) = C.projectiveEmbedding.left ξ.val := by
    intro t
    have hmod : IsModHom 𝐆 C.projectiveEmbedding := C.projectiveEmbedding_equivariant
    have hcomm : C.projectiveEmbedding ≫
          (ClosedPointAction.translation (C.E.projectiveBundleπ ≫ x₂) t).hom =
        (ClosedPointAction.translation C.compactification.p t).hom ≫
          C.projectiveEmbedding := by
      have hg : ∀ {W : Scheme} {w : W ⟶ 𝐒} [ModObj 𝐆 (Over.mk w)]
            (g : 𝟙_ (Over 𝐒) ⟶ 𝐆),
          (TauCeti.translation (Over.mk w) g).hom =
            CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.toUnit (Over.mk w) ≫ g) (𝟙 (Over.mk w)) ≫
              ModObj.smul (M := 𝐆) (X := Over.mk w) := by
        intro W w _ g
        have h := TauCeti.comp_translation_hom (𝟙 (Over.mk w)) g
        rwa [Hom.smul_def, Category.id_comp] at h
      have hsmul : ModObj.smul (M := 𝐆) (X := Over.mk C.compactification.p) ≫
            C.projectiveEmbedding =
          (𝐆 ◁ C.projectiveEmbedding) ≫
            ModObj.smul (M := 𝐆) (X := Over.mk (C.E.projectiveBundleπ ≫ x₂)) :=
        hmod.smul_hom
      rw [ClosedPointAction.translation_eq, ClosedPointAction.translation_eq,
        TauCeti.comp_translation_hom, Hom.smul_def, hg, Category.assoc,
        hsmul, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft,
        Category.id_comp]
    have hξfix : (ClosedPointAction.translation C.compactification.p t).hom.left ξ.val =
        ξ.val := by
      have h1 : ∀ u : Kˣ, u • ξ = ξ := fun u => hξ u
      have h2 := congrArg Subtype.val (h1 t)
      rwa [ClosedPointAction.translation_apply] at h2
    have h3 := congrArg (fun f => f.left ξ.val) hcomm
    simp only [Over.comp_left, Scheme.Hom.comp_apply] at h3
    rw [hξfix] at h3
    exact h3
  have hpbC : (Over.forget 𝐒).map (snd 𝐆 (Over.mk (C.E.projectiveBundleπ ≫ x₂))) ≫
        C.E.projectiveBundleπ =
      (Over.forget 𝐒).map (𝐆 ◁ (Over.homMk C.E.projectiveBundleπ rfl :
        Over.mk (C.E.projectiveBundleπ ≫ x₂) ⟶ Over.mk x₂)) ≫
        (Over.forget 𝐒).map (snd 𝐆 (Over.mk x₂)) := by
    change (snd 𝐆 (Over.mk (C.E.projectiveBundleπ ≫ x₂)) ≫
        (Over.homMk C.E.projectiveBundleπ rfl :
          Over.mk (C.E.projectiveBundleπ ≫ x₂) ⟶ Over.mk x₂)).left =
      (((𝐆) ◁ (Over.homMk C.E.projectiveBundleπ rfl :
        Over.mk (C.E.projectiveBundleπ ≫ x₂) ⟶ Over.mk x₂)) ≫ snd 𝐆 (Over.mk x₂)).left
    rw [whiskerLeft_snd]
  obtain ⟨T, hTeigen, hTfix⟩ := exists_chartEigenAction_mapHom_eq x₂ C.E C.linearization
    C.actionX₂_trivial W U q
    (by
      show ((X₂.baseRingToStructurePresheaf K).app (op (U : X₂.Opens))).hom =
        ((X₂.baseRingToStructurePresheaf K).app (op (U : X₂.Opens))).hom
      rfl)
    C.actionBundle hpbC C.actionBundle_linearization
    (fun t => by rw [hq]; exact hptfix t)
  have hTeigenK : ∀ (t : Kˣ) (b : ℤ) (s : Γ((W.summand b).toSheafOfModules, U)),
      T t (Scheme.Modules.Hom.app (W.summand b).ι U s) =
        ((t : K) ^ b) • Scheme.Modules.Hom.app (W.summand b).ι U s := by
    intro t b s
    rw [hTeigen t b s, Units.val_zpow_eq_zpow_val]
  have hmem_aff : ∀ {R' S' : Type} [CommRing R'] [CommRing S'] {M' N' : Type}
      [AddCommGroup M'] [Module R' M'] [AddCommGroup N'] [Module S' N']
      (ψ : R' →+* S') (m' : M' →ₛₗ[ψ] N')
      (hs' : Submodule.span S' (Set.range m') = ⊤)
      (qb' : affineProjectiveBundle S' N') (a : SymmetricAlgebra R' M'),
      a ∈ ((affineProjectiveBundle.map ψ m' hs') qb').asHomogeneousIdeal.toIdeal ↔
        (SymmetricAlgebra.hironakaGradedMap ψ m') a ∈ qb'.asHomogeneousIdeal.toIdeal := by
    intro R' S' _ _ M' N' _ _ _ _ ψ m' hs' qb' a
    have hcar := AlgebraicGeometry.Proj.sheafedSpaceMap_hom_base_hom_apply_asHomogeneousIdeal_carrier
      (SymmetricAlgebra.hironakaGradedMap ψ m')
      (SymmetricAlgebra.irrelevant_le_map_gradedMap ψ m' hs') qb'
    constructor
    · intro ha
      have ha' : a ∈ ((TopCat.Hom.hom (AlgebraicGeometry.Proj.sheafedSpaceMap
          (SymmetricAlgebra.hironakaGradedMap ψ m')
          (SymmetricAlgebra.irrelevant_le_map_gradedMap ψ m' hs')).hom.base) qb').asHomogeneousIdeal :=
        ha
      have ha'' : a ∈ ⇑(SymmetricAlgebra.hironakaGradedMap ψ m') ⁻¹' ↑qb'.asHomogeneousIdeal :=
        hcar ▸ ha'
      exact ha''
    · intro ha
      have ha' : a ∈ ⇑(SymmetricAlgebra.hironakaGradedMap ψ m') ⁻¹' ↑qb'.asHomogeneousIdeal := ha
      have ha'' := hcar.symm ▸ ha'
      exact ha''
  have hpres : ∀ (t : Kˣ) (w : Γ(C.E, U)),
      ℓ w = 0 → ℓ ((T t).restrictScalars K w) = 0 := by
    intro t w hw
    have hmem : SymmetricAlgebra.ι Γ(X₂, U) Γ(C.E, U) w ∈
        q.asHomogeneousIdeal.toIdeal := by
      by_contra hcon
      exact (hℓ w).mpr hcon hw
    obtain ⟨hs, hfix⟩ := hTfix t
    have hmemT : SymmetricAlgebra.ι Γ(X₂, U) Γ(C.E, U) (T t w) ∈
        q.asHomogeneousIdeal.toIdeal := by
      have h1 : SymmetricAlgebra.ι Γ(X₂, U) Γ(C.E, U) w ∈
          ((affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X₂, U)))
            (T t) hs) q).asHomogeneousIdeal.toIdeal := hfix.symm ▸ hmem
      have h2 := (hmem_aff (RingHom.id Γ(X₂, U)) (T t) hs q _).mp h1
      rwa [SymmetricAlgebra.gradedMap_ι] at h2
    by_contra hne
    exact (hℓ (T t w)).mp hne hmemT
  obtain ⟨b, s, hs⟩ := exists_summandSection_notMem_chart x₂ C.E C.linearization
    C.actionX₂_trivial W U q
  refine ⟨b, ?_⟩
  ext c
  constructor
  · intro hc
    rw [Set.mem_singleton_iff]
    rw [← hq] at hc
    obtain ⟨sc, hsc⟩ := (occurringCharacterWeights_chart_iff x₂ C.E C.linearization
      C.actionX₂_trivial W U q c).mp hc
    have hbc : b = c := eigenweight_eq_of_apply_ne_zero ℓ
      (fun t => (T t).restrictScalars K) hpres
      (fun t => hTeigenK t b s) (fun t => hTeigenK t c sc)
      ((hℓ _).mpr hs) ((hℓ _).mpr hsc)
    exact hbc.symm
  · intro hc
    rw [Set.mem_singleton_iff] at hc
    subst hc
    exact (mem_occurringCharacterWeights_iff x₂ C.E C.linearization
      C.actionX₂_trivial W _ c).mpr ⟨U, q, hq, s, hs⟩


end

end HodgeAtoms
