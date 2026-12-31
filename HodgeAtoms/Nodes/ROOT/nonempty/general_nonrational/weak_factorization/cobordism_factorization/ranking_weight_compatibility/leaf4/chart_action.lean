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
import StacksFrontier.AlgebraicGeometry.Constructions.ProjToSpecZero

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj TensorProduct

namespace HodgeAtoms



local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "H[" R "]" => MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))
local notation "χ" b => Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)

/-- The torus action obtained from a coherent linearization acts on chart sections by the weight
characters on summands, and translation by a unit `t` on the projective bundle corresponds on
the chart over `U` to the affine projective-bundle map of that diagonal action. -/
theorem exists_chartEigenAction_mapHom_eq_general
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
    (U : X.affineOpens)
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
          inducedProjectiveBundleAction p E L) :
    ∃ T : Rˣ → (Γ(E, U) →ₗ[Γ(X, U)] Γ(E, U)),
      (∀ (t : Rˣ) (b : ℤ) (s : Γ((D.summand b).toSheafOfModules, U)),
        T t (Scheme.Modules.Hom.app (D.summand b).ι U s) =
          ((t ^ b : Rˣ) : R) • Scheme.Modules.Hom.app (D.summand b).ι U s) ∧
      (∀ (t : Rˣ) (q : affineProjectiveBundle Γ(X, U) Γ(E, U)),
        ∃ hs : Submodule.span Γ(X, U) (Set.range ⇑(T t)) = ⊤,
          (projectiveBundleGluingData E).cover.f U
              ((affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, U))) (T t) hs) q) =
            (ClosedPointAction.translation (E.projectiveBundleπ ≫ p) t).hom.left
              ((projectiveBundleGluingData E).cover.f U q)) := by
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
  · intro t q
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
    -- chart over `U` is the affine map of `T t`.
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
    have h1 := congrArg (fun f => f q) hch
    have h2 := congrArg (fun f => f ((projectiveBundleGluingData E).cover.f U q)) htr
    rw [ClosedPointAction.translation_eq]
    simp only [Over.comp_left, Scheme.Hom.comp_apply] at h1 h2
    exact h1.symm.trans h2.symm

end HodgeAtoms
