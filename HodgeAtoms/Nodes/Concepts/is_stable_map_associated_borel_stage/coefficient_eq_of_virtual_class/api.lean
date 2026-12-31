module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
import all HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
import all HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
import all HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import all HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.standard_pair_charts
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.stage_cycle_comparison
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.stage_eval_comparison
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.stage_chart_smul
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.associated_bundle_smul
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.stage_marked_lines
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.unique
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory

namespace HodgeAtoms

attribute [local instance high] Pi.mulAction SubMulAction.mulAction
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- Any algebraic associated bundle for the rank-one standard stable pair equipped with a
coordinate-matched `BorelAssociatedBundleChart` forces the analytic `ℂˣ`-action on
`ComplexPoint Y.over` to agree with the algebraic `T`-action (`IsRankOneTorusAction Y`). -/
theorem isRankOneTorusAction_of_borelAssociatedBundleChart
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)]
    {v d : ℤ} {s : ℕ} (hc : d - v < ((s + 1 : ℕ) : ℤ))
    (Yb : Over (mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc).pair.quotient.left)
    (eB : ComplexPoint (mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc).pair.quotient ≃ₜ
      borelApproximation PUnit.{1} s)
    (eY : ComplexPoint ((Over.map
        (mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc).pair.quotient.hom).obj Yb) ≃ₜ
      borelApproximation (ComplexPoint Y.over) s)
    (coordinates : ComplexPoint
        (mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc).pair.torsorObject.E ≃ₜ
      Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
    (labels : ULift.{0} (Fin (mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc).pair.dimension) ≃
      ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
    (cover : (mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc).pair.torsorObject.E ⊗ Y.over ⟶
      (Over.map (mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc).pair.quotient.hom).obj Yb)
    (hcoord :
      let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
      letI := a.pair.action
      ∀ (u : ComplexPoint a.pair.torsorObject.E) (j : Fin (s + 1)),
        (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ a.pair.openTorsor.eps).left.appTop (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩)))))
    (hchart :
      let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
      BorelAssociatedBundleChart s a.pair.torsorObject.E Y.over a.pair.quotient Yb
        a.pair.torsorObject.π cover coordinates eB eY)
    (hAss :
      let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
      let ρ : T ⟶ T := 𝟙 T
      letI := a.pair.torsorObject.act
      IsAlgebraicAssociatedBundle
        (ModObj.smul (M := (T).X) (X := a.pair.torsorObject.E))
        ((ρ.hom.hom ▷ Y.over) ≫ ModObj.smul (M := (T).X) (X := Y.over))
        a.pair.torsorObject.π Yb cover) :
    IsRankOneTorusAction Y := by
  let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
  let U := a.pair.torsorObject.E
  let B := a.pair.quotient
  let π := a.pair.torsorObject.π
  let _ := a.pair.action
  let _ := a.pair.torsorObject.act
  obtain ⟨labels₀, coords₀, hcoord₀, hEquiv₀⟩ := mkStandardStablePair_rankOne_coordinates v d s hc
  obtain ⟨σ, hσ⟩ := exists_perm_of_coordinate_labels
    (fun (u : ComplexPoint U) k => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((u ≫ a.pair.openTorsor.eps).left.appTop (AffineSpace.coord S k)))
    labels₀ labels (fun u => (coords₀ u).val) (fun u => (coordinates u).val) hcoord₀ hcoord
  have hCoordEquiv : ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (u : ComplexPoint U),
      coordinates (lift g u ≫ γ[(T).X, U]) =
        SMul.smul (M := ℂˣ) (α := Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
          (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
            (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) (coordinates u) := by
    intro g u
    apply Subtype.ext
    funext j
    rw [hσ (lift g u ≫ γ[(T).X, U]) j]
    have h0 := congrFun (congrArg Subtype.val (hEquiv₀ g u)) (σ j)
    refine h0.trans ?_
    change ((TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
        (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩ : ℂˣ) : ℂ) * (coords₀ u).val (σ j) =
      ((TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
        (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩ : ℂˣ) : ℂ) * (coordinates u).val j
    rw [hσ u j]
  let w₀ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) :=
    ⟨fun _ => (1 : ℂ), fun h => one_ne_zero (congrFun h ⟨0, Nat.succ_pos s⟩)⟩
  let u₀ : ComplexPoint U := coordinates.symm w₀
  have hu₀ : coordinates u₀ = w₀ := coordinates.apply_symm_apply w₀
  let ρ : T ⟶ T := 𝟙 T
  obtain ⟨_, hInv⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hAss
  have hactId : (ρ.hom.hom ▷ Y.over) ≫ γ[(T).X, Y.over] = γ[(T).X, Y.over] := by
    change (𝟙 (T).X ▷ Y.over) ≫ γ[(T).X, Y.over] = γ[(T).X, Y.over]
    rw [id_whiskerRight, Category.id_comp]
  intro g x
  let c' : ℂˣ := TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
    (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩
  let gx : ComplexPoint Y.over := lift g x ≫ γ[(T).X, Y.over]
  let gu : ComplexPoint U := lift g u₀ ≫ γ[(T).X, U]
  have hcomp : lift g (lift u₀ x) ≫
      lift ((T).X ◁ fst U Y.over ≫ γ[(T).X, U])
        ((T).X ◁ snd U Y.over ≫ ((ρ.hom.hom ▷ Y.over) ≫ γ[(T).X, Y.over])) =
      lift gu gx := by
    apply hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, lift_whiskerLeft, lift_fst, lift_fst]
    · rw [Category.assoc, lift_snd, hactId, ← Category.assoc, lift_whiskerLeft, lift_snd, lift_snd]
  have hcov_eq : Point.map cover (lift gu gx) = Point.map cover (lift u₀ x) := by
    change lift gu gx ≫ cover = lift u₀ x ≫ cover
    rw [← hcomp, Category.assoc, hInv, lift_snd_assoc]
  have heY := congrArg eY hcov_eq
  have hch1 := (((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp hchart).2 gu).2 gx
  have hch2 := (((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp hchart).2 u₀).2 x
  rw [hch1, hch2, hCoordEquiv g u₀] at heY
  have hmk : TauCeti.BalancedProduct.mk ℂˣ (c' • coordinates u₀) gx =
      TauCeti.BalancedProduct.mk ℂˣ (c' • coordinates u₀) (c' • x) := by
    refine heY.trans ?_
    exact ((TauCeti.BalancedProduct.mk_eq_mk_iff (G := ℂˣ)
      (E := Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (A := ComplexPoint Y.over)).mpr
      ⟨c', rfl, rfl⟩).symm
  obtain ⟨t, ht1, ht2⟩ := (TauCeti.BalancedProduct.mk_eq_mk_iff (G := ℂˣ)
    (E := Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (A := ComplexPoint Y.over)).mp hmk
  have ht_one : t = 1 := by
    have h0 := congrFun (congrArg Subtype.val ht1) ⟨0, Nat.succ_pos s⟩
    rw [hu₀] at h0
    change (t : ℂ) * ((c' : ℂ) * 1) = (c' : ℂ) * 1 at h0
    rw [mul_one] at h0
    have ht_eq : (t : ℂ) = 1 := mul_right_cancel₀ c'.ne_zero (h0.trans (one_mul _).symm)
    exact Units.ext ht_eq
  rw [ht_one, one_smul] at ht2
  exact ht2

/-- On a fixed standard stable pair `a` at stage `s`, two `IsStableMapAssociatedBorelStage`
witnesses whose Behrend–Fantechi virtual classes coincide produce the same singleton finite Borel
descendant coefficient for every family of insertions and cotangent powers. -/
theorem isStableMapAssociatedBorelStage_coefficient_eq_of_virtualClass_eq
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {v d : ℤ} {s : ℕ} (hc : d - v < ((s + 1 : ℕ) : ℤ))
    (stage₁ stage₂ : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s)) :
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let q := stackActionQuotientForget T X.stack X.action
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
    ∀ (hM : IsSeparatedDMFiniteType (a.mixed q))
      (base₁ base₂ : StackOver S)
      (smooth₁ : SmoothAlgebraicStackOfDimension base₁ (s : ℤ))
      (smooth₂ : SmoothAlgebraicStackOfDimension base₂ (s : ℤ))
      (f₁ : StackOver.Hom (a.mixed q) base₁) (f₂ : StackOver.Hom (a.mixed q) base₂)
      (E₁ : RelativePerfectObstructionTheory f₁.left hM.1 smooth₁.1)
      (E₂ : RelativePerfectObstructionTheory f₂.left hM.1 smooth₂.1)
      (r₁₁ r₀₁ r₁₂ r₀₂ : ℕ)
      (H₁ : BehrendFantechiConeWitness hM smooth₁ f₁ E₁ r₁₁ r₀₁)
      (H₂ : BehrendFantechiConeWitness hM smooth₂ f₂ E₂ r₁₂ r₀₂)
      (_ : IsStableMapAssociatedBorelStage Y T hT (𝟙 T) n β a s stage₁ hM base₁ smooth₁ f₁ E₁ r₁₁ r₀₁ H₁)
      (_ : IsStableMapAssociatedBorelStage Y T hT (𝟙 T) n β a s stage₂ hM base₂ smooth₂ f₂ E₂ r₁₂ r₀₂ H₂)
      (hdeg : (s : ℤ) + (r₀₁ : ℤ) - r₁₁ = (s : ℤ) + (r₀₂ : ℤ) - r₁₂)
      (_ : behrendFantechiVirtualClass hM smooth₁ f₁ E₁ H₁ =
        rationalChowReindex hdeg.symm (behrendFantechiVirtualClass hM smooth₂ f₂ E₂ H₂))
      {D : Type*} [Zero D] (d₀ : D)
      (gamma : Fin n → DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s))
      (k : Fin n → ℕ),
      finiteBorelDescendantCoefficient d₀ (Finset.univ : Finset PUnit.{1})
          (fun _ => d₀) (fun _ => True) (by intro _; simp)
          (stage₁.reindex (fun x : ↥(Finset.univ : Finset PUnit.{1}) => x.1)) gamma k =
        finiteBorelDescendantCoefficient d₀ (Finset.univ : Finset PUnit.{1})
          (fun _ => d₀) (fun _ => True) (by intro _; simp)
          (stage₂.reindex (fun x : ↥(Finset.univ : Finset PUnit.{1}) => x.1)) gamma k := by
  classical
  intro hT X q a hM base₁ base₂ smooth₁ smooth₂ f₁ f₂ E₁ E₂ r₁₁ r₀₁ r₁₂ r₀₂ H₁ H₂ h₁ h₂
    hdeg hvir D _ d₀ gamma k
  let B := a.pair.quotient
  let U := a.pair.torsorObject.E
  let π := a.pair.torsorObject.π
  let _ := a.pair.action
  let _ := a.pair.torsorObject.act
  have _ : IsFppfGTorsor (G := (T).X) π := a.pair.torsorObject.isTorsor
  obtain ⟨ho₁, Y₁, eB₁, eY₁, coordinates₁, labels₁, cover₁, rep₁, yr₁, hcoord₁, hchart₁, hAss₁,
    hMixChart₁, hInt₁, hNoeth₁, hProj₁, hFT₁, hP₁, br₁, ev₁, marks₁, lines₁, inv₁, hstage₁⟩ := h₁
  obtain ⟨ho₂, Y₂, eB₂, eY₂, coordinates₂, labels₂, cover₂, rep₂, yr₂, hcoord₂, hchart₂, hAss₂,
    hMixChart₂, hInt₂, hNoeth₂, hProj₂, hFT₂, hP₂, br₂, ev₂, marks₂, lines₂, inv₂, hstage₂⟩ := h₂
  -- Derive `IsRankOneTorusAction Y` from the first Borel associated bundle chart.
  have hActY : IsRankOneTorusAction Y :=
    isRankOneTorusAction_of_borelAssociatedBundleChart Y hc Y₁ eB₁ eY₁ coordinates₁ labels₁
      cover₁ hcoord₁ hchart₁ hAss₁
  -- Relate the two coordinate charts by a permutation `σ`.
  obtain ⟨σ, hσ⟩ := exists_perm_of_coordinate_labels
    (fun (u : ComplexPoint U) j => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((u ≫ a.pair.openTorsor.eps).left.appTop (AffineSpace.coord S j)))
    labels₁ labels₂ (fun u => (coordinates₁ u).val) (fun u => (coordinates₂ u).val)
    hcoord₁ hcoord₂
  -- Obtain the constant torus twist `c` and isomorphism `α ≫ φ : Y₁ ≅ Y₂` intertwining `ev₁` and `ev₂`.
  let _ := hInt₁
  let _ := hProj₁
  let _ := hNoeth₁
  let _ := hFT₁
  let _ := hInt₂
  let _ := hProj₂
  let _ := hNoeth₂
  let _ := hFT₂
  let ρ : T ⟶ T := 𝟙 T
  obtain ⟨c, hev⟩ := stage_ev_eq_of_mixedEvaluationProduct Y T hT ρ n β a Y₁ Y₂
    cover₁ cover₂ rep₁ rep₂ hAss₁ hAss₂ hM hP₁ hP₂ br₁ br₂ yr₁ yr₂ ev₁ ev₂
    hMixChart₁ hMixChart₂ marks₁ marks₂
  let c' : ℂˣ := TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
    (ClosedPointAction.baseIso.hom ≫ c) ⟨0⟩
  have hc' : ∀ x : ComplexPoint Y.over, c' • x =
      lift c x ≫ ((ρ.hom.hom ▷ Y.over) ≫ ModObj.smul (M := (T).X) (X := Y.over)) := by
    intro x
    have h1 := hActY c x
    change c' • x = lift c x ≫ ModObj.smul (M := (T).X) (X := Y.over) at h1
    refine h1.trans ?_
    change lift c x ≫ ModObj.smul (M := (T).X) (X := Y.over) =
      lift c x ≫ ((𝟙 (T).X ▷ Y.over) ≫ ModObj.smul (M := (T).X) (X := Y.over))
    rw [id_whiskerRight, Category.id_comp]
  let φ : Y₁ ≅ Y₂ := (isAlgebraicAssociatedBundle_existsUnique_iso hAss₁ hAss₂).choose
  have hφ : cover₁ ≫ (Over.map B.hom).map φ.hom = cover₂ :=
    (isAlgebraicAssociatedBundle_existsUnique_iso hAss₁ hAss₂).choose_spec.1
  let α : Y₁ ≅ Y₁ := (letI : ModObj (T).X Y.over := Mod.scalarRestriction ρ.hom.hom Y.over
    (associatedBundle_smul_aut hAss₁ c).choose)
  have hψ : ∀ y : ComplexPoint ((Over.map B.hom).obj Y₁),
      eY₂ (Point.map ((Over.map B.hom).map (α.hom ≫ φ.hom)) y) =
        borelApproximationPerm (ComplexPoint Y.over) s σ
          (borelApproximationSmul (ComplexPoint Y.over) s c' (eY₁ y)) := by
    let _ : ModObj (T).X Y.over := Mod.scalarRestriction ρ.hom.hom Y.over
    have hα : cover₁ ≫ (Over.map B.hom).map α.hom =
        lift (fst U Y.over) (lift (toUnit (U ⊗ Y.over) ≫ c) (snd U Y.over) ≫
          γ[(T).X, Y.over]) ≫ cover₁ :=
      (associatedBundle_smul_aut hAss₁ c).choose_spec.1
    exact borelAssociatedBundleChart_eY_comp_smul hchart₁ hchart₂ α.hom φ.hom c c' hc' hα hφ σ hσ
  -- Now compare the two `finiteBorelDescendantCoefficient` values directly.
  let chart₁ := stage₁.charts
  let chart₂ := stage₂.charts
  let o₁ := stage₁.orientation
  let o₂ := stage₂.orientation
  let _ := stage₁.hausdorff
  let _ := stage₁.compact
  have hStage1_haus : stage₁.hausdorff = stage₂.hausdorff := Subsingleton.elim _ _
  have hStage1_comp : stage₁.compact = stage₂.compact := Subsingleton.elim _ _
  -- Helper: the inline pullback in `finiteBorelDescendantCoefficient` equals `ordinaryCohomologyPullback`.
  have hpull : ∀ {A C : TopCat.{0}} (f : A ⟶ C) (x : DirectSum ℕ (Hβ : C)),
      DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ : A)) (fun j =>
        (DirectSum.lof ℂ ℕ (Hβ : A) j).comp
          (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
            f.op).hom)) x =
      ordinaryCohomologyPullback ℂ f.hom x := by
    intro A C f x
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, hx₁, hx₂]
    | of j y =>
      rw [← DirectSum.lof_eq_of ℂ ℕ (Hβ : C) j y,
        Stack.ordinaryCohomologyPullback_lof ℂ f j y]
      refine (DirectSum.toModule_lof (M := Hβ : C) ℂ j y).trans ?_
      change DirectSum.lof ℂ ℕ (Hβ : A) j
          (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
            f.op).hom y) = _
      rw [TauCeti.singularCohomologyFunctor_map, Quiver.Hom.unop_op]
      rfl
  -- Compare initial virtual cycles and folded psi-capped cycles.
  have hinit :
      let m₁ := (r₀₁ : ℤ) - r₁₁
      let m₂ := (r₀₂ : ℤ) - r₁₂
      let hk₁ : m₁ + (s : ℤ) = (s : ℤ) + r₀₁ - r₁₁ := by omega
      let hk₂ : m₂ + (s : ℤ) = (s : ℤ) + r₀₂ - r₁₂ := by omega
      (⟨m₁ + s, (Equiv.ofBijective _ (hk₁.symm ▸ H₁.presentation.homotopy)).symm
          (closedSubstackFundamentalChowClass H₁.presentation.bundle H₁.presentation.bundleDM
            (H₁.presentation.cone.subcone.inverseImage H₁.presentation.quotient.left)
            (m₁ + s + r₁₁))⟩ : Σ t : ℤ, rationalChowGroup (a.mixed q).X t) =
        ⟨m₂ + s, (Equiv.ofBijective _ (hk₂.symm ▸ H₂.presentation.homotopy)).symm
          (closedSubstackFundamentalChowClass H₂.presentation.bundle H₂.presentation.bundleDM
            (H₂.presentation.cone.subcone.inverseImage H₂.presentation.quotient.left)
            (m₂ + s + r₁₂))⟩ := by
    intro m₁ m₂ hk₁ hk₂
    rw [coneWitness_homotopy_symm_eq_behrendFantechiVirtualClass hM smooth₁ f₁ E₁ H₁ (m₁ + s) hk₁,
      coneWitness_homotopy_symm_eq_behrendFantechiVirtualClass hM smooth₂ f₂ E₂ H₂ (m₂ + s) hk₂]
    have hsig : ∀ {k₁ k₂ a₁ a₂ : ℤ} (e₁ : a₁ = k₁) (e₂ : a₂ = k₂) (hd : a₁ = a₂)
        (z₁ : rationalChowGroup (a.mixed q).X a₁) (z₂ : rationalChowGroup (a.mixed q).X a₂),
        z₁ = rationalChowReindex hd.symm z₂ →
        (⟨k₁, rationalChowReindex e₁ z₁⟩ : Σ t : ℤ, rationalChowGroup (a.mixed q).X t) =
          ⟨k₂, rationalChowReindex e₂ z₂⟩ := by
      rintro _ _ _ _ rfl rfl rfl z₁ z₂ hz
      rw [hz, rationalChowReindex_rfl]
    exact hsig hk₁.symm hk₂.symm hdeg _ _ hvir
  have hpsi : ∀ (i : Fin n) (t : ℤ),
      (letI := inv₁ i; firstChernChowOperation (a.mixed q) hM
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (a.toQuotient q).left (lines₁ i).val)) t) =
      (letI := inv₂ i; firstChernChowOperation (a.mixed q) hM
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (a.toQuotient q).left (lines₂ i).val)) t) := by
    intro i t
    let _ := inv₁ i
    let _ := inv₂ i
    exact isStableMapQuotientMarkedLine_firstChernChowOperation_eq Y T hT n β ρ i (a.mixed q) hM
      (a.toQuotient q).left (lines₁ i).property (lines₂ i).property t
  let powers : List (Fin n) := (List.ofFn fun i : Fin n => List.replicate (k i) i).flatten
  have hcap :
      let m₁ := (r₀₁ : ℤ) - r₁₁
      let m₂ := (r₀₂ : ℤ) - r₁₂
      let hk₁ : m₁ + (s : ℤ) = (s : ℤ) + r₀₁ - r₁₁ := by omega
      let hk₂ : m₂ + (s : ℤ) = (s : ℤ) + r₀₂ - r₁₂ := by omega
      powers.foldl (fun (cycle : Σ t, rationalChowGroup (a.mixed q).X t) i =>
          ⟨cycle.1 - 1, (letI := inv₁ i; firstChernChowOperation (a.mixed q) hM
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (a.toQuotient q).left (lines₁ i).val)))
            cycle.1 cycle.2⟩)
        ⟨m₁ + s, (Equiv.ofBijective _ (hk₁.symm ▸ H₁.presentation.homotopy)).symm
          (closedSubstackFundamentalChowClass H₁.presentation.bundle H₁.presentation.bundleDM
            (H₁.presentation.cone.subcone.inverseImage H₁.presentation.quotient.left)
            (m₁ + s + r₁₁))⟩ =
      powers.foldl (fun (cycle : Σ t, rationalChowGroup (a.mixed q).X t) i =>
          ⟨cycle.1 - 1, (letI := inv₂ i; firstChernChowOperation (a.mixed q) hM
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (a.toQuotient q).left (lines₂ i).val)))
            cycle.1 cycle.2⟩)
        ⟨m₂ + s, (Equiv.ofBijective _ (hk₂.symm ▸ H₂.presentation.homotopy)).symm
          (closedSubstackFundamentalChowClass H₂.presentation.bundle H₂.presentation.bundleDM
            (H₂.presentation.cone.subcone.inverseImage H₂.presentation.quotient.left)
            (m₂ + s + r₁₂))⟩ :=
    foldl_psi_eq_of_eq _ _ hpsi powers _ _ hinit
  -- Unfold `finiteBorelDescendantCoefficient` on both sides and reduce to `stage_eval_virtualBorelPushforward_eq_of_smul`.
  unfold finiteBorelDescendantCoefficient
  by_cases hd : d₀ = 0 ∧ n < 3
  · rw [ite_eq_left hd, ite_eq_left hd]
  · rw [ite_eq_right hd, ite_eq_right hd]
    have hsum : ∀ F : ↥(Finset.univ : Finset PUnit.{1}) →
        DirectSum ℕ (fun j => ↥(Cohomology ℂ (borelApproximation PUnit.{1} s) j)),
        (∑ x, F x) = F ⟨PUnit.unit, Finset.mem_univ _⟩ := fun F => by simp
    rw [hsum, hsum]
    dsimp only [FiniteBorelDescendantStage.reindex]
    rw [hstage₁, hstage₂]
    dsimp only [stableMapFiniteBorelStage]
    -- Replace both inline pullbacks with `ordinaryCohomologyPullback`.
    have hIns₁ : (List.ofFn fun i =>
        DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ : TopCat.of (ComplexPoint
          ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₁)))))
          (fun j => (DirectSum.lof ℂ ℕ (Hβ : TopCat.of (ComplexPoint
            ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₁)))) j).comp
            (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
              ((geometricBorelEvaluationProjections s n B Y₁ eB₁ eY₁).2 i).op).hom)) (gamma i)).prod =
      (List.ofFn fun i => ordinaryCohomologyPullback ℂ
        ((geometricBorelEvaluationProjections s n B Y₁ eB₁ eY₁).2 i).hom (gamma i)).prod := by
      apply congrArg List.prod
      apply congrArg List.ofFn
      funext i
      exact hpull _ (gamma i)
    have hIns₂ : (List.ofFn fun i =>
        DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ : TopCat.of (ComplexPoint
          ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₂)))))
          (fun j => (DirectSum.lof ℂ ℕ (Hβ : TopCat.of (ComplexPoint
            ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₂)))) j).comp
            (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
              ((geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).2 i).op).hom)) (gamma i)).prod =
      (List.ofFn fun i => ordinaryCohomologyPullback ℂ
        ((geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).2 i).hom (gamma i)).prod := by
      apply congrArg List.prod
      apply congrArg List.ofFn
      funext i
      exact hpull _ (gamma i)
    rw [hIns₁, hIns₂]
    -- Rewrite the second capped cycle to the first using `hcap`.
    let C1 : Σ t : ℤ, rationalChowGroup (a.mixed q).X t :=
      powers.foldl (fun (cycle : Σ t, rationalChowGroup (a.mixed q).X t) i =>
          ⟨cycle.1 - 1, (letI := inv₁ i; firstChernChowOperation (a.mixed q) hM
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (a.toQuotient q).left (lines₁ i).val)))
            cycle.1 cycle.2⟩)
        ⟨((r₀₁ : ℤ) - r₁₁) + s, (Equiv.ofBijective _ ((show ((r₀₁ : ℤ) - r₁₁) + (s : ℤ) =
            (s : ℤ) + r₀₁ - r₁₁ by omega).symm ▸ H₁.presentation.homotopy)).symm
          (closedSubstackFundamentalChowClass H₁.presentation.bundle H₁.presentation.bundleDM
            (H₁.presentation.cone.subcone.inverseImage H₁.presentation.quotient.left)
            (((r₀₁ : ℤ) - r₁₁) + s + r₁₁))⟩
    let C2 : Σ t : ℤ, rationalChowGroup (a.mixed q).X t :=
      powers.foldl (fun (cycle : Σ t, rationalChowGroup (a.mixed q).X t) i =>
          ⟨cycle.1 - 1, (letI := inv₂ i; firstChernChowOperation (a.mixed q) hM
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (a.toQuotient q).left (lines₂ i).val)))
            cycle.1 cycle.2⟩)
        ⟨((r₀₂ : ℤ) - r₁₂) + s, (Equiv.ofBijective _ ((show ((r₀₂ : ℤ) - r₁₂) + (s : ℤ) =
            (s : ℤ) + r₀₂ - r₁₂ by omega).symm ▸ H₂.presentation.homotopy)).symm
          (closedSubstackFundamentalChowClass H₂.presentation.bundle H₂.presentation.bundleDM
            (H₂.presentation.cone.subcone.inverseImage H₂.presentation.quotient.left)
            (((r₀₂ : ℤ) - r₁₂) + s + r₁₂))⟩
    have hCeq : C1 = C2 := hcap
    change (if ht : 0 ≤ C1.1 then
        let t := C1.1.toNat
        let hcast : (t : ℤ) = C1.1 := Int.toNat_of_nonneg ht
        let pushed := chowProperPushforward ℂ (t : ℤ) hM hP₁ ev₁ marks₁.2.2.2.1 (hcast.symm ▸ C1.2)
        let e := (exists_addEquiv_chowGroup_schemeStack ℂ
          ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₁)).left (t : ℤ)).choose
        let z := projectiveCycleClass ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₁)) (t : ℤ)
          ((e.toIntLinearEquiv.toLinearMap.baseChange ℚ) pushed)
        @virtualBorelPushforward ℂ _
          (TopCat.of (ComplexPoint ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₁))))
          (borelApproximation PUnit.{1} s) _ _ (2 * s) (2 * t) chart₁ _ o₁
          (geometricBorelEvaluationProjections s n B Y₁ eB₁ eY₁).1
          (qToCHomology _ (2 * t) z)
          ((List.ofFn fun i => ordinaryCohomologyPullback ℂ
            ((geometricBorelEvaluationProjections s n B Y₁ eB₁ eY₁).2 i).hom (gamma i)).prod)
      else 0) =
      (if ht : 0 ≤ C2.1 then
        let t := C2.1.toNat
        let hcast : (t : ℤ) = C2.1 := Int.toNat_of_nonneg ht
        let pushed := chowProperPushforward ℂ (t : ℤ) hM hP₂ ev₂ marks₂.2.2.2.1 (hcast.symm ▸ C2.2)
        let e := (exists_addEquiv_chowGroup_schemeStack ℂ
          ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₂)).left (t : ℤ)).choose
        let z := projectiveCycleClass ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₂)) (t : ℤ)
          ((e.toIntLinearEquiv.toLinearMap.baseChange ℚ) pushed)
        @virtualBorelPushforward ℂ _
          (TopCat.of (ComplexPoint ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₂))))
          (borelApproximation PUnit.{1} s) _ _ (2 * s) (2 * t) chart₂ _ o₂
          (geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).1
          (qToCHomology _ (2 * t) z)
          ((List.ofFn fun i => ordinaryCohomologyPullback ℂ
            ((geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).2 i).hom (gamma i)).prod)
      else 0)
    rw [← hCeq]
    split_ifs with ht
    · exact (stage_eval_virtualBorelPushforward_eq_of_smul (s := s) (n := n) (t := C1.1.toNat)
        hchart₁ hchart₂ (α.hom ≫ φ.hom) σ c' hσ hψ chart₁ chart₂ o₁ o₂ ho₁ ho₂
        (a.mixed q) hM hP₁ hP₂ ev₁ marks₁.2.2.2.1 ev₂ marks₂.2.2.2.1 hev
        ((Int.toNat_of_nonneg ht).symm ▸ C1.2) gamma).symm
    · rfl

end HodgeAtoms
