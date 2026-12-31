module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
public import Mathlib.CategoryTheory.Action.Concrete
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj.masterExceptionalProj_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.exceptional_hyperplane_fixed_center_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.exceptional_slice_center_self_intersection
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.api.singularCohomologyCupPower_succ
public import Mathlib.CategoryTheory.Monoidal.Ring
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver

@[expose] public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj DirectSum

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "E[" X "," I "]" => (C[X,I]).exceptionalDivisor
local notation "D̂[" X "," I "]" => Over.mk ((E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- The actual fixed-center section factors through the exceptional divisor:
the zero section `σ : Z → D̂` composed with the exceptional inclusion is the
fixed inclusion `i_Z : Z → W`, the exceptional projection `π : D̂ → Z` composed
with `σ` is the identity, both maps are equivariant on complex points, and hence
the Borel projection composition along `σ` then `π` at every stage is the finite
model projection of the center. -/
theorem exceptionalCenterSectionFactorization
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData) [ConnectedSpace I.subscheme]
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    ∃ σ : Z[X,I] ⟶ D̂[X,I], ∃ π : D̂[X,I] ⟶ Z[X,I],
      σ.left = g.zeroSection ∧
      π.left = ((C[X,I]).comapIso (C[X,I]).blowUpπ).hom ≫
        Limits.pullback.snd (C[X,I]).blowUpπ (C[X,I]).subschemeι ≫ g.centerIso.hom ∧
      σ ≫ π = 𝟙 _ ∧
      σ ≫ masterBlowupExceptionalι X I = g.centerComponent ∧
      (∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
        Point.continuousMap σ (t • z) = t • Point.continuousMap σ z) ∧
      (∀ (t : ℂˣ) (y : ComplexPoint D̂[X,I]),
        Point.continuousMap π (t • y) = t • Point.continuousMap π y) ∧
      ∀ (hσT : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
          Point.continuousMap σ (t • z) = t • Point.continuousMap σ z)
        (hπT : ∀ (t : ℂˣ) (y : ComplexPoint D̂[X,I]),
          Point.continuousMap π (t • y) = t • Point.continuousMap π y) (k : ℕ),
        borelApproximationMap (Point.continuousMap σ) hσT k ≫
            borelApproximationMap (Point.continuousMap π) hπT k ≫
            finiteModelProjection (ComplexPoint Z[X,I]) (fun _ _ => rfl) k =
          finiteModelProjection (ComplexPoint Z[X,I]) (fun _ _ => rfl) k := by
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul D̂[X,I]
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  let φhat : W[X,I] ⟶ X ⊗ Pline := masterBlowupBlowdown X I
  let φ : W[X,I] ⟶ X := φhat ≫ fst X Pline
  let j : D̂[X,I] ⟶ W[X,I] := masterBlowupExceptionalι X I
  let iZ : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
  let πScheme : (E[X,I]).subscheme ⟶ I.subscheme :=
    ((C[X,I]).comapIso (C[X,I]).blowUpπ).hom ≫
      Limits.pullback.snd (C[X,I]).blowUpπ (C[X,I]).subschemeι ≫ g.centerIso.hom
  have centerOver : g.centerIso.hom ≫ I.subschemeι =
      (C[X,I]).subschemeι ≫ (fst X Pline).left := by
    have he : (lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (0 : Fin 2))).left ≫
        (fst X Pline).left = 𝟙 X.left := by
      rw [← Over.comp_left, lift_fst, Over.id_left]
    simpa only [Category.assoc, he, Category.comp_id] using
      congrArg (fun u => u ≫ (fst X Pline).left) g.centerIso_over
  have projectionOver : πScheme ≫ I.subschemeι = j.left ≫ φ.left := by
    let e := ((C[X,I]).comapIso (C[X,I]).blowUpπ).hom
    let sndC := Limits.pullback.snd (C[X,I]).blowUpπ (C[X,I]).subschemeι
    let fstC := Limits.pullback.fst (C[X,I]).blowUpπ (C[X,I]).subschemeι
    let p := (fst X Pline).left
    have hs : sndC ≫ g.centerIso.hom ≫ I.subschemeι =
        fstC ≫ (C[X,I]).blowUpπ ≫ p := by
      rw [centerOver]
      dsimp only [sndC, fstC]
      rw [Limits.pullback.condition_assoc]
    have hassoc : πScheme ≫ I.subschemeι = e ≫ sndC ≫ g.centerIso.hom ≫ I.subschemeι := by
      change (e ≫ sndC ≫ g.centerIso.hom) ≫ I.subschemeι = _
      simp only [Category.assoc]
    rw [hassoc, hs, ← Category.assoc e fstC]
    have hef : e ≫ fstC = (E[X,I]).subschemeι :=
      (C[X,I]).comapIso_hom_fst (C[X,I]).blowUpπ
    rw [hef]
    change (E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ p = j.left ≫ φhat.left ≫ p
    simp [j, φhat, masterBlowupExceptionalι_left, masterBlowupBlowdown_left]
  let π : D̂[X,I] ⟶ Z[X,I] := Over.homMk πScheme (by
    change πScheme ≫ I.subschemeι ≫ X.hom = (D̂[X,I]).hom
    rw [← Category.assoc, projectionOver, Category.assoc, φ.w, j.w])
  letI : MulAction ℂˣ (ComplexPoint X) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint X) := ⟨continuous_snd⟩
  have hφ : ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]), Point.continuousMap φ (t • w) =
      t • Point.continuousMap φ w := by
    let lineAction := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    let a := projectiveLineScalingProductAction X lineAction
    intro t w
    change Point.map φ (t • w) = Point.map φ w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
      φhat ≫ fst X Pline = w ≫ φhat ≫ fst X Pline
    have he : g.action.smul ≫ φhat = ((T).X ◁ φhat) ≫ a.smul :=
      (g.blowdown_equivariant).smul_hom
    have ha : a.smul ≫ fst X Pline = snd (T).X (X ⊗ Pline) ≫ fst X Pline := by
      change projectiveLineScalingProductMorphism X lineAction ≫ fst X Pline = _
      rw [projectiveLineScalingProductMorphism_def]
      exact lift_fst _ _
    calc
      _ = lift (ClosedPointAction.pointsEquiv.symm t) w ≫
          (g.action.smul ≫ φhat) ≫ fst X Pline := by simp only [Category.assoc]
      _ = _ := by
        rw [he]
        simp only [Category.assoc, ha, whiskerLeft_snd_assoc, lift_snd_assoc]
  have hπ : ∀ (t : ℂˣ) (y : ComplexPoint D̂[X,I]), Point.continuousMap π (t • y) =
      t • Point.continuousMap π y := by
    intro t y
    have hi : π ≫ iZ = j ≫ φ := by
      apply Over.OverMorphism.ext
      exact projectionOver
    apply Over.OverMorphism.ext
    apply (cancel_mono I.subschemeι).1
    change ((Point.map π (t • y)) ≫ iZ).left = ((Point.map π y) ≫ iZ).left
    change (((t • y) ≫ π) ≫ iZ).left = ((y ≫ π) ≫ iZ).left
    simp only [Category.assoc, hi]
    change (Point.continuousMap φ (Point.continuousMap j (t • y))).left =
      (Point.continuousMap φ (Point.continuousMap j y)).left
    rw [h.analyticInclusion_equivariant, hφ]
    rfl
  let σ : Z[X,I] ⟶ D̂[X,I] := Over.homMk g.zeroSection (by
    change g.zeroSection ≫ (E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫
        (X ⊗ Pline).hom = (Z[X,I]).hom
    rw [← Category.assoc, ← Category.assoc, ← g.center_eq]
    change (g.centerComponent.left ≫ eqToHom (masterBlowup_left X I)) ≫
        (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom = (Z[X,I]).hom
    have hw : eqToHom (masterBlowup_left X I) ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom =
        (W[X,I]).hom := by
      rw [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc]
    rw [Category.assoc, hw]
    exact g.centerComponent.w)
  have hσeq : σ ≫ j = g.centerComponent := by
    apply Over.OverMorphism.ext
    change g.zeroSection ≫ j.left = g.centerComponent.left
    rw [show j.left = (E[X,I]).subschemeι ≫ eqToHom (masterBlowup_left X I).symm from
      masterBlowupExceptionalι_left X I, ← Category.assoc, ← g.center_eq]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hcenter : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
      Point.continuousMap g.centerComponent (t • z) =
        t • Point.continuousMap g.centerComponent z :=
    masterFixedInclusion_equivariant g coprod.inr (iF := g.centerComponent) (by simp)
  have hmonoLeft : Mono j.left := by
    change Mono (masterBlowupExceptionalι X I).left
    rw [masterBlowupExceptionalι_left]
    infer_instance
  have hmono : Mono j := Over.mono_of_mono_left j
  have hσpoint (z : ComplexPoint Z[X,I]) :
      Point.continuousMap j (Point.continuousMap σ z) =
        Point.continuousMap g.centerComponent z := by
    change (z ≫ σ) ≫ j = z ≫ g.centerComponent
    rw [Category.assoc, hσeq]
  have hσT : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
      Point.continuousMap σ (t • z) = t • Point.continuousMap σ z := by
    intro t z
    apply (cancel_mono j).mp
    exact (hσpoint (t • z)).trans ((hcenter t z).trans
      ((congrArg (t • ·) (hσpoint z).symm).trans
        (h.analyticInclusion_equivariant t (Point.continuousMap σ z)).symm))
  have hσπ : σ ≫ π = 𝟙 _ := by
    apply Over.OverMorphism.ext
    change g.zeroSection ≫ πScheme = 𝟙 I.subscheme
    have hπeq : πScheme = g.deformationExceptional.hom ≫
        @Scheme.Modules.projectiveBundleπ _ _ g.sumQC := by
      have h1 : πScheme = (masterExceptionalProj (X ⊗ Pline) (C[X,I])).left ≫
          g.centerIso.hom := by
        show ((C[X,I]).comapIso (C[X,I]).blowUpπ).hom ≫
            Limits.pullback.snd (C[X,I]).blowUpπ (C[X,I]).subschemeι ≫ g.centerIso.hom =
          (masterExceptionalProj (X ⊗ Pline) (C[X,I])).left ≫ g.centerIso.hom
        rw [masterExceptionalProj_left]
        exact (Category.assoc _ _ _).symm
      rw [h1, ← g.deformationExceptional_over]
    have hz := g.zeroSection_trivial_summand
    dsimp only at hz
    letI := g.unitProjectiveBundle
    rw [hπeq, ← Category.assoc, hz, Category.assoc,
      AlgebraicGeometry.Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ,
      Category.comp_id, IsIso.inv_hom_id]
  refine ⟨σ, π, rfl, rfl, hσπ, hσeq, hσT, hπ, ?_⟩
  intro hσT' hπT' k
  apply TopCat.ext
  intro x
  refine Quotient.inductionOn x fun p => ?_
  change TauCeti.MulAction.orbitRelQuotientLift Prod.snd _
      (borelApproximationMap (Point.continuousMap π) hπT' k
        (borelApproximationMap (Point.continuousMap σ) hσT' k
          (TauCeti.BalancedProduct.mk ℂˣ p.1 p.2))) =
    TauCeti.MulAction.orbitRelQuotientLift Prod.snd _
      (TauCeti.BalancedProduct.mk ℂˣ p.1 p.2)
  rw [borelApproximationMap_mk, borelApproximationMap_mk]
  change TauCeti.MulAction.orbitRelQuotientLift Prod.snd _
      (Quotient.mk (MulAction.orbitRel ℂˣ _) _) =
    TauCeti.MulAction.orbitRelQuotientLift Prod.snd _
      (Quotient.mk (MulAction.orbitRel ℂˣ _) _)
  rw [TauCeti.MulAction.orbitRelQuotientLift_mk, TauCeti.MulAction.orbitRelQuotientLift_mk]
  change (p.2 ≫ σ) ≫ π = p.2 ≫ 𝟙 _
  rw [Category.assoc, hσπ, Category.comp_id]

/-- The exceptional basis classes restrict to the corresponding equivariant classes on the
fixed center, with the prescribed power of the equivariant parameter. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction"]
theorem exceptionalFixedPointRestriction
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData) [ConnectedSpace I.subscheme]
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I]))) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    let c := actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
    ∀ q (l : Fin (r - 1)) (m : ιZ q),
      let k := 2 * l.val + q + 2
      let Center := ComplexPoint Z[X,I]
      let fixedPointProperty :
          ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
            t • Point.map g.centerComponent z = Point.map g.centerComponent z := by
        intro t z
        let incl : Z[X,I] ⟶ (X ⨿ Bl[X,I]) ⨿ Z[X,I] := coprod.inr
        let components := coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent
        have hclosed : IsClosedImmersion components.left := g.fixed_closed
        have hmono : Mono components := Over.mono_of_mono_left components
        have hincl : incl ≫ components = g.centerComponent := by
          simp [incl, components]
        have hfixed := (g.fixed_universal (Z[X,I]) g.centerComponent).mpr
          ⟨incl, hincl, fun f hf => (cancel_mono components).mp (hf.trans hincl.symm)⟩
        change (Grp.X T ◁ g.centerComponent) ≫
            ModObj.smul (M := Grp.X T) (X := W[X,I]) =
          snd (Grp.X T) (Z[X,I]) ≫ g.centerComponent at hfixed
        change lift (ClosedPointAction.pointsEquiv.symm t)
            (z ≫ g.centerComponent) ≫
              ModObj.smul (M := Grp.X T) (X := W[X,I]) = z ≫ g.centerComponent
        simpa only [Category.assoc, lift_whiskerLeft_assoc, lift_snd_assoc] using
          congrArg (fun f => lift (ClosedPointAction.pointsEquiv.symm t) z ≫ f) hfixed
      letI : MulAction ℂˣ Center :=
        { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
      letI : ContinuousSMul ℂˣ Center := ⟨continuous_snd⟩
      let fixedMap := Point.continuousMap g.centerComponent
      let fixedMapEquivariant :
          ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
            fixedMap (t • z) = t • fixedMap z := by
        intro t z
        change Point.map g.centerComponent z = t • Point.map g.centerComponent z
        exact (fixedPointProperty t z).symm
      
      let B := HodgeAtoms.borelApproximation Center k
      let htriv : ∀ (t : ℂˣ) (z : Center), t • z = z := fun _ _ => rfl
      let pCenter := HodgeAtoms.finiteModelProjection Center htriv k
      let pProjective := HodgeAtoms.finiteModelProjectiveProjection Center k
      let lambda : Hℂ B 2 :=
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom pProjective) 2).hom
          (HodgeAtoms.weightOneChernClass k)
      let phi : Hℂ B q :=
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) pCenter q).hom (bZ q m)
      let lambdaPower := (HodgeAtoms.singularCohomologyCupPower B lambda).val (l.val + 1)
      let expected := B.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * (l.val + 1)) q k (by omega)
        lambdaPower phi
      ConcreteCategory.hom
          (borelRestriction (ModuleCat.of ℂ ℂ) fixedMap fixedMapEquivariant k)
          (c.2.1 q l m) = ((-1 : ℂ) ^ l.val) • expected := by
  obtain ⟨σ, π, -, -, -, hσeq, hσT, -, -⟩ :=
    exceptionalCenterSectionFactorization X hX I r hr hcodim g h
  intro c q l m k Center fixedPointProperty fixedMap fixedMapEquivariant B htriv pCenter
    pProjective lambda phi lambdaPower expected
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul D̂[X,I]
  letI : MulAction ℂˣ Center :=
    { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ Center := ⟨continuous_snd⟩
  have hk : 2 ≤ k := by omega
  have hσT' : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
      Point.continuousMap σ (t • z) = t • Point.continuousMap σ z :=
    fun t z => hσT t z
  let pσ : Hℂ B 2 :=
    (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Center 2 k hk).symm
      ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap σ) hσT' 2).hom h.pHat)
  have hWeight : pσ = -lambda :=
    exceptionalHyperplaneFixedCenterWeight g h σ hσeq hσT' k hk
  have hSelf : ConcreteCategory.hom
        (borelRestriction (ModuleCat.of ℂ ℂ) fixedMap fixedMapEquivariant k)
        (c.2.1 q l m) =
      -(B.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * (l.val + 1)) q k (by omega)
        ((singularCohomologyCupPower B pσ).val (l.val + 1)) phi) :=
    exceptionalSliceCenterSelfIntersection X hX I r hr hcodim g h bX bZ hUnitX hUnitZ σ
      hσeq hσT' fixedMapEquivariant q l m
  have negPower (a : ℕ) : (singularCohomologyCupPower B (-lambda)).val a =
      ((-1 : ℂ) ^ a) • (singularCohomologyCupPower B lambda).val a := by
    induction a with
    | zero =>
      rw [(singularCohomologyCupPower B (-lambda)).property.1,
        (singularCohomologyCupPower B lambda).property.1, pow_zero, one_smul]
    | succ a ih =>
      simp only [singularCohomologyCupPower_succ, ih, map_smul, LinearMap.smul_apply, map_neg,
        pow_succ, mul_neg, mul_one, neg_smul]
  have hp := (congrArg (fun u : Hℂ B 2 =>
    (singularCohomologyCupPower B u).val (l.val + 1)) hWeight).trans (negPower (l.val + 1))
  apply hSelf.trans
  calc
    _ = -(B.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * (l.val + 1)) q k (by omega)
          (((-1 : ℂ) ^ (l.val + 1)) • lambdaPower) phi) := by
      rw [hp]
    _ = ((-1 : ℂ) ^ l.val) • expected := by
      rw [map_smul, LinearMap.smul_apply, pow_succ, mul_neg, mul_one, neg_smul, neg_neg]

end HodgeAtoms
