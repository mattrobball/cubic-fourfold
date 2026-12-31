module

import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
import all HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.api
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.component_api.api
import HodgeAtoms.Nodes.«def».iritani.master_fixed_components_disjoint
import HodgeAtoms.Nodes.«def».iritani_z_times_p1_strict_transform_closed_immersion.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.hfactor
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.hsnd

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- The first component of `masterBorelSupportGysin` (Gysin pushforward from the special fixed
component `X̃ = Bl_Z X`) restricts to zero on the disjoint fixed components `X` and `Z`. -/
theorem masterBorelSupportGysin_fst_restriction_eq_zero
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    let W := W[X,I]
    let Xt := Bl[X,I]
    let Z := Z[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
    ∀ q : BorelCohomologyRing (ComplexPoint Xt) ℂ,
      (masterBorelRestriction (R := ℂ) X I g
        ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).1 q)).1 = 0 ∧
      (masterBorelRestriction (R := ℂ) X I g
        ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).1 q)).2.1 = 0 := by
  dsimp only
  intro q
  let W := W[X,I]
  let Xt := Bl[X,I]
  let Z := Z[X,I]
  let := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let := complexPoint_continuousSMul W
  let : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  let := trivialTorusAction_continuousSMul (ComplexPoint X)
  let : MulAction ℂˣ (ComplexPoint Xt) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
  let := trivialTorusAction_continuousSMul (ComplexPoint Xt)
  let : MulAction ℂˣ (ComplexPoint Z) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
  let := trivialTorusAction_continuousSMul (ComplexPoint Z)
  let R : CommRingCat.{0} := CommRingCat.of (ℂ × ℂ)
  let diag : CommRingCat.of ℂ ⟶ R := CommRingCat.ofHom (RingHom.prod (RingHom.id ℂ) (RingHom.id ℂ))
  let p₁ : R ⟶ CommRingCat.of ℂ := CommRingCat.ofHom (RingHom.fst ℂ ℂ)
  let p₂ : R ⟶ CommRingCat.of ℂ := CommRingCat.ofHom (RingHom.snd ℂ ℂ)
  have hp₁ : Spec.map p₁ ≫ Spec.map diag = 𝟙 S := by
    rw [← Spec.map_comp]
    have : diag ≫ p₁ = 𝟙 (CommRingCat.of ℂ) := by ext x; rfl
    rw [this, Spec.map_id]
  have hp₂ : Spec.map p₂ ≫ Spec.map diag = 𝟙 S := by
    rw [← Spec.map_comp]
    have : diag ≫ p₂ = 𝟙 (CommRingCat.of ℂ) := by ext x; rfl
    rw [this, Spec.map_id]
  have hne : Spec.map p₁ ≠ Spec.map p₂ := by
    intro h
    have h' : p₁ = p₂ := Opposite.op_injective (Spec.fullyFaithful.map_injective h)
    have hval := congrArg (fun f : R ⟶ CommRingCat.of ℂ => f.hom (1, 0)) h'
    change (1 : ℂ) = 0 at hval
    exact one_ne_zero hval
  let Q : Over S := Over.mk (Spec.map diag)
  have hcoprodDisj : ∀ {A B : Over S} (a : ComplexPoint A) (b : ComplexPoint B),
      a ≫ (coprod.inl : A ⟶ A ⨿ B) ≠ b ≫ (coprod.inr : B ⟶ A ⨿ B) := by
    intro A B a b heq
    let mA : A ⟶ Q := Over.homMk (A.hom ≫ Spec.map p₁) (by
      change (A.hom ≫ Spec.map p₁) ≫ Spec.map diag = A.hom
      rw [Category.assoc, hp₁, Category.comp_id])
    let mB : B ⟶ Q := Over.homMk (B.hom ≫ Spec.map p₂) (by
      change (B.hom ≫ Spec.map p₂) ≫ Spec.map diag = B.hom
      rw [Category.assoc, hp₂, Category.comp_id])
    have hcomp : a ≫ mA = b ≫ mB := by
      simpa [Category.assoc] using congrArg (· ≫ coprod.desc mA mB) heq
    have hleft := congrArg CommaMorphism.left hcomp
    have ha : a.left ≫ A.hom = 𝟙 S := Over.w a
    have hb : b.left ≫ B.hom = 𝟙 S := Over.w b
    change a.left ≫ (A.hom ≫ Spec.map p₁) = b.left ≫ (B.hom ≫ Spec.map p₂) at hleft
    simp only [← Category.assoc, ha, hb] at hleft
    exact hne hleft
  let components := coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent
  have : IsClosedImmersion components.left := g.fixed_closed
  have : Mono components := Over.mono_of_mono_left components
  have hdisjX : Disjoint (Set.range (Point.continuousMap g.special))
      (Set.range (Point.continuousMap g.infinityComponent)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have heq : b ≫ g.infinityComponent = a ≫ g.special := hb
    have h1 : (b ≫ coprod.inl ≫ coprod.inl) ≫ components = (a ≫ coprod.inr ≫ coprod.inl) ≫ components := by
      simpa [components, Category.assoc] using heq
    have h2 : b ≫ coprod.inl ≫ coprod.inl = a ≫ coprod.inr ≫ coprod.inl :=
      (cancel_mono components).1 h1
    let mX : X ⟶ Q := Over.homMk (X.hom ≫ Spec.map p₁) (by
      change (X.hom ≫ Spec.map p₁) ≫ Spec.map diag = X.hom
      rw [Category.assoc, hp₁, Category.comp_id])
    let mXt : Bl[X,I] ⟶ Q := Over.homMk ((Bl[X,I]).hom ≫ Spec.map p₂) (by
      change ((Bl[X,I]).hom ≫ Spec.map p₂) ≫ Spec.map diag = (Bl[X,I]).hom
      rw [Category.assoc, hp₂, Category.comp_id])
    let mZ : Z[X,I] ⟶ Q := Over.homMk ((Z[X,I]).hom ≫ Spec.map p₁) (by
      change ((Z[X,I]).hom ≫ Spec.map p₁) ≫ Spec.map diag = (Z[X,I]).hom
      rw [Category.assoc, hp₁, Category.comp_id])
    let test := coprod.desc (coprod.desc mX mXt) mZ
    have hcomp : b ≫ mX = a ≫ mXt := by
      have h3 := congrArg (· ≫ test) h2
      simpa [test, Category.assoc] using h3
    have hleft := congrArg CommaMorphism.left hcomp
    have ha : a.left ≫ (Bl[X,I]).hom = 𝟙 S := Over.w a
    have hb' : b.left ≫ X.hom = 𝟙 S := Over.w b
    change b.left ≫ (X.hom ≫ Spec.map p₁) = a.left ≫ ((Bl[X,I]).hom ≫ Spec.map p₂) at hleft
    simp only [← Category.assoc, hb', ha] at hleft
    exact hne hleft
  have hdisjZ : Disjoint (Set.range (Point.continuousMap g.special))
      (Set.range (Point.continuousMap g.centerComponent)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have heq : a ≫ g.special = b ≫ g.centerComponent := hb.symm
    have h1 : (a ≫ coprod.inr ≫ coprod.inl) ≫ components = (b ≫ coprod.inr) ≫ components := by
      simpa [components, Category.assoc] using heq
    have h2 : (a ≫ (coprod.inr : Bl[X,I] ⟶ X ⨿ Bl[X,I])) ≫ coprod.inl = b ≫ coprod.inr := by
      simpa [Category.assoc] using (cancel_mono components).1 h1
    exact hcoprodDisj (a ≫ (coprod.inr : Bl[X,I] ⟶ X ⨿ Bl[X,I])) b h2
  let H := masterBorelSupportCharts X I r hr hcodim g
  let d := H.choose
  have hData := H.choose_spec.choose_spec.choose_spec
  let smooth := hData.2.2
  let := smooth.choose
  let := smooth.choose_spec.choose
  let := smooth.choose_spec.choose_spec.choose
  let := smooth.choose_spec.choose_spec.choose_spec.choose
  have hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
  have hXchart := hCharts.1
  have hXtchart := hCharts.2.1
  have hWchart := hCharts.2.2.2
  have hclosedX : ∀ s, IsClosed (Set.range (borelApproximationMap (Point.continuousMap g.infinityComponent)
      (masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl) (iF := g.infinityComponent) (by simp)) s)) := by
    intro s
    let : CompactSpace (borelApproximation (ComplexPoint X) s) := (hXchart s).choose_spec.choose
    let : T2Space (borelApproximation (ComplexPoint W) s) := (hWchart s).choose
    exact (isCompact_range (borelApproximationMap _ _ s).hom.continuous).isClosed
  have hclosedZ : ∀ s, IsClosed (Set.range (borelApproximationMap (Point.continuousMap g.centerComponent)
      (masterFixedInclusion_equivariant g coprod.inr (iF := g.centerComponent) (by simp)) s)) := by
    intro s
    let : CompactSpace (ComplexPoint X) := IsProjective.complexPoint_compactSpace (X := X)
    let inclZ : Z ⟶ X := Over.homMk I.subschemeι rfl
    have : IsClosedImmersion inclZ.left := show IsClosedImmersion I.subschemeι from inferInstance
    let : CompactSpace (ComplexPoint Z) :=
      (ComplexPoint.isClosedEmbedding_map_of_closedImmersion inclZ).compactSpace
    have hcompZ : CompactSpace (borelApproximation (ComplexPoint Z) s) := by
      let sph := Metric.sphere (0 : Fin (s + 1) → ℂ) 1
      have hsph : CompactSpace sph := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
      let φ : sph × ComplexPoint Z → borelApproximation (ComplexPoint Z) s :=
        fun p => TauCeti.BalancedProduct.mk ℂˣ ⟨p.1.1, by
          intro h0
          have hmem := p.1.2
          simp [sph, h0] at hmem⟩ p.2
      have hcont : Continuous φ := by
        refine continuous_quotient_mk'.comp ?_
        exact Continuous.prodMk (continuous_subtypeVal.comp continuous_fst |>.subtype_mk _) continuous_snd
      have hsurj : Function.Surjective φ := by
        intro x
        refine Quotient.inductionOn x fun ⟨e, z⟩ => ?_
        have hne : ‖e.1‖ ≠ 0 := norm_ne_zero_iff.mpr e.2
        let u : ℂˣ := Units.mk0 ((‖e.1‖ : ℂ)) (Complex.ofReal_ne_zero.mpr hne)
        refine ⟨(⟨u⁻¹ • e.1, by
          simp only [sph, Metric.mem_sphere, dist_zero_right, Units.smul_def]
          rw [norm_smul, Units.val_inv_eq_inv_val]
          change ‖((‖e.1‖ : ℂ))⁻¹‖ * ‖e.1‖ = 1
          simp [hne]⟩, u⁻¹ • z), ?_⟩
        change Quotient.mk (MulAction.orbitRel ℂˣ _) _ = Quotient.mk (MulAction.orbitRel ℂˣ _) _
        exact Quotient.sound ⟨u⁻¹, rfl⟩
      exact hsurj.compactSpace hcont
    let : T2Space (borelApproximation (ComplexPoint W) s) := (hWchart s).choose
    exact (isCompact_range (borelApproximationMap _ _ s).hom.continuous).isClosed
  have hres := masterBorelRestriction_apply (R := ℂ) X I g
    ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).1 q)
  constructor
  · refine (congrArg Prod.fst hres).trans ?_
    exact finiteBorelComplexGysin_pullback_eq_zero_of_disjoint (d + r)
      (Point.continuousMap g.special) _ hXtchart hWchart
      (Point.continuousMap g.infinityComponent) _ hdisjX hclosedX q
  · refine (congrArg (fun x => x.2.1) hres).trans ?_
    exact finiteBorelComplexGysin_pullback_eq_zero_of_disjoint (d + r)
      (Point.continuousMap g.special) _ hXtchart hWchart
      (Point.continuousMap g.centerComponent) _ hdisjZ hclosedZ q

/-- The infinity Gysin component of `masterBorelSupportGysin` sends homogeneous
classes to homogeneous classes of degree shifted by two. -/
theorem masterBorelSupportGysin_snd_fst_lof {R : Type} [CommRing R]
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    let W := W[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    ∀ (j : ℕ) (a : borelCohomology (ModuleCat.of R R) (ComplexPoint X) j),
      ∃ ξ : borelCohomology (ModuleCat.of R R) (ComplexPoint W) (j + 2),
        ((masterBorelSupportGysin (R := R) X I r hr hcodim g).2.1)
            (DirectSum.lof R ℕ _ j a) = DirectSum.lof R ℕ _ (j + 2) ξ := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  dsimp only
  intro j a
  let H := masterBorelSupportCharts X I r hr hcodim g
  let d := H.choose
  have hData := H.choose_spec.choose_spec.choose_spec
  let smooth := hData.2.2
  letI := smooth.choose
  letI := smooth.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose_spec.choose
  have hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
  have hX := hCharts.1
  have hW := hCharts.2.2.2
  obtain ⟨ξ', hξ'⟩ := finiteBorelComplexGysin_lof (d + r) (d + r + 1) (by omega)
    (Point.continuousMap g.infinityComponent) _ hX hW j a
  have e : j + 2 * (d + r + 1 - (d + r)) = j + 2 := by omega
  have hcast : ∀ (β : ℕ → Type) [∀ i, AddCommMonoid (β i)] [∀ i, Module R (β i)]
      (m n : ℕ) (h : m = n) (x : β m),
      DirectSum.lof R ℕ β m x = DirectSum.lof R ℕ β n (cast (congrArg β h) x) :=
    fun β _ _ m n h x => by cases h; rfl
  refine ⟨cast (congrArg (fun k => ↥(borelCohomology (ModuleCat.of R R)
    (ComplexPoint W[X,I]) k)) e) ξ', ?_⟩
  unfold masterBorelSupportGysin
  dsimp only
  show finiteBorelComplexGysin (d + r) (d + r + 1) (by omega)
      (Point.continuousMap g.infinityComponent) _ hX hW
      (DirectSum.lof R ℕ _ j a) = _
  exact hξ'.trans (hcast (fun k => ↥(borelCohomology (ModuleCat.of R R) (ComplexPoint W[X,I]) k)) _ _ e ξ')

/-- The strict-transform Gysin component of `masterBorelSupportGysin` sends
homogeneous classes from `Z` to homogeneous classes of degree shifted by `2r`. -/
theorem masterBorelSupportGysin_snd_snd_lof {R : Type} [CommRing R]
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    let W := W[X,I]
    let ZP := Z[X,I] ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI := projectiveLineScalingProductAction Z[X,I]
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint ZP) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint ZP) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul ZP
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    ∀ (j : ℕ) (a : borelCohomology (ModuleCat.of R R) (ComplexPoint Z[X,I]) j),
      ∃ ξ : borelCohomology (ModuleCat.of R R) (ComplexPoint W) (j + 2 * r),
        ((masterBorelSupportGysin (R := R) X I r hr hcodim g).2.2)
            (DirectSum.lof R ℕ _ j a) = DirectSum.lof R ℕ _ (j + 2 * r) ξ := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI := projectiveLineScalingProductAction Z[X,I]
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T)
      (ComplexPoint (Z[X,I] ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S))) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ
      (ComplexPoint (Z[X,I] ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S))) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (Z[X,I] ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S))
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  dsimp only
  intro j a
  classical
  let p := ProjectiveSpace.toBase (Fin 2) S
  let zero : S ⟶ ProjectiveSpace (Fin 2) S :=
    (scalingActionEndpoint (B := S) (0 : Fin 2)).left
  have hzero : zero ≫ p = 𝟙 S :=
    (scalingActionEndpoint (B := S) (0 : Fin 2)).w
  letI : IsClosedImmersion zero :=
    isClosedImmersion_of_comp_eq_id p zero hzero
  let maps := HodgeAtoms.iritani_z_times_p1_strict_transform_closed_immersion
    X.hom ⟨inferInstance, inferInstance⟩ I (I.subschemeι ≫ X.hom) rfl r hr hcodim zero hzero
  let pr1 : (Z[X,I] ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)) ⟶ Z[X,I] :=
    Over.homMk maps.2 (fst Z[X,I] (Over.mk (ProjectiveSpace.toBase (Fin 2) S))).w
  let H := masterBorelSupportCharts X I r hr hcodim g
  let d := H.choose
  have hC := H.choose_spec.choose
  have hiw := H.choose_spec.choose_spec.choose
  have hData := H.choose_spec.choose_spec.choose_spec
  let jmap : (Z[X,I] ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)) ⟶ W[X,I] :=
    Over.homMk (maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
      (masterBlowup_left X I).symm)) hiw
  have hj := hData.1
  have hproj := hData.2.1
  let smooth := hData.2.2
  letI := smooth.choose
  letI := smooth.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose_spec.choose
  have hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
  have hZP := hCharts.2.2.1
  have hW := hCharts.2.2.2
  obtain ⟨ξ', hξ'⟩ := finiteBorelComplexGysin_lof (d + 1) (d + r + 1) (by omega)
    (Point.continuousMap jmap) hj hZP hW j
    ((borelRestriction (ModuleCat.of R R) (Point.continuousMap pr1) hproj j).hom a)
  have e : j + 2 * (d + r + 1 - (d + 1)) = j + 2 * r := by omega
  have hcast : ∀ (β : ℕ → Type) [∀ i, AddCommMonoid (β i)] [∀ i, Module R (β i)]
      (m n : ℕ) (h : m = n) (x : β m),
      DirectSum.lof R ℕ β m x = DirectSum.lof R ℕ β n (cast (congrArg β h) x) :=
    fun β _ _ m n h x => by cases h; rfl
  refine ⟨cast (congrArg (fun k => ↥(borelCohomology (ModuleCat.of R R)
    (ComplexPoint W[X,I]) k)) e) ξ', ?_⟩
  unfold masterBorelSupportGysin
  dsimp only
  show finiteBorelComplexGysin (d + 1) (d + r + 1) (by omega)
      (Point.continuousMap jmap) hj hZP hW
      ((borelCohomologyRingPullback (R := R) (Point.continuousMap pr1) hproj)
        (DirectSum.lof R ℕ _ j a)) = _
  rw [borelCohomologyRingPullback_apply_of, hξ']
  exact hcast (fun k => ↥(borelCohomology (ModuleCat.of R R) (ComplexPoint W[X,I]) k)) _ _ e ξ'

/-- The second component of `masterBorelSupportGysin` (Gysin pushforward from the
component at infinity `X`) restricts to zero on the disjoint fixed components
`X̃` and `Z`. -/
theorem masterBorelSupportGysin_snd_fst_restriction_eq_zero
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    let W := W[X,I]
    let Xt := Bl[X,I]
    let Z := Z[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
    ∀ a : BorelCohomologyRing (ComplexPoint X) ℂ,
      (masterBorelRestriction (R := ℂ) X I g
        ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.1 a)).2.2 = 0 ∧
      (masterBorelRestriction (R := ℂ) X I g
        ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.1 a)).2.1 = 0 := by
  dsimp only
  intro a
  let W := W[X,I]
  let Xt := Bl[X,I]
  let Z := Z[X,I]
  let := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let := complexPoint_continuousSMul W
  let : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  let := trivialTorusAction_continuousSMul (ComplexPoint X)
  let : MulAction ℂˣ (ComplexPoint Xt) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
  let := trivialTorusAction_continuousSMul (ComplexPoint Xt)
  let : MulAction ℂˣ (ComplexPoint Z) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
  let := trivialTorusAction_continuousSMul (ComplexPoint Z)
  have hdisjInfXt : Disjoint (Set.range (Point.continuousMap g.infinityComponent))
      (Set.range (Point.continuousMap g.special)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨b, hb⟩
    exact masterInfinity_ne_special g x b hb.symm
  have hdisjInfZ : Disjoint (Set.range (Point.continuousMap g.infinityComponent))
      (Set.range (Point.continuousMap g.centerComponent)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨z, hz⟩
    exact masterInfinity_ne_center g x z hz.symm
  let H := masterBorelSupportCharts X I r hr hcodim g
  let d := H.choose
  have hData := H.choose_spec.choose_spec.choose_spec
  let smooth := hData.2.2
  let := smooth.choose
  let := smooth.choose_spec.choose
  let := smooth.choose_spec.choose_spec.choose
  let := smooth.choose_spec.choose_spec.choose_spec.choose
  have hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
  have hXchart := hCharts.1
  have hXtchart := hCharts.2.1
  have hWchart := hCharts.2.2.2
  have hclosedXt : ∀ s, IsClosed (Set.range (borelApproximationMap (Point.continuousMap g.special)
      (masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl) (iF := g.special) (by simp)) s)) := by
    intro s
    let : CompactSpace (borelApproximation (ComplexPoint Xt) s) := (hXtchart s).choose_spec.choose
    let : T2Space (borelApproximation (ComplexPoint W) s) := (hWchart s).choose
    exact (isCompact_range (borelApproximationMap _ _ s).hom.continuous).isClosed
  have hclosedZ : ∀ s, IsClosed (Set.range (borelApproximationMap (Point.continuousMap g.centerComponent)
      (masterFixedInclusion_equivariant g coprod.inr (iF := g.centerComponent) (by simp)) s)) := by
    intro s
    let : CompactSpace (ComplexPoint X) := IsProjective.complexPoint_compactSpace (X := X)
    let inclZ : Z ⟶ X := Over.homMk I.subschemeι rfl
    have : IsClosedImmersion inclZ.left := show IsClosedImmersion I.subschemeι from inferInstance
    let : CompactSpace (ComplexPoint Z) :=
      (ComplexPoint.isClosedEmbedding_map_of_closedImmersion inclZ).compactSpace
    have hcompZ : CompactSpace (borelApproximation (ComplexPoint Z) s) := by
      let sph := Metric.sphere (0 : Fin (s + 1) → ℂ) 1
      have hsph : CompactSpace sph := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
      let φ : sph × ComplexPoint Z → borelApproximation (ComplexPoint Z) s :=
        fun p => TauCeti.BalancedProduct.mk ℂˣ ⟨p.1.1, by
          intro h0
          have hmem := p.1.2
          simp [sph, h0] at hmem⟩ p.2
      have hcont : Continuous φ := by
        refine continuous_quotient_mk'.comp ?_
        exact Continuous.prodMk (continuous_subtypeVal.comp continuous_fst |>.subtype_mk _) continuous_snd
      have hsurj : Function.Surjective φ := by
        intro x
        refine Quotient.inductionOn x fun ⟨e, z⟩ => ?_
        have hne : ‖e.1‖ ≠ 0 := norm_ne_zero_iff.mpr e.2
        let u : ℂˣ := Units.mk0 ((‖e.1‖ : ℂ)) (Complex.ofReal_ne_zero.mpr hne)
        refine ⟨(⟨u⁻¹ • e.1, by
          simp only [sph, Metric.mem_sphere, dist_zero_right, Units.smul_def]
          rw [norm_smul, Units.val_inv_eq_inv_val]
          change ‖((‖e.1‖ : ℂ))⁻¹‖ * ‖e.1‖ = 1
          simp [hne]⟩, u⁻¹ • z), ?_⟩
        change Quotient.mk (MulAction.orbitRel ℂˣ _) _ = Quotient.mk (MulAction.orbitRel ℂˣ _) _
        exact Quotient.sound ⟨u⁻¹, rfl⟩
      exact hsurj.compactSpace hcont
    let : T2Space (borelApproximation (ComplexPoint W) s) := (hWchart s).choose
    exact (isCompact_range (borelApproximationMap _ _ s).hom.continuous).isClosed
  have hres := masterBorelRestriction_apply (R := ℂ) X I g
    ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.1 a)
  constructor
  · refine (congrArg (fun x => x.2.2) hres).trans ?_
    exact finiteBorelComplexGysin_pullback_eq_zero_of_disjoint (d + r)
      (Point.continuousMap g.infinityComponent) _ hXchart hWchart
      (Point.continuousMap g.special) _ hdisjInfXt hclosedXt a
  · refine (congrArg (fun x => x.2.1) hres).trans ?_
    exact finiteBorelComplexGysin_pullback_eq_zero_of_disjoint (d + r)
      (Point.continuousMap g.infinityComponent) _ hXchart hWchart
      (Point.continuousMap g.centerComponent) _ hdisjInfZ hclosedZ a

/-- The third component of `masterBorelSupportGysin` (Gysin pushforward from `Z`
through the strict transform of `Z × ℙ¹`) restricts to zero on the disjoint
special fixed component `X̃`. -/
theorem masterBorelSupportGysin_snd_snd_restriction_eq_zero
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    let W := W[X,I]
    let Xt := Bl[X,I]
    let Z := Z[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
    ∀ c : BorelCohomologyRing (ComplexPoint Z) ℂ,
      (masterBorelRestriction (R := ℂ) X I g
        ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.2 c)).2.2 = 0 := by
  dsimp only
  intro c
  let W := W[X,I]
  let Xt := Bl[X,I]
  let Z := Z[X,I]
  let ZP := Z ⊗ Pline
  let := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let := complexPoint_continuousSMul W
  let := projectiveLineScalingProductAction Z
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint ZP) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint ZP) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let := complexPoint_continuousSMul ZP
  let : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  let := trivialTorusAction_continuousSMul (ComplexPoint X)
  let : MulAction ℂˣ (ComplexPoint Xt) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
  let := trivialTorusAction_continuousSMul (ComplexPoint Xt)
  let : MulAction ℂˣ (ComplexPoint Z) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
  let := trivialTorusAction_continuousSMul (ComplexPoint Z)
  let R : CommRingCat.{0} := CommRingCat.of (ℂ × ℂ)
  let diag : CommRingCat.of ℂ ⟶ R := CommRingCat.ofHom (RingHom.prod (RingHom.id ℂ) (RingHom.id ℂ))
  let p₁ : R ⟶ CommRingCat.of ℂ := CommRingCat.ofHom (RingHom.fst ℂ ℂ)
  let p₂ : R ⟶ CommRingCat.of ℂ := CommRingCat.ofHom (RingHom.snd ℂ ℂ)
  have hp₁ : Spec.map p₁ ≫ Spec.map diag = 𝟙 S := by
    rw [← Spec.map_comp]
    have : diag ≫ p₁ = 𝟙 (CommRingCat.of ℂ) := by ext x; rfl
    rw [this, Spec.map_id]
  have hp₂ : Spec.map p₂ ≫ Spec.map diag = 𝟙 S := by
    rw [← Spec.map_comp]
    have : diag ≫ p₂ = 𝟙 (CommRingCat.of ℂ) := by ext x; rfl
    rw [this, Spec.map_id]
  have hne : Spec.map p₁ ≠ Spec.map p₂ := by
    intro h
    have h' : p₁ = p₂ := Opposite.op_injective (Spec.fullyFaithful.map_injective h)
    have hval := congrArg (fun f : R ⟶ CommRingCat.of ℂ => f.hom (1, 0)) h'
    change (1 : ℂ) = 0 at hval
    exact one_ne_zero hval
  let Q : Over S := Over.mk (Spec.map diag)
  have hcoprodDisj : ∀ {A B : Over S} (a : ComplexPoint A) (b : ComplexPoint B),
      a ≫ (coprod.inl : A ⟶ A ⨿ B) ≠ b ≫ (coprod.inr : B ⟶ A ⨿ B) := by
    intro A B a b heq
    let mA : A ⟶ Q := Over.homMk (A.hom ≫ Spec.map p₁) (by
      change (A.hom ≫ Spec.map p₁) ≫ Spec.map diag = A.hom
      rw [Category.assoc, hp₁, Category.comp_id])
    let mB : B ⟶ Q := Over.homMk (B.hom ≫ Spec.map p₂) (by
      change (B.hom ≫ Spec.map p₂) ≫ Spec.map diag = B.hom
      rw [Category.assoc, hp₂, Category.comp_id])
    have hcomp : a ≫ mA = b ≫ mB := by
      simpa [Category.assoc] using congrArg (· ≫ coprod.desc mA mB) heq
    have hleft := congrArg CommaMorphism.left hcomp
    have ha : a.left ≫ A.hom = 𝟙 S := Over.w a
    have hb : b.left ≫ B.hom = 𝟙 S := Over.w b
    change a.left ≫ (A.hom ≫ Spec.map p₁) = b.left ≫ (B.hom ≫ Spec.map p₂) at hleft
    simp only [← Category.assoc, ha, hb] at hleft
    exact hne hleft
  let components := coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent
  have : IsClosedImmersion components.left := g.fixed_closed
  have : Mono components := Over.mono_of_mono_left components
  have hdisjX : Disjoint (Set.range (Point.continuousMap g.special))
      (Set.range (Point.continuousMap g.infinityComponent)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have heq : b ≫ g.infinityComponent = a ≫ g.special := hb
    have h1 : (b ≫ coprod.inl ≫ coprod.inl) ≫ components = (a ≫ coprod.inr ≫ coprod.inl) ≫ components := by
      simpa [components, Category.assoc] using heq
    have h2 : b ≫ coprod.inl ≫ coprod.inl = a ≫ coprod.inr ≫ coprod.inl :=
      (cancel_mono components).1 h1
    let mX : X ⟶ Q := Over.homMk (X.hom ≫ Spec.map p₁) (by
      change (X.hom ≫ Spec.map p₁) ≫ Spec.map diag = X.hom
      rw [Category.assoc, hp₁, Category.comp_id])
    let mXt : Bl[X,I] ⟶ Q := Over.homMk ((Bl[X,I]).hom ≫ Spec.map p₂) (by
      change ((Bl[X,I]).hom ≫ Spec.map p₂) ≫ Spec.map diag = (Bl[X,I]).hom
      rw [Category.assoc, hp₂, Category.comp_id])
    let mZ : Z[X,I] ⟶ Q := Over.homMk ((Z[X,I]).hom ≫ Spec.map p₁) (by
      change ((Z[X,I]).hom ≫ Spec.map p₁) ≫ Spec.map diag = (Z[X,I]).hom
      rw [Category.assoc, hp₁, Category.comp_id])
    let test := coprod.desc (coprod.desc mX mXt) mZ
    have hcomp : b ≫ mX = a ≫ mXt := by
      have h3 := congrArg (· ≫ test) h2
      simpa [test, Category.assoc] using h3
    have hleft := congrArg CommaMorphism.left hcomp
    have ha : a.left ≫ (Bl[X,I]).hom = 𝟙 S := Over.w a
    have hb' : b.left ≫ X.hom = 𝟙 S := Over.w b
    change b.left ≫ (X.hom ≫ Spec.map p₁) = a.left ≫ ((Bl[X,I]).hom ≫ Spec.map p₂) at hleft
    simp only [← Category.assoc, hb', ha] at hleft
    exact hne hleft
  have hdisjZ : Disjoint (Set.range (Point.continuousMap g.special))
      (Set.range (Point.continuousMap g.centerComponent)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have heq : a ≫ g.special = b ≫ g.centerComponent := hb.symm
    have h1 : (a ≫ coprod.inr ≫ coprod.inl) ≫ components = (b ≫ coprod.inr) ≫ components := by
      simpa [components, Category.assoc] using heq
    have h2 : (a ≫ (coprod.inr : Bl[X,I] ⟶ X ⨿ Bl[X,I])) ≫ coprod.inl = b ≫ coprod.inr := by
      simpa [Category.assoc] using (cancel_mono components).1 h1
    exact hcoprodDisj (a ≫ (coprod.inr : Bl[X,I] ⟶ X ⨿ Bl[X,I])) b h2
  let p := ProjectiveSpace.toBase (Fin 2) S
  let zero : S ⟶ ProjectiveSpace (Fin 2) S :=
    (scalingActionEndpoint (B := S) (0 : Fin 2)).left
  have hzero : zero ≫ p = 𝟙 S :=
    (scalingActionEndpoint (B := S) (0 : Fin 2)).w
  letI : IsClosedImmersion zero := isClosedImmersion_of_comp_eq_id p zero hzero
  let maps := HodgeAtoms.iritani_z_times_p1_strict_transform_closed_immersion
    X.hom ⟨inferInstance, inferInstance⟩ I (I.subschemeι ≫ X.hom) rfl r hr hcodim zero hzero
  let sliceX : X.left ⟶ pullback X.hom p :=
    pullback.lift (𝟙 X.left) (X.hom ≫ zero) (by
      rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
  let Cprov : (X ⊗ Pline).left.IdealSheafData :=
    I.comap (pullback.fst X.hom p) ⊔ sliceX.ker
  let pr1 : ZP ⟶ Z := Over.homMk maps.2 (by exact (fst Z Pline).w)
  let pr1Over : ZP ⟶ Z := Over.homMk maps.2 (fst Z Pline).w
  let H := masterBorelSupportCharts X I r hr hcodim g
  let d := H.choose
  have hC := H.choose_spec.choose
  have hiw := H.choose_spec.choose_spec.choose
  have hData := H.choose_spec.choose_spec.choose_spec
  have hj := hData.1
  have hproj := hData.2.1
  let smooth := hData.2.2
  letI := smooth.choose
  letI := smooth.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose_spec.choose
  have hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
  have hXtchart := hCharts.2.1
  have hZPchart := hCharts.2.2.1
  have hWchart := hCharts.2.2.2
  let jW : ZP ⟶ W := Over.homMk (maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans (masterBlowup_left X I).symm)) hiw
  let Y := X ⊗ Pline
  let C := masterBlowupCentre X I
  have tr (J K : Y.left.IdealSheafData) (e : J = K) :
      eqToHom (congrArg Scheme.IdealSheafData.blowUp e) ≫ K.blowUpπ = J.blowUpπ := by
    subst K
    simp
  have hCπ : eqToHom (congrArg Scheme.IdealSheafData.blowUp hC) ≫ C.blowUpπ =
      Cprov.blowUpπ := tr Cprov C hC
  have heq :
      eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
        (masterBlowup_left X I).symm) ≫ eqToHom (masterBlowup_left X I) =
        eqToHom (congrArg Scheme.IdealSheafData.blowUp hC) := by
    rw [eqToHom_trans]
  let jP : ZP ⟶ Y :=
    Over.homMk
      (pullback.map (I.subschemeι ≫ X.hom) p X.hom p I.subschemeι
        (𝟙 (ProjectiveSpace (Fin 2) S)) (𝟙 S) (by simp) (by simp))
      (by
        change pullback.map (I.subschemeι ≫ X.hom) p X.hom p I.subschemeι
            (𝟙 (ProjectiveSpace (Fin 2) S)) (𝟙 S) (by simp) (by simp) ≫
            (pullback.fst X.hom p ≫ X.hom) =
          pullback.fst (I.subschemeι ≫ X.hom) p ≫ (I.subschemeι ≫ X.hom)
        calc
          _ = (pullback.map (I.subschemeι ≫ X.hom) p X.hom p I.subschemeι
              (𝟙 (ProjectiveSpace (Fin 2) S)) (𝟙 S) (by simp) (by simp) ≫
              pullback.fst X.hom p) ≫ X.hom := by simp [Category.assoc]
          _ = (pullback.fst (I.subschemeι ≫ X.hom) p ≫ I.subschemeι) ≫ X.hom := by
                simp [Category.assoc]
          _ = pullback.fst (I.subschemeι ≫ X.hom) p ≫
                (I.subschemeι ≫ X.hom) := by simp [Category.assoc])
  letI : ModObj (Grp.X T) Y :=
    projectiveLineScalingProductAction X
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  have hmaps : maps.1 ≫ Cprov.blowUpπ = jP.left := by
    have h := (HodgeAtoms.iritaniZTimesP1StrictTransformClosedImmersion_api
      X.hom ⟨inferInstance, inferInstance⟩ I (I.subschemeι ≫ X.hom) rfl r hr hcodim
      zero hzero).1
    exact h
  have hcomp : maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
      (masterBlowup_left X I).symm) ≫ eqToHom (masterBlowup_left X I) ≫ C.blowUpπ =
      maps.1 ≫ Cprov.blowUpπ := by
    calc
      _ = maps.1 ≫ ((eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
          (masterBlowup_left X I).symm) ≫ eqToHom (masterBlowup_left X I)) ≫ C.blowUpπ) := by
        exact congrArg (fun f => maps.1 ≫ f)
          (Category.assoc _ _ _).symm
      _ = maps.1 ≫ (eqToHom (congrArg Scheme.IdealSheafData.blowUp hC) ≫ C.blowUpπ) := by
        exact congrArg (fun f => maps.1 ≫ (f ≫ C.blowUpπ)) heq
      _ = maps.1 ≫ Cprov.blowUpπ :=
        congrArg (fun f => maps.1 ≫ f) hCπ
  have hImap : jW.left ≫ (masterBlowupBlowdown X I).left = jP.left := by
    dsimp [jW]
    rw [masterBlowupBlowdown_left]
    simpa only [Category.assoc] using hcomp.trans hmaps
  have hjPeq : jW ≫ masterBlowupBlowdown X I = jP := Over.OverMorphism.ext hImap
  let zeroSectionZP : Z ⟶ ZP :=
    lift (𝟙 Z) (toUnit Z ≫ scalingActionEndpoint (B := S) (0 : Fin 2))
  have hjJ : jP = (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ 𝟙 Pline := by
    apply CartesianMonoidalCategory.hom_ext
    · apply Over.OverMorphism.ext
      have hf1 : (jP ≫ fst X Pline).left =
          (fst Z[X,I] Pline).left ≫ I.subschemeι := by
        simp only [jP, Over.comp_left, Over.homMk_left, Over.fst_left]
        exact pullback.lift_fst _ _ _
      have hf2 : (((Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ
            𝟙 Pline) ≫ fst X Pline).left =
          (fst Z[X,I] Pline).left ≫ I.subschemeι := by
        have h := congrArg CommaMorphism.left
          (CartesianMonoidalCategory.tensorHom_fst
            (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) (𝟙 Pline))
        simpa using h
      simp only [Over.comp_left]
      exact hf1.trans hf2.symm
    · apply Over.OverMorphism.ext
      have hs1 : (jP ≫ snd X Pline).left = (snd Z[X,I] Pline).left := by
        simp only [jP, Over.comp_left, Over.homMk_left, Over.snd_left]
        exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
      have hs2 : (((Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ
            𝟙 Pline) ≫ snd X Pline).left =
          (snd Z[X,I] Pline).left := by
        have h := congrArg CommaMorphism.left
          (CartesianMonoidalCategory.tensorHom_snd
            (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) (𝟙 Pline))
        simpa using h
      simp only [Over.comp_left]
      exact hs1.trans hs2.symm
  have hjW : jW ≫ masterBlowupBlowdown X I =
      (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ 𝟙 Pline := hjPeq.trans hjJ
  have hfactor : zeroSectionZP ≫ jW = g.centerComponent :=
    zeroSlice_comp_eq_centerComponent X I g jW hjW
  have hsnd : ∀ (zp : ComplexPoint ZP) (b : ComplexPoint Xt),
      zp ≫ jW = b ≫ g.special →
      zp ≫ snd Z Pline = scalingActionEndpoint (B := S) (0 : Fin 2) :=
    fun zp b heq => snd_eq_endpoint_zero_of_comp_eq_special X I g jW hjW zp b heq
  have hzpfact : ∀ zp : ComplexPoint ZP,
      zp ≫ snd Z Pline = scalingActionEndpoint (B := S) (0 : Fin 2) →
      zp = (zp ≫ fst Z Pline) ≫ zeroSectionZP := by
    intro zp hzp
    apply CartesianMonoidalCategory.hom_ext
    · simp only [zeroSectionZP, Category.assoc, lift_fst, Category.comp_id]
    · calc zp ≫ snd Z Pline = scalingActionEndpoint (B := S) (0 : Fin 2) := hzp
        _ = ((zp ≫ fst Z Pline) ≫ toUnit Z) ≫
            scalingActionEndpoint (B := S) (0 : Fin 2) := by
            rw [toUnit_unique ((zp ≫ fst Z Pline) ≫ toUnit Z) (𝟙 (𝟙_ (Over S)))]
            exact (Category.id_comp _).symm
        _ = ((zp ≫ fst Z Pline) ≫ zeroSectionZP) ≫ snd Z Pline := by
            simp only [zeroSectionZP, Category.assoc, lift_snd]
  have hdisjJSpec : Disjoint (Set.range (Point.continuousMap jW))
      (Set.range (Point.continuousMap g.special)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨zp, rfl⟩ ⟨b, hb⟩
    have hEq : zp ≫ jW = (zp ≫ fst Z Pline) ≫ g.centerComponent := by
      nth_rewrite 1 [hzpfact zp (hsnd zp b hb.symm)]
      rw [Category.assoc, hfactor]
    exact Set.disjoint_left.1 hdisjZ ⟨b, rfl⟩ ⟨zp ≫ fst Z Pline, hEq.symm.trans hb.symm⟩
  have hclosedXt : ∀ s, IsClosed (Set.range (borelApproximationMap (Point.continuousMap g.special)
      (masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl) (iF := g.special) (by simp)) s)) := by
    intro s
    let : CompactSpace (borelApproximation (ComplexPoint Xt) s) := (hXtchart s).choose_spec.choose
    let : T2Space (borelApproximation (ComplexPoint W) s) := (hWchart s).choose
    exact (isCompact_range (borelApproximationMap _ _ s).hom.continuous).isClosed
  have hres := masterBorelRestriction_apply (R := ℂ) X I g
    ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.2 c)
  refine (congrArg (fun x => x.2.2) hres).trans ?_
  exact finiteBorelComplexGysin_pullback_eq_zero_of_disjoint_general (d + 1) (d + r + 1) (by omega)
    (Point.continuousMap jW) hj hZPchart hWchart
    (Point.continuousMap g.special) _ hdisjJSpec hclosedXt
    ((borelCohomologyRingPullback (R := ℂ) (Point.continuousMap pr1Over) hproj).toLinearMap c)

/-- The first support Gysin component sends a homogeneous Borel component of
degree `k` to components of degree `k + 2` only. -/
theorem masterBorelSupportGysin_fst_component_eq_zero
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    let W := W[X,I]
    let Xt := Bl[X,I]
    let Z := Z[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
    ∀ (k j : ℕ), j ≠ k + 2 →
      ∀ a : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Xt) k,
        (((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).1)
          (DirectSum.lof ℂ ℕ _ k a)) j = 0 := by
  refine fun k j hj a => ?_
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.hom))))
  letI := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.subschemeι ≫ X.hom)))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.hom))))
  letI := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.blowUpπ ≫ X.hom)))
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (masterBlowup X I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (masterBlowup X I)
  letI := ((masterBorelSupportCharts X I r hr hcodim g).choose_spec.choose_spec.choose_spec.2.2).choose
  letI := (((masterBorelSupportCharts X I r hr hcodim g).choose_spec.choose_spec.choose_spec.2.2).choose_spec).choose
  letI := ((((masterBorelSupportCharts X I r hr hcodim g).choose_spec.choose_spec.choose_spec.2.2).choose_spec).choose_spec).choose
  letI := (((((masterBorelSupportCharts X I r hr hcodim g).choose_spec.choose_spec.choose_spec.2.2).choose_spec).choose_spec).choose_spec).choose
  unfold masterBorelSupportGysin
  apply finiteBorelComplexGysin_component_eq_zero _ _ _ _ _ k j hj a

/-- The second support Gysin component sends a homogeneous Borel component of
degree `k` to components of degree `k + 2` only. -/
theorem masterBorelSupportGysin_snd_component_eq_zero
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    let W := W[X,I]
    let Xt := Bl[X,I]
    let Z := Z[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
    ∀ (k j : ℕ), j ≠ k + 2 →
      ∀ a : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) k,
        (((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.1)
          (DirectSum.lof ℂ ℕ _ k a)) j = 0 := by
  refine fun k j hj a => ?_
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.hom))))
  letI := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.subschemeι ≫ X.hom)))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.hom))))
  letI := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.blowUpπ ≫ X.hom)))
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (masterBlowup X I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (masterBlowup X I)
  letI := ((masterBorelSupportCharts X I r hr hcodim g).choose_spec.choose_spec.choose_spec.2.2).choose
  letI := (((masterBorelSupportCharts X I r hr hcodim g).choose_spec.choose_spec.choose_spec.2.2).choose_spec).choose
  letI := ((((masterBorelSupportCharts X I r hr hcodim g).choose_spec.choose_spec.choose_spec.2.2).choose_spec).choose_spec).choose
  letI := (((((masterBorelSupportCharts X I r hr hcodim g).choose_spec.choose_spec.choose_spec.2.2).choose_spec).choose_spec).choose_spec).choose
  unfold masterBorelSupportGysin
  apply finiteBorelComplexGysin_component_eq_zero _ _ _ _ _ k j hj a

/-- The infinity component of `masterBorelSupportGysin`, applied to a Borel
cohomology class `a` on the complex points of `X` with complex coefficients,
equals the finite Borel complex Gysin pushforward of `a` along the infinity
inclusion, for the chart data chosen in `masterBorelSupportCharts`. -/
theorem masterBorelSupportGysin_snd_fst_apply
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    let W := W[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    let H := masterBorelSupportCharts X I r hr hcodim g
    let d := H.choose
    let hData := H.choose_spec.choose_spec.choose_spec
    let smooth := hData.2.2
    letI := smooth.choose
    letI := smooth.choose_spec.choose
    letI := smooth.choose_spec.choose_spec.choose
    letI := smooth.choose_spec.choose_spec.choose_spec.choose
    let hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
    ∀ a : BorelCohomologyRing (ComplexPoint X) ℂ,
      ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.1) a =
        finiteBorelComplexGysin (R := ℂ) (d + r) (d + r + 1) (by omega)
          (Point.continuousMap g.infinityComponent)
          (masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
            (iF := g.infinityComponent) (by simp))
          hCharts.1 hCharts.2.2.2 a := by
  refine fun a => ?_
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  let H := masterBorelSupportCharts X I r hr hcodim g
  let d := H.choose
  have hData := H.choose_spec.choose_spec.choose_spec
  let smooth := hData.2.2
  letI := smooth.choose
  letI := smooth.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose_spec.choose
  have hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
  unfold masterBorelSupportGysin
  rfl

end HodgeAtoms
