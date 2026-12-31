module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_charts
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_fixed_divisor_euler_classes.bridge
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_isSmoothEmbedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import HodgeAtoms.Nodes.«def».analytic_line_linearization
public import HodgeAtoms.Nodes.«def».topological_line_bundle_on_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.invariant_divisor_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.hyperplane_ideal_linearization_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.dual_linearization_exists
import HodgeAtoms.Nodes.«def».analytic_line_linearization.lift_nonempty

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Bundle Manifold
open scoped AlgebraicGeometry MonObj Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- **Invariant section of an invariant Cartier divisor, general form.** For any
scheme `Y` over `Spec ℂ` smooth of relative dimension `n + 1` with a rank-one
split torus action, any effective Cartier ideal `D` on `Y` whose subscheme is
smooth of relative dimension `n` and whose pullbacks along the action and the
projection agree, the topological line bundle of `O(D)` on the complex points
of `Y` has an invariant section vanishing exactly on `D`, with holomorphic
coordinates of nonzero derivative at each zero. -/
theorem exists_invariant_section_of_invariant_cartier {Y : Scheme} (f : Y ⟶ S) (n : ℕ)
    [SmoothOfRelativeDimension (n + 1) (Over.mk f).hom]
    (act : ModObj (Grp.X T) (Over.mk f))
    (D : Y.IdealSheafData) (hI : D.IsEffectiveCartier)
    [SmoothOfRelativeDimension n (D.subschemeι ≫ (Over.mk f).hom)]
    (hinv : D.comap (ModObj.smul (M := Grp.X T) (X := Over.mk f)).left =
      D.comap (snd (Grp.X T) (Over.mk f)).left)
    [IsLocallyNoetherian Y] :
    letI := act
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (Over.mk f)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk f)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∃ (linD : @CoherentLinearizationGeneral S (Grp.X T) inferInstance Y f act
        hI.toInvertibleSheaf.dual.obj)
      (A : AnalyticLineLinearization f act hI.toInvertibleSheaf.dual linD)
      (s : ∀ y, (topologicalLineBundleOnPoints (Over.mk f) hI.toInvertibleSheaf.dual.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
          hI.toInvertibleSheaf.dual.obj)).Fiber y),
      (∀ (t : ℂˣ) (y : ComplexPoint (Over.mk f)), A.lift t y (s y) = s (t • y)) ∧
      (∀ y, s y = 0 ↔ y ∈ Set.range (Point.map
        (Over.homMk D.subschemeι rfl : Over.mk (D.subschemeι ≫ f) ⟶ Over.mk f))) ∧
      ∀ y₀, ContMDiffOn 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) ω
          (fun z ↦ (trivializationAt ℂ
            (topologicalLineBundleOnPoints (Over.mk f) hI.toInvertibleSheaf.dual.obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                hI.toInvertibleSheaf.dual.obj)).Fiber y₀ ⟨z, s z⟩).2)
          (trivializationAt ℂ
            (topologicalLineBundleOnPoints (Over.mk f) hI.toInvertibleSheaf.dual.obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                hI.toInvertibleSheaf.dual.obj)).Fiber y₀).baseSet ∧
        ∀ z ∈ (trivializationAt ℂ
            (topologicalLineBundleOnPoints (Over.mk f) hI.toInvertibleSheaf.dual.obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                hI.toInvertibleSheaf.dual.obj)).Fiber y₀).baseSet, s z = 0 →
          mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ)
            (fun z ↦ (trivializationAt ℂ
              (topologicalLineBundleOnPoints (Over.mk f) hI.toInvertibleSheaf.dual.obj
                (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                  hI.toInvertibleSheaf.dual.obj)).Fiber y₀ ⟨z, s z⟩).2) z ≠ 0 := by
  obtain ⟨linI, hincl⟩ := @invariantCartierIdealLinearization_compat S Y (Grp.X T)
    inferInstance inferInstance inferInstance f act D hI hinv
  obtain ⟨linD, hdual⟩ := @dualLinearization_exists S (Grp.X T) inferInstance Y f act
    inferInstance hI.toInvertibleSheaf linI
  have hA : Nonempty (AnalyticLineLinearization f act hI.toInvertibleSheaf.dual linD) :=
    analyticLineLinearization_nonempty f act hI.toInvertibleSheaf.dual linD
  obtain ⟨A⟩ := hA
  exact ⟨linD, A, exists_invariant_divisorSection f (n + 1) n act D hI linI hincl linD hdual A⟩

/-- **Zero set transfer along the kernel isomorphism.** For closed immersions
`D.subschemeι` and `j.left` with the same kernel, identified by an isomorphism
`e` with `e.hom ≫ j.left = D.subschemeι`, a point of the target lies in the
range of the subscheme inclusion iff it lies in the range of `j`. -/
theorem infinity_zero_set_iff {X W : Over S} (D : W.left.IdealSheafData) (j : X ⟶ W)
    (e : D.subscheme ≅ X.left) (he : e.hom ≫ j.left = D.subschemeι)
    (y : ComplexPoint W) :
    (∃ x : ComplexPoint (Over.mk (D.subschemeι ≫ W.hom)),
      x ≫ (Over.homMk D.subschemeι rfl : Over.mk (D.subschemeι ≫ W.hom) ⟶ W) = y) ↔
    (∃ x : ComplexPoint X, x ≫ j = y) := by
  have heX : e.hom ≫ X.hom = D.subschemeι ≫ W.hom := by
    rw [← he, Category.assoc, Over.w j]
  have heXinv : e.inv ≫ (D.subschemeι ≫ W.hom) = X.hom := by
    rw [← Category.assoc, ← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp, Over.w j]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x ≫ Over.homMk e.hom heX, ?_⟩
    rw [← hx, Category.assoc]
    congr 1
    apply Over.OverMorphism.ext
    exact he
  · rintro ⟨x, hx⟩
    refine ⟨x ≫ Over.homMk e.inv heXinv, ?_⟩
    rw [← hx, Category.assoc]
    congr 1
    apply Over.OverMorphism.ext
    show e.inv ≫ D.subschemeι = j.left
    rw [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Bridge equation from sigma data: given the invariant section package over
`W'`, the pullback of the pushforward of `1` along the inclusion is the
restricted equivariant first Chern class. -/
theorem infinity_bridge_of_sigma {D W W' : Over S}
    [MulAction ℂˣ (ComplexPoint D)] [ContinuousSMul ℂˣ (ComplexPoint D)]
    [MulAction ℂˣ (ComplexPoint W)] [ContinuousSMul ℂˣ (ComplexPoint W)]
    (act : ModObj (Grp.X T) W') :
    letI : ModObj (Grp.X T) W' := act
    letI : ModObj (Grp.X T) (Over.mk W'.hom) := act
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W') :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W') :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W') := complexPoint_continuousSMul W'
    ∀ (iota : D ⟶ W)
    (hiota : ∀ (t : ℂˣ) (y : ComplexPoint D),
      Point.continuousMap iota (t • y) = t • Point.continuousMap iota y)
    (α : W ≅ W')
    (hα : ∀ (t : ℂˣ) (y : ComplexPoint W),
      Point.continuousMap α.hom (t • y) = t • Point.continuousMap α.hom y)
    (j : D ⟶ W')
    (hj : ∀ (t : ℂˣ) (y : ComplexPoint D),
      Point.continuousMap j (t • y) = t • Point.continuousMap j y)
    (hjα : iota ≫ α.hom = j)
    (Dinf : W'.left.IdealSheafData)
    (e : Dinf.subscheme ≅ D.left) (he_fac : e.hom ≫ j.left = Dinf.subschemeι)
    {d : ℕ} [SmoothOfRelativeDimension d D.hom]
    [SmoothOfRelativeDimension (d + 1) W.hom]
    [SmoothOfRelativeDimension (d + 1) (Over.mk W'.hom).hom]
    (hD : BorelStageComplexManifolds (ComplexPoint D) d)
    (hW : BorelStageComplexManifolds (ComplexPoint W) (d + 1))
    (hfemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) ω
      (Point.continuousMap iota))
    (hI : Dinf.IsEffectiveCartier)
    [SmoothOfRelativeDimension d (Dinf.subschemeι ≫ (Over.mk W'.hom).hom)]
    [IsLocallyNoetherian W'.left]
    (hinv : Dinf.comap (ModObj.smul (M := Grp.X T) (X := Over.mk W'.hom)).left =
      Dinf.comap (snd (Grp.X T) (Over.mk W'.hom)).left)
    (linD : @CoherentLinearizationGeneral S (Grp.X T) inferInstance W'.left W'.hom
        act hI.toInvertibleSheaf.dual.obj)
      (A : AnalyticLineLinearization W'.hom act hI.toInvertibleSheaf.dual linD)
      (σ : ∀ y, (topologicalLineBundleOnPoints (Over.mk W'.hom) hI.toInvertibleSheaf.dual.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
          hI.toInvertibleSheaf.dual.obj)).Fiber y)
      (hinvσ : ∀ (t : ℂˣ) (y : ComplexPoint W'),
        A.lift t y (σ y) = σ (t • y))
      (hzeroσ : ∀ y, σ y = 0 ↔ y ∈ Set.range (Point.map
        (Over.homMk Dinf.subschemeι rfl : Over.mk (Dinf.subschemeι ≫ W'.hom) ⟶ W')))
      (hcoordσ : ∀ y₀, ContMDiffOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) ω
          (fun z ↦ (trivializationAt ℂ
            (topologicalLineBundleOnPoints (Over.mk W'.hom) hI.toInvertibleSheaf.dual.obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                hI.toInvertibleSheaf.dual.obj)).Fiber y₀ ⟨z, σ z⟩).2)
          (trivializationAt ℂ
            (topologicalLineBundleOnPoints (Over.mk W'.hom) hI.toInvertibleSheaf.dual.obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                hI.toInvertibleSheaf.dual.obj)).Fiber y₀).baseSet ∧
        ∀ z ∈ (trivializationAt ℂ
            (topologicalLineBundleOnPoints (Over.mk W'.hom) hI.toInvertibleSheaf.dual.obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                hI.toInvertibleSheaf.dual.obj)).Fiber y₀).baseSet, σ z = 0 →
          mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ)
            (fun z ↦ (trivializationAt ℂ
              (topologicalLineBundleOnPoints (Over.mk W'.hom) hI.toInvertibleSheaf.dual.obj
                (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                  hI.toInvertibleSheaf.dual.obj)).Fiber y₀ ⟨z, σ z⟩).2) z ≠ 0),
    borelCohomologyRingPullback (R := ℂ) (Point.continuousMap iota) hiota
        (finiteBorelComplexGysin (R := ℂ) d (d + 1) (Nat.le_succ d)
          (Point.continuousMap iota) hiota hD hW 1) =
      DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint D) k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap j) hj 2).hom
          (equivariantFirstChernClass (ComplexPoint W')
            (topologicalLineBundleOnPoints (Over.mk W'.hom) hI.toInvertibleSheaf.dual.obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                hI.toInvertibleSheaf.dual.obj)).Fiber
            A.lift A.lift_one A.lift_mul A.lift_continuous)) := by
  exact fun iota hiota α hα j hj hjα Dinf e he_fac d _ _ _ hD hW hfemb hI _ _ hinv linD A σ hinvσ hzeroσ hcoordσ => by
    have hemb2 := borelApproximationMap_isSmoothEmbedding_stage _ hiota hfemb hD hW 2
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W') :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W') :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W') := complexPoint_continuousSMul W'
    haveI : SmoothOfRelativeDimension (d + 1) W'.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (d + 1) (Over.mk W'.hom).hom)
    exact finiteBorelComplexGysin_one_pullback_eq_chern_of_iso iota hiota α hα j hj hjα
      _ A.lift A.lift_one A.lift_mul A.lift_continuous hD hW σ hinvσ
      (fun y => (hzeroσ y).trans (infinity_zero_set_iff Dinf j e he_fac y)) hcoordσ hemb2
end HodgeAtoms
