module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.flat_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map
import HodgeAtoms.Nodes.«def».chow.proper_pushforward
import HodgeAtoms.Nodes.«def».chow.cycle_eq_sum_single
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additiveChild1
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.smooth_cap_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.proper_pushforward_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.point_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality
import HodgeAtoms.Nodes.def.iritani.trivial_torus_borel_rational_coordinates.stage_kunneth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import Mathlib.AlgebraicGeometry.Modules.Sheaf

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Chow
open Topology TopologicalSpace MonoidalCategory AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct Classical

namespace HodgeAtoms.Stack

universe u

set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

/-- Pullback on singular cohomology along a composite is the composite of pullbacks. -/
theorem singularCohomologyMap_comp_apply {k : Type} [CommRing k]
    {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (x : Z.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) (f ≫ g) n x =
      TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) f n
        (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
          (M := ModuleCat.of k k) g n x) := by
  have h := congrArg
    (fun m : Z.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n ⟶
        X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n => m.hom x)
    (TopCat.singularCohomologyMap_comp (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) f g n)
  simpa [ModuleCat.hom_comp] using h

/-- Proper Chow pushforward commutes with reindexing the Chow degree. -/
theorem cast_chowGroup_map {k : Type u} [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (p : X ⟶ Y) [p.IsOver (Spec (.of k))] [IsProper p]
    {a b : ℤ} (h : a = b) (x : ChowGroup X a) :
    Eq.mp (congrArg (ChowGroup Y) h) (HodgeAtoms.Chow.ChowGroup.map k p x) =
      HodgeAtoms.Chow.ChowGroup.map k p (Eq.mp (congrArg (ChowGroup X) h) x) := by
  cases h
  rfl

/-- Isomorphic invertible sheaves have the same iterated first Chern cap operator. -/
theorem chernCapPow_iso {F : Type u} [Field F] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [X.Over (Spec (.of F))]
    [LocallyOfFiniteType (X ↘ Spec (.of F))]
    (M N : X.Modules) [SheafOfModules.isInvertible X M] [SheafOfModules.isInvertible X N]
    (e : M ≅ N) (d : ℕ) (k : ℤ) :
    HodgeAtoms.ChernOperators.chernCapPow F M d k =
      HodgeAtoms.ChernOperators.chernCapPow F N d k := by
  induction d generalizing k with
  | zero =>
    apply AddMonoidHom.ext
    intro β
    rw [HodgeAtoms.ChernOperators.chernCapPow_zero_apply,
      HodgeAtoms.ChernOperators.chernCapPow_zero_apply]
  | succ d ih =>
    apply AddMonoidHom.ext
    intro β
    rw [HodgeAtoms.ChernOperators.chernCapPow_succ_apply,
      HodgeAtoms.ChernOperators.chernCapPow_succ_apply]
    rw [ih k]
    rw [HodgeAtoms.Chow.ChowGroup.chernCap_iso F M N e]

/-- The complexified rational first Chern class is natural under pullback between smooth
complex schemes. -/
theorem rationalToComplex_firstChern_pullback
    (Z T : Over (Spec (.of ℂ))) (e d : ℕ)
    [Smooth Z.hom] [SmoothOfRelativeDimension e Z.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    [Smooth T.hom] [SmoothOfRelativeDimension d T.hom]
    [LocallyOfFiniteType T.hom] [QuasiCompact T.hom]
    [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)]
    [T2Space (ComplexPoint T)] [SecondCountableTopology (ComplexPoint T)]
    (hSepZ : Z.left.IsSeparated) (hSepT : T.left.IsSeparated)
    (f : Z ⟶ T) (L : InvertibleSheaf T.left) :
    rationalToComplexCohomology (TopCat.of (ComplexPoint Z)) 2
        (show (TopCat.of (ComplexPoint Z)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) 2 from
          rationalAlgebraicLineBundleFirstChernClass Z hSepZ
            ((InvertibleSheaf.pullback f.left).obj L)) =
      TopCat.singularCohomologyMap (complexAnalytification.map f) 2
        (rationalToComplexCohomology (TopCat.of (ComplexPoint T)) 2
          (show (TopCat.of (ComplexPoint T)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
              (ModuleCat.of ℚ ℚ) 2 from
            rationalAlgebraicLineBundleFirstChernClass T hSepT L)) := by
  let TZ := TopCat.of (ComplexPoint Z)
  let TT := TopCat.of (ComplexPoint T)
  let rZ : TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    rationalAlgebraicLineBundleFirstChernClass Z hSepZ
      ((InvertibleSheaf.pullback f.left).obj L)
  let rT : TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    rationalAlgebraicLineBundleFirstChernClass T hSepT L
  have hZ : rZ = (integralCoefficientMap TZ 2).hom
      ((cochainModelComparison ℤ TZ 2).hom
        (HodgeAtoms.algebraicLineBundleFirstChernClass Z e
          ((InvertibleSheaf.pullback f.left).obj L))) :=
    HodgeAtoms.rationalFirstChern_eq_of_constantDimension Z e hSepZ _
  have hT : rT = (integralCoefficientMap TT 2).hom
      ((cochainModelComparison ℤ TT 2).hom
        (HodgeAtoms.algebraicLineBundleFirstChernClass T d L)) :=
    HodgeAtoms.rationalFirstChern_eq_of_constantDimension T d hSepT L
  have hpullInt : AlgebraicTopology.Singular.cohomologyMap ℤ 2
      (TopCat.ofHom (Point.continuousMap f))
        (HodgeAtoms.algebraicLineBundleFirstChernClass T d L) =
      HodgeAtoms.algebraicLineBundleFirstChernClass Z e
        ((InvertibleSheaf.pullback f.left).obj L) :=
    HodgeAtoms.algebraicLineBundleFirstChernClass_pullback Z T e d f L
  have hnat := HodgeAtoms.integralCoefficientMap_cochainModelComparison_natural 2
    (complexAnalytification.map f)
    (HodgeAtoms.algebraicLineBundleFirstChernClass T d L)
  have hRat : rZ = TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) (complexAnalytification.map f) 2 rT := by
    rw [hZ, hT, ← hpullInt]
    have hnat' := hnat
    simp only [ModuleCat.hom_comp, ModuleCat.comp_apply] at hnat' ⊢
    exact hnat'
  have hNatC := HodgeAtoms.rationalToComplexCohomology_naturality (X := TZ) (Y := TT)
    (complexAnalytification.map f) 2 rT
  change rationalToComplexCohomology TZ 2 rZ =
    TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (complexAnalytification.map f) 2
      (rationalToComplexCohomology TT 2 rT)
  rw [hRat]
  exact hNatC.symm

/-- The cap-on-singular geometric case: for a proper map `a : G -> W` and a cycle `y` on `G`,
pairing the cup of an arbitrary `D₁` with a class `A` whose pullback along `a` is the pullback of
the `d`-fold Chern class from `T`, against the cycle class of `a_* y`, equals the pairing of `D₁`
with the cycle class of `a_*(c₁(b^* L)^d ∩ y)`. -/
theorem capOnSingular
    (T W G : Over (Spec (.of ℂ))) (d : ℕ)
    [AlgebraicGeometry.IsIntegral T.left] [IsLocallyNoetherian T.left] [IsProjective T.hom]
    [Smooth T.hom] [SmoothOfRelativeDimension d T.hom]
    [LocallyOfFiniteType (T.left ↘ Spec (.of ℂ))]
    [T2Space (ComplexPoint T)] [SecondCountableTopology (ComplexPoint T)]
    [AlgebraicGeometry.IsIntegral W.left] [IsLocallyNoetherian W.left] [IsProjective W.hom]
    [LocallyOfFiniteType (W.left ↘ Spec (.of ℂ))]
    [IsLocallyNoetherian G.left] [IsProjective G.hom]
    [LocallyOfFiniteType (G.left ↘ Spec (.of ℂ))]
    (a : G ⟶ W) [IsProper a.left] (b : G ⟶ T)
    (hSepT : T.left.IsSeparated)
    (L : InvertibleSheaf T.left)
    (D1 : (TopCat.of (ComplexPoint W)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) 2)
    (A : (TopCat.of (ComplexPoint W)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) (2 * d))
    (hA : TopCat.singularCohomologyMap (complexAnalytification.map a) (2 * d) A =
      TopCat.singularCohomologyMap (complexAnalytification.map b) (2 * d)
        ((singularCohomologyCupPower (TopCat.of (ComplexPoint T))
          (rationalToComplexCohomology (TopCat.of (ComplexPoint T)) 2
            (show (TopCat.of (ComplexPoint T)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
                (ModuleCat.of ℚ ℚ) 2 from
              rationalAlgebraicLineBundleFirstChernClass T hSepT L))).1 d))
    (y : TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left (((1 + d : ℕ)) : ℤ)) :
    let TW := TopCat.of (ComplexPoint W)
    let hdegD : 2 + 2 * d = 2 * (1 + d) := by omega
    letI : SheafOfModules.isInvertible T.left L.obj := L.property
    letI : SheafOfModules.isInvertible G.left ((Scheme.Modules.pullback b.left).obj L.obj) :=
      inferInstance
    mixedKroneckerPairing ℂ TW (2 * (1 + d))
        (TW.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          2 (2 * d) (2 * (1 + d)) hdegD D1 A)
        (projectiveCycleClass W (((1 + d : ℕ)) : ℤ)
          ((1 : ℚ) ⊗ₜ[ℤ]
            (HodgeAtoms.Chow.ChowGroup.map ℂ a.left y))) =
      mixedKroneckerPairing ℂ TW 2 D1
        (projectiveCycleClass W 1
          ((1 : ℚ) ⊗ₜ[ℤ]
            (HodgeAtoms.Chow.ChowGroup.map ℂ a.left
              (HodgeAtoms.ChernOperators.chernCapPow ℂ
                ((Scheme.Modules.pullback b.left).obj L.obj) d 1
                (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left)
                  (by push_cast; omega : (((1 + d : ℕ)) : ℤ) = (1 : ℤ) + (d : ℤ))) y))))) := by
  intro TW hdegD
  letI : SheafOfModules.isInvertible T.left L.obj := L.property
  letI : SheafOfModules.isInvertible G.left ((Scheme.Modules.pullback b.left).obj L.obj) :=
    inferInstance
  haveI : AlgebraicGeometry.IsNoetherian G.left :=
    AlgebraicGeometry.isNoetherian_of_isProjective G
  have hdegY : (((1 + d : ℕ)) : ℤ) = (1 : ℤ) + (d : ℤ) := by push_cast; omega
  have cast_zero : ∀ {m n : ℤ} (h : m = n),
      Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) h) (0 : TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left m) = 0 := by
    intro m n h
    cases h
    rfl
  have cast_add : ∀ {m n : ℤ} (h : m = n) (x y : TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left m),
      Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) h) (x + y) =
        Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) h) x +
          Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) h) y := by
    intro m n h x y
    cases h
    rfl
  -- additive maps for the two sides of the identity
  let aDeg : TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left (((1 + d : ℕ)) : ℤ) →+
      TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left (((1 + d : ℕ)) : ℤ) :=
    HodgeAtoms.Chow.ChowGroup.map ℂ a.left
  let cycDeg : TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left (((1 + d : ℕ)) : ℤ) →+
      Homology ℚ TW (2 * (1 + d)) :=
    { toFun := fun c => projectiveCycleClass W (((1 + d : ℕ)) : ℤ)
        ((1 : ℚ) ⊗ₜ[ℤ] c)
      map_zero' := by rw [TensorProduct.tmul_zero, map_zero]
      map_add' := by
        intro x y
        rw [TensorProduct.tmul_add, map_add] }
  let cycOne : TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left 1 →+ Homology ℚ TW 2 :=
    { toFun := fun c => projectiveCycleClass W 1 ((1 : ℚ) ⊗ₜ[ℤ] c)
      map_zero' := by rw [TensorProduct.tmul_zero, map_zero]
      map_add' := by
        intro x y
        rw [TensorProduct.tmul_add, map_add] }
  let evDeg : Homology ℚ TW (2 * (1 + d)) →+ ℂ :=
    AddMonoidHom.mk'
      (fun z => mixedKroneckerPairing ℂ TW (2 * (1 + d))
        (TW.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          2 (2 * d) (2 * (1 + d)) hdegD D1 A) z)
      (by intro z1 z2; simp only [map_add])
  let evOne : Homology ℚ TW 2 →+ ℂ :=
    AddMonoidHom.mk' (fun z => mixedKroneckerPairing ℂ TW 2 D1 z)
      (by intro z1 z2; simp only [map_add])
  let castG : TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left (((1 + d : ℕ)) : ℤ) →+
      TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left ((1 : ℤ) + (d : ℤ)) :=
    { toFun := fun z => Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) hdegY) z
      map_zero' := cast_zero hdegY
      map_add' := cast_add hdegY }
  let capG : TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left (((1 + d : ℕ)) : ℤ) →+ TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left 1 :=
    (HodgeAtoms.ChernOperators.chernCapPow ℂ
      ((Scheme.Modules.pullback b.left).obj L.obj) d 1).comp castG
  let aOne : TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left 1 →+ TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left 1 :=
    HodgeAtoms.Chow.ChowGroup.map ℂ a.left
  let Lmap : TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left (((1 + d : ℕ)) : ℤ) →+ ℂ :=
    evDeg.comp (cycDeg.comp aDeg)
  let Rmap : TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left (((1 + d : ℕ)) : ℤ) →+ ℂ :=
    evOne.comp (cycOne.comp (aOne.comp capG))
  -- reduction to single points
  have hLR : ∀ z, Lmap z = Rmap z := by
    -- resolution of each point
    have hpoint : ∀ (x : G.left) (hx : x ∈ pointsOfDimension G.left (((1 + d : ℕ)) : ℤ)),
        Lmap (TauCeti.AlgebraicGeometry.Chow.cycleClass
          ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
            HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩) =
        Rmap (TauCeti.AlgebraicGeometry.Chow.cycleClass
          ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
            HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩) := by
      intro x hx
      obtain ⟨V, Z, i, r, -, hZi, hicl, hrange, hdimV, hProjR, hBir, hProjZ,
        hSmoothZ, hConnZ, hdimZ, hpt, hres⟩ :=
        HodgeAtoms.exists_resolution_over_point G (1 + d) x hx
      haveI : AlgebraicGeometry.IsIntegral Z.left := hZi
      haveI : LocallyOfFiniteType Z.hom := inferInstance
      haveI : IsLocallyNoetherian Z.left :=
        LocallyOfFiniteType.isLocallyNoetherian Z.hom
      haveI : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType Z.hom)
      haveI : QuasiCompact Z.hom := inferInstance
      haveI : AlgebraicGeometry.IsSeparated Z.hom := inferInstance
      haveI : (Spec (.of ℂ)).IsSeparated := inferInstance
      have hSepZ : Z.left.IsSeparated :=
        AlgebraicGeometry.Scheme.IsSeparated.of_isSeparated Z.hom
      have horient := HodgeAtoms.analytic_manifold_orientation_fundamental_class (1 + d) Z
      haveI : T2Space (ComplexPoint Z) := horient.1.2.2.1
      haveI : SecondCountableTopology (ComplexPoint Z) := horient.1.2.2.2.1
      let p : Z ⟶ G := r ≫ i
      haveI : IsProper p.left := HodgeAtoms.isProper_left_of_isProjective p
      have hξ : genericPoint Z.left ∈ pointsOfDimension Z.left (((1 + d : ℕ)) : ℤ) :=
        HodgeAtoms.genericPoint_mem_pointsOfDimension_of_smooth Z (1 + d)
      let yx : TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left (((1 + d : ℕ)) : ℤ) :=
        TauCeti.AlgebraicGeometry.Chow.cycleClass
          ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
            HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩
      let yZ : TauCeti.AlgebraicGeometry.Chow.ChowGroup Z.left (((1 + d : ℕ)) : ℤ) :=
        TauCeti.AlgebraicGeometry.Chow.cycleClass
          ⟨Function.locallyFinsuppWithin.single (genericPoint Z.left) (1 : ℤ),
            HodgeAtoms.Chow.single_mem_cyclesOfDimension hξ⟩
      have hpushZ : HodgeAtoms.Chow.ChowGroup.map ℂ p.left yZ = yx := by
        exact HodgeAtoms.chowMap_point p hξ hx hpt hres
      haveI : IsProper (p ≫ a).left := by
        rw [Over.comp_left]
        infer_instance
      -- the two sides after moving to the smooth resolution
      have hpush_cycle : HodgeAtoms.Chow.ChowGroup.map ℂ a.left yx =
          HodgeAtoms.Chow.ChowGroup.map ℂ (p ≫ a).left yZ := by
        rw [← hpushZ]
        change HodgeAtoms.Chow.ChowGroup.map ℂ a.left
            (HodgeAtoms.Chow.ChowGroup.map ℂ p.left yZ) =
          HodgeAtoms.Chow.ChowGroup.map ℂ (p.left ≫ a.left) yZ
        rw [HodgeAtoms.Chow.ChowGroup.map_comp (k := ℂ) (p := p.left) (q := a.left)]
        rfl
      -- S4 on the smooth resolution
      let aZ : Z ⟶ W := p ≫ a
      let bZ : Z ⟶ T := p ≫ b
      let TZ := complexAnalytification.obj Z
      let TT := complexAnalytification.obj T
      let TWc := complexAnalytification.obj W
      let LZ : InvertibleSheaf Z.left := (InvertibleSheaf.pullback bZ.left).obj L
      haveI : SmoothOfRelativeDimension (1 + d) Z.hom := hSmoothZ
      haveI : Smooth Z.hom := SmoothOfRelativeDimension.smooth (1 + d) Z.hom
      haveI : SheafOfModules.isInvertible Z.left LZ.obj := LZ.property
      let rT : TT.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
        rationalAlgebraicLineBundleFirstChernClass T hSepT L
      let rZ : TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
        rationalAlgebraicLineBundleFirstChernClass Z hSepZ LZ
      let AT : TT.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d) :=
        (singularCohomologyCupPower TT (rationalToComplexCohomology TT 2 rT)).1 d
      let AZ : TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d) :=
        (singularCohomologyCupPower TZ (rationalToComplexCohomology TZ 2 rZ)).1 d
      let DZ : TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
        TopCat.singularCohomologyMap (complexAnalytification.map aZ) 2 D1
      let wZ : TauCeti.AlgebraicGeometry.Chow.ChowGroup Z.left 1 :=
        HodgeAtoms.ChernOperators.chernCapPow ℂ LZ.obj d 1
          (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup Z.left) hdegY) yZ)
      let wG : TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left 1 :=
        HodgeAtoms.ChernOperators.chernCapPow ℂ
          ((Scheme.Modules.pullback b.left).obj L.obj) d 1
          (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) hdegY) yx)
      let cupDA : TWc.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
          (2 * (1 + d)) :=
        TWc.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          2 (2 * d) (2 * (1 + d)) hdegD D1 A
      let sz : Homology ℚ TZ (2 * (1 + d)) :=
        projectiveCycleClass Z (((1 + d : ℕ)) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] yZ)
      let zZ1 : Homology ℚ TZ 2 :=
        projectiveCycleClass Z 1 ((1 : ℚ) ⊗ₜ[ℤ] wZ)
      -- naturality of the complexified rational first Chern class
      have hCnat : rationalToComplexCohomology TZ 2 rZ =
          TopCat.singularCohomologyMap (complexAnalytification.map bZ) 2
            (rationalToComplexCohomology TT 2 rT) := by
        change rationalToComplexCohomology (TopCat.of (ComplexPoint Z)) 2
          (show (TopCat.of (ComplexPoint Z)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
              (ModuleCat.of ℚ ℚ) 2 from
            rationalAlgebraicLineBundleFirstChernClass Z hSepZ
              ((InvertibleSheaf.pullback bZ.left).obj L)) =
          TopCat.singularCohomologyMap (complexAnalytification.map bZ) 2
            (rationalToComplexCohomology (TopCat.of (ComplexPoint T)) 2
              (show (TopCat.of (ComplexPoint T)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
                  (ModuleCat.of ℚ ℚ) 2 from
                rationalAlgebraicLineBundleFirstChernClass T hSepT L))
        exact rationalToComplex_firstChern_pullback Z T (1 + d) d hSepZ hSepT bZ L
      have hbZ_pow : TopCat.singularCohomologyMap (complexAnalytification.map bZ) (2 * d) AT =
          AZ := by
        dsimp only [AT, AZ]
        rw [HodgeAtoms.cupPower_map (complexAnalytification.map bZ)
          (rationalToComplexCohomology TT 2 rT) d]
        rw [← hCnat]
      have hA' : TopCat.singularCohomologyMap (complexAnalytification.map a) (2 * d) A =
          TopCat.singularCohomologyMap (complexAnalytification.map b) (2 * d) AT := by
        change TopCat.singularCohomologyMap (complexAnalytification.map a) (2 * d) A =
          TopCat.singularCohomologyMap (complexAnalytification.map b) (2 * d)
            ((singularCohomologyCupPower (TopCat.of (ComplexPoint T))
              (rationalToComplexCohomology (TopCat.of (ComplexPoint T)) 2
                (show (TopCat.of (ComplexPoint T)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
                    (ModuleCat.of ℚ ℚ) 2 from
                  rationalAlgebraicLineBundleFirstChernClass T hSepT L))).1 d)
        exact hA
      have hcomp_aZ : TopCat.singularCohomologyMap (complexAnalytification.map aZ) (2 * d) A =
          TopCat.singularCohomologyMap (complexAnalytification.map p) (2 * d)
            (TopCat.singularCohomologyMap (complexAnalytification.map a) (2 * d) A) := by
        dsimp only [aZ]
        rw [Functor.map_comp]
        exact singularCohomologyMap_comp_apply (complexAnalytification.map p)
          (complexAnalytification.map a) (2 * d) A
      have hcomp_bZ : TopCat.singularCohomologyMap (complexAnalytification.map bZ) (2 * d) AT =
          TopCat.singularCohomologyMap (complexAnalytification.map p) (2 * d)
            (TopCat.singularCohomologyMap (complexAnalytification.map b) (2 * d) AT) := by
        dsimp only [bZ]
        rw [Functor.map_comp]
        exact singularCohomologyMap_comp_apply (complexAnalytification.map p)
          (complexAnalytification.map b) (2 * d) AT
      have hAZeq : TopCat.singularCohomologyMap (complexAnalytification.map aZ) (2 * d) A =
          AZ := by
        rw [hcomp_aZ, hA', ← hcomp_bZ]
        exact hbZ_pow
      -- left-hand side moved to the resolution and compared with the pairing of `DZ ∪ AZ`
      have hL1 : mixedKroneckerPairing ℂ TW (2 * (1 + d)) cupDA
            (projectiveCycleClass W (((1 + d : ℕ)) : ℤ)
              ((1 : ℚ) ⊗ₜ[ℤ] (HodgeAtoms.Chow.ChowGroup.map ℂ a.left yx))) =
          mixedKroneckerPairing ℂ TW (2 * (1 + d)) cupDA
            (homologyMap ℚ (2 * (1 + d)) (complexAnalytification.map aZ) sz) := by
        have hpush_cycle' : HodgeAtoms.Chow.ChowGroup.map ℂ a.left yx =
            HodgeAtoms.Chow.ChowGroup.map ℂ aZ.left yZ := hpush_cycle
        have htmulDeg : (1 : ℚ) ⊗ₜ[ℤ]
              (HodgeAtoms.Chow.ChowGroup.map ℂ aZ.left yZ) =
            TensorProduct.map LinearMap.id
              (HodgeAtoms.Chow.ChowGroup.map ℂ aZ.left).toIntLinearMap
              ((1 : ℚ) ⊗ₜ[ℤ] yZ) := by
          rw [TensorProduct.map_tmul]
          simp
        rw [hpush_cycle', htmulDeg]
        exact congrArg (mixedKroneckerPairing ℂ TW (2 * (1 + d)) cupDA)
          (HodgeAtoms.projectiveCycleClass_proper_pushforward Z W aZ (1 + d)
            ((1 : ℚ) ⊗ₜ[ℤ] yZ))
      have hL2 : mixedKroneckerPairing ℂ TW (2 * (1 + d)) cupDA
            (homologyMap ℚ (2 * (1 + d)) (complexAnalytification.map aZ) sz) =
          mixedKroneckerPairing ℂ TZ (2 * (1 + d))
            (TopCat.singularCohomologyMap (complexAnalytification.map aZ)
              (2 * (1 + d)) cupDA) sz :=
        (HodgeAtoms.mixedKroneckerPairing_naturality ℂ (complexAnalytification.map aZ)
          (2 * (1 + d)) cupDA sz).symm
      have hL3 : mixedKroneckerPairing ℂ TZ (2 * (1 + d))
            (TopCat.singularCohomologyMap (complexAnalytification.map aZ)
              (2 * (1 + d)) cupDA) sz =
          mixedKroneckerPairing ℂ TZ (2 * (1 + d))
            (TZ.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
              2 (2 * d) (2 * (1 + d)) hdegD DZ AZ) sz := by
        have hcup_nat := TopCat.singularCup_naturality (complexAnalytification.map aZ) ℂ
          (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom 2 (2 * d)
          (2 * (1 + d)) hdegD D1 A
        dsimp only [cupDA]
        rw [← hcup_nat, hAZeq]
        dsimp only [DZ]
        rfl
      have hS4 := smooth_complex_cup_chernCapPow Z (1 + d) hSepZ LZ d yZ DZ
      have hLHS' : mixedKroneckerPairing ℂ TW (2 * (1 + d)) cupDA
            (projectiveCycleClass W (((1 + d : ℕ)) : ℤ)
              ((1 : ℚ) ⊗ₜ[ℤ] (HodgeAtoms.Chow.ChowGroup.map ℂ a.left yx))) =
          mixedKroneckerPairing ℂ TZ 2 DZ zZ1 := by
        rw [hL1, hL2, hL3]
        exact hS4
      -- right-hand side: move the Chern cap and the cycle class to the resolution
      have hcast_yx : Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) hdegY) yx =
          HodgeAtoms.Chow.ChowGroup.map ℂ p.left
            (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup Z.left) hdegY) yZ) := by
        rw [← hpushZ]
        exact cast_chowGroup_map (k := ℂ) p.left hdegY yZ
      have hS3 := properPushforward_chernCapPow (k := ℂ) (X := Z.left) (Y := G.left)
        p.left ((Scheme.Modules.pullback b.left).obj L.obj) d 1
        (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup Z.left) hdegY) yZ)
      have hcapG : wG = HodgeAtoms.Chow.ChowGroup.map ℂ p.left
          (HodgeAtoms.ChernOperators.chernCapPow ℂ
            ((Scheme.Modules.pullback p.left).obj
              ((Scheme.Modules.pullback b.left).obj L.obj)) d 1
            (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup Z.left) hdegY) yZ)) := by
        dsimp only [wG]
        rw [hcast_yx]
        exact hS3
      let ePull : (Scheme.Modules.pullback p.left).obj
            ((Scheme.Modules.pullback b.left).obj L.obj) ≅ LZ.obj :=
        (Scheme.Modules.pullbackComp p.left b.left).app L.obj
      have hcapIso := chernCapPow_iso (F := ℂ) _ _ ePull d 1
      have hcapG' : wG = HodgeAtoms.Chow.ChowGroup.map ℂ p.left wZ := by
        rw [hcapG]
        change HodgeAtoms.Chow.ChowGroup.map ℂ p.left
            ((HodgeAtoms.ChernOperators.chernCapPow ℂ
              ((Scheme.Modules.pullback p.left).obj
                ((Scheme.Modules.pullback b.left).obj L.obj)) d 1)
              (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup Z.left) hdegY) yZ)) =
          HodgeAtoms.Chow.ChowGroup.map ℂ p.left
            ((HodgeAtoms.ChernOperators.chernCapPow ℂ LZ.obj d 1)
              (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup Z.left) hdegY) yZ))
        rw [hcapIso]
      have hmap_aZ1 : HodgeAtoms.Chow.ChowGroup.map ℂ a.left
            (HodgeAtoms.Chow.ChowGroup.map ℂ p.left wZ) =
          HodgeAtoms.Chow.ChowGroup.map ℂ aZ.left wZ := by
        have h := HodgeAtoms.Chow.ChowGroup.map_comp (k := ℂ)
          (p := p.left) (q := a.left) (n := 1)
        exact (congrArg (fun f => f wZ) h).symm
      have hw_eq : HodgeAtoms.Chow.ChowGroup.map ℂ a.left wG =
          HodgeAtoms.Chow.ChowGroup.map ℂ aZ.left wZ := by
        rw [hcapG']
        exact hmap_aZ1
      have htmul1 : (1 : ℚ) ⊗ₜ[ℤ]
            (HodgeAtoms.Chow.ChowGroup.map ℂ aZ.left wZ) =
          TensorProduct.map LinearMap.id
            (HodgeAtoms.Chow.ChowGroup.map ℂ aZ.left).toIntLinearMap
            ((1 : ℚ) ⊗ₜ[ℤ] wZ) := by
        rw [TensorProduct.map_tmul]
        simp
      have hcyc1 : projectiveCycleClass W 1
            ((1 : ℚ) ⊗ₜ[ℤ] (HodgeAtoms.Chow.ChowGroup.map ℂ a.left wG)) =
          homologyMap ℚ 2 (complexAnalytification.map aZ)
            (projectiveCycleClass Z 1 ((1 : ℚ) ⊗ₜ[ℤ] wZ)) := by
        rw [hw_eq, htmul1]
        exact HodgeAtoms.projectiveCycleClass_proper_pushforward Z W aZ 1
          ((1 : ℚ) ⊗ₜ[ℤ] wZ)
      have hRHS' : mixedKroneckerPairing ℂ TW 2 D1
            (projectiveCycleClass W 1
              ((1 : ℚ) ⊗ₜ[ℤ] (HodgeAtoms.Chow.ChowGroup.map ℂ a.left wG))) =
          mixedKroneckerPairing ℂ TZ 2 DZ zZ1 := by
        rw [hcyc1]
        exact (HodgeAtoms.mixedKroneckerPairing_naturality ℂ
          (complexAnalytification.map aZ) 2 D1
          (projectiveCycleClass Z 1 ((1 : ℚ) ⊗ₜ[ℤ] wZ))).symm
      change Lmap yx = Rmap yx
      change mixedKroneckerPairing ℂ TW (2 * (1 + d)) cupDA
          (projectiveCycleClass W (((1 + d : ℕ)) : ℤ)
            ((1 : ℚ) ⊗ₜ[ℤ] (HodgeAtoms.Chow.ChowGroup.map ℂ a.left yx))) =
        mixedKroneckerPairing ℂ TW 2 D1
          (projectiveCycleClass W 1
            ((1 : ℚ) ⊗ₜ[ℤ]
              (HodgeAtoms.Chow.ChowGroup.map ℂ a.left
                (HodgeAtoms.ChernOperators.chernCapPow ℂ
                  ((Scheme.Modules.pullback b.left).obj L.obj) d 1
                  (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup G.left) hdegY) yx)))))
      exact hLHS'.trans hRHS'.symm
    intro z
    obtain ⟨α, rfl⟩ := TauCeti.AlgebraicGeometry.Chow.cycleClass_surjective z
    obtain ⟨s, hs, hα⟩ := HodgeAtoms.Chow.cyclesOfDimension_eq_sum_single α
    have hc : TauCeti.AlgebraicGeometry.Chow.cycleClass α =
        ∑ x ∈ s.attach,
          α.val x.1 • TauCeti.AlgebraicGeometry.Chow.cycleClass
            (⟨Function.locallyFinsuppWithin.single x.1 (1 : ℤ),
              HodgeAtoms.Chow.single_mem_cyclesOfDimension (hs x.1 x.2)⟩ :
                TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension G.left
                  (((1 + d : ℕ)) : ℤ)) := by
      conv_lhs => rw [hα]
      rw [map_sum]
      exact Finset.sum_congr rfl fun x _ => map_zsmul _ _ _
    rw [hc]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_zsmul, map_zsmul]
    exact congrArg (fun t => α.val x.1 • t) (hpoint x.1 (hs x.1 x.2))
  -- compare the goal with the additive map equality
  change Lmap y = Rmap y
  exact hLR y

end HodgeAtoms.Stack
