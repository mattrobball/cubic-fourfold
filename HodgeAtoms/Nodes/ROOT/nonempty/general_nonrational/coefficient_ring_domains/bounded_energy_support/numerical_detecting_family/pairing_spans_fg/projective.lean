module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.numerical_detecting_family.pairing_spans_fg.chern_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.numerical_detecting_family.pairing_spans_fg.smooth_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.numerical_detecting_family.pairing_spans_fg.reduction_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation
import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import TauCeti.Topology.Triangulable.FiniteCWType
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Geometric
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Finiteness.Defs

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

/-- If a family of integral functionals on `A` factors through a finitely generated
abelian group `H`, then their span is finitely generated. -/
theorem fg_span_of_comp {A H ι : Type*} [AddCommGroup A] [AddCommGroup H]
    [Module.Finite ℤ H]
    (b : A →+ H) (ψ : ι → (H →+ ℤ)) (φ : ι → (A →+ ℤ))
    (hφ : ∀ (i : ι) (a : A), φ i a = ψ i (b a)) :
    (Submodule.span ℤ (Set.range φ)).FG := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' ℤ H
  let S : (H →+ ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ) :=
    { toFun := fun ψ =>
        { toFun := fun x' => ψ (π x')
          map_add' := fun x' y' => by simp
          map_smul' := fun c x' => by
            rw [map_smul]
            exact ψ.toIntLinearMap.map_smul c (π x') }
      map_add' := by intro x y; ext x'; simp
      map_smul' := by intro c x; ext x'; simp }
  have hS : Function.Injective S := by
    intro x y hxy
    ext h
    obtain ⟨x', hx'⟩ := hπ h
    have h2 := congrFun (congrArg DFunLike.coe hxy) x'
    change x (π x') = y (π x') at h2
    rw [← hx']
    exact h2
  haveI : Module.Finite ℤ (H →+ ℤ) := Module.Finite.of_injective S hS
  let T : (H →+ ℤ) →ₗ[ℤ] (A →+ ℤ) :=
    { toFun := fun ψ => ψ.comp b
      map_add' := by intro x y; ext a <;> simp [AddMonoidHom.comp_add]
      map_smul' := by intro c x; ext a <;> simp }
  have hle : Submodule.span ℤ (Set.range φ) ≤ LinearMap.range T := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨ψ i, ?_⟩
    ext a
    simp [T, hφ i a]
  exact Submodule.FG.of_le (Submodule.fg_range T) hle

/-- The factorisation statement `P(Y)` for `Y` projective over `ℂ`: every degree pairing
factors through a finitely generated abelian group. -/
theorem pairing_factor_projective {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ))
    [IsProper sY] [IsProjective sY] :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module.Finite ℤ M)
      (b : oneCycleGroup Y →+ M)
      (ψ : TauCeti.AlgebraicGeometry.InvertibleSheaf Y → (M →+ ℤ)),
      ∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) (z : oneCycleGroup Y),
        oneCyclePairing sY L z = ψ L (b z) := by
  classical
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  by_cases hY : Nonempty Y
  · haveI : IsProjective (Over.mk sY).hom := inferInstanceAs (IsProjective sY)
    have hredProj : IsProjective (Y.nilradical.subschemeι ≫ sY) := by
      obtain ⟨P⟩ := AlgebraicGeometry.IsProjective.nonempty_presentation (f := sY)
      haveI : IsClosedImmersion P.immersion := P.isClosedImmersion
      refine ⟨⟨P.ambientDimension, Y.nilradical.subschemeι ≫ P.immersion, ?_⟩⟩
      rw [Category.assoc, P.immersion_toBase]
    haveI : IsProjective (Y.nilradical.subschemeι ≫ sY) := hredProj
    haveI : IsProjective (Over.mk (Y.nilradical.subschemeι ≫ sY)).hom :=
      inferInstanceAs (IsProjective (Y.nilradical.subschemeι ≫ sY))
    haveI : AlgebraicGeometry.IsReduced (Over.mk (Y.nilradical.subschemeι ≫ sY)).left :=
      inferInstanceAs (AlgebraicGeometry.IsReduced Y.nilradical.subscheme)
    obtain ⟨x0⟩ := hY
    haveI : Nonempty Y.nilradical.subscheme :=
      ⟨(Stacks.AlgebraicGeometry.Scheme.homeomorphNilradicalSubscheme Y).symm x0⟩
    obtain ⟨d, hd⟩ : ∃ d : ℕ, topologicalKrullDim Y.nilradical.subscheme = (d : WithBot ℕ∞) := by
      haveI : CompactSpace Y.nilradical.subscheme :=
        QuasiCompact.compactSpace_of_compactSpace (Y.nilradical.subschemeι ≫ sY)
      have hne := TauCeti.AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType
        (Y.nilradical.subschemeι ≫ sY)
      induction hdim : topologicalKrullDim Y.nilradical.subscheme with
      | bot =>
          exfalso
          obtain ⟨x⟩ : Nonempty Y.nilradical.subscheme := inferInstance
          have h2 : (Order.height x : WithBot ℕ∞) ≤
              topologicalKrullDim Y.nilradical.subscheme :=
            TauCeti.height_le_topologicalKrullDim x
          rw [hdim] at h2
          exact (not_le.mpr (WithBot.bot_lt_coe _)) h2
      | coe n =>
          cases n using ENat.recTopCoe with
          | top => exfalso; exact hne (hdim.trans rfl)
          | coe d => exact ⟨d, by simp [hdim]⟩
    obtain ⟨N, K, hfin, -, ⟨e⟩⟩ :=
      HodgeAtoms.finiteTriangulation (Over.mk (Y.nilradical.subschemeι ≫ sY)) d hd
    haveI : Fintype K.faces := hfin.fintype
    have htri : TauCeti.IsTriangulable (ComplexPoint (Over.mk (Y.nilradical.subschemeι ≫ sY))) :=
      (Homeomorph.isTriangulable_iff e).mp
        (Geometry.SimplicialComplex.isTriangulable_space K (locallyFinite_of_finite _))
    haveI : TauCeti.FiniteCWType (ComplexPoint (Over.mk (Y.nilradical.subschemeι ≫ sY))) :=
      htri.finiteCWType
    haveI : TauCeti.FiniteCWType (ComplexPoint (Over.mk sY)) :=
      @Homeomorph.finiteCWType _ _ _ _ htri.finiteCWType
        (complexPointReductionHomeomorph (Over.mk sY)).symm
    haveI := TauCeti.finite_singularHomology_int_of_finiteCWType (ComplexPoint (Over.mk sY)) 2
    obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' ℤ
      (↥(((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (ComplexPoint (Over.mk sY)))))
    have hex := fun x : {y : Y // Order.height y = 1} => exists_smooth_curve_map sY x.1 x.2
    choose D iOver iSmooth iProj iConn φ hφ hdeg using hex
    set fOver : ∀ a : {y : Y // Order.height y = 1},
        Over.mk ((D a) ↘ Spec (.of ℂ)) ⟶ Over.mk sY :=
      fun a => Over.homMk (φ a) (hφ a) with hfOver
    set fundD : ∀ a : {y : Y // Order.height y = 1},
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of (ComplexPoint (Over.mk ((D a) ↘ Spec (.of ℂ))))) :=
      fun a => (TauCeti.uliftIntHomologyIso
        (TopCat.of (ComplexPoint (Over.mk ((D a) ↘ Spec (.of ℂ))))) 2).inv
        (-(Classical.choose (ExistsUnique.exists
          (@HodgeAtoms.integral_complex_fundamental_class 1 (Over.mk ((D a) ↘ Spec (.of ℂ)))
            (iSmooth a) (iProj a) (iConn a))))) with hfundD
    have hex2 : ∀ a : {y : Y // Order.height y = 1}, ∃ m : Fin n → ℤ,
        π m = (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom (Point.continuousMap (fOver a)))) (fundD a) :=
      fun a => hπ _
    choose elt helt using hex2
    let curveToFree : oneCycleGroup Y →+ FreeAddCommGroup {y : Y // Order.height y = 1} :=
      { toFun := fun z => Finsupp.toFreeAddCommGroup ((curveEquivalence Y) z)
        map_zero' := by simp
        map_add' := by intro z w; simp }
    let ψ : TauCeti.AlgebraicGeometry.InvertibleSheaf Y → ((Fin n → ℤ) →+ ℤ) := fun L =>
      { toFun := fun m => (((TopCat.of (ComplexPoint (Over.mk sY))).singularKronecker ℤ 2
          (TauCeti.firstChernClass ℂ
            (HodgeAtoms.generalAnalyticLineBundle (Over.mk sY) L).Fiber)).hom (π m)).down
        map_zero' := by simp
        map_add' := by intro a b; simp [map_add] }
    refine ⟨Fin n → ℤ, inferInstance, inferInstance,
      (FreeAddCommGroup.lift elt).comp curveToFree, ψ, ?_⟩
    intro L z
    have hsingle : ∀ a : {y : Y // Order.height y = 1},
        oneCyclePairing sY L ((curveEquivalence Y).symm (Finsupp.single a 1)) =
          ψ L (((FreeAddCommGroup.lift elt).comp curveToFree)
            ((curveEquivalence Y).symm (Finsupp.single a 1))) := by
      intro a
      have hb : ((FreeAddCommGroup.lift elt).comp curveToFree)
          ((curveEquivalence Y).symm (Finsupp.single a 1)) = elt a := by
        show FreeAddCommGroup.lift elt (Finsupp.toFreeAddCommGroup
          ((curveEquivalence Y) ((curveEquivalence Y).symm (Finsupp.single a 1)))) = elt a
        simp [Finsupp.toFreeAddCommGroup_single]
      calc oneCyclePairing sY L ((curveEquivalence Y).symm (Finsupp.single a 1))
          = ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (φ a)).obj L).eulerDegree ℂ :=
            (hdeg a L).symm
        _ = (((TopCat.of (ComplexPoint (Over.mk ((D a) ↘ Spec (.of ℂ))))).singularKronecker ℤ 2
              (TauCeti.firstChernClass ℂ (HodgeAtoms.generalAnalyticLineBundle
                (Over.mk ((D a) ↘ Spec (.of ℂ)))
                ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (φ a)).obj L)).Fiber)).hom
              (fundD a)).down := by
            letI : SmoothOfRelativeDimension 1 (Over.mk ((D a) ↘ Spec (.of ℂ))).hom :=
              iSmooth a
            letI : IsProjective (Over.mk ((D a) ↘ Spec (.of ℂ))).hom := iProj a
            letI : ConnectedSpace (Over.mk ((D a) ↘ Spec (.of ℂ))).left := iConn a
            exact (tauChern_eval (Over.mk ((D a) ↘ Spec (.of ℂ)))
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (φ a)).obj L)).symm
        _ = (((TopCat.of (ComplexPoint (Over.mk ((D a) ↘ Spec (.of ℂ))))).singularKronecker ℤ 2
              ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap (fOver a))) 2)
                (TauCeti.firstChernClass ℂ
                  (HodgeAtoms.generalAnalyticLineBundle (Over.mk sY) L).Fiber))).hom
              (fundD a)).down :=
            congrArg (fun τ => (((TopCat.of
              (ComplexPoint (Over.mk ((D a) ↘ Spec (.of ℂ))))).singularKronecker ℤ 2 τ).hom
                (fundD a)).down)
              (tauChern_pullback (Over.mk sY) (Over.mk ((D a) ↘ Spec (.of ℂ))) (fOver a) L)
        _ = (((TopCat.of (ComplexPoint (Over.mk sY))).singularKronecker ℤ 2
              (TauCeti.firstChernClass ℂ
                (HodgeAtoms.generalAnalyticLineBundle (Over.mk sY) L).Fiber)).hom
              (π (elt a))).down := by
            rw [helt a]
            exact congrArg ULift.down (CategoryTheory.ConcreteCategory.congr_hom
              (TopCat.singularKronecker_naturality
                (TopCat.ofHom (Point.continuousMap (fOver a))) ℤ 2
                (TauCeti.firstChernClass ℂ
                  (HodgeAtoms.generalAnalyticLineBundle (Over.mk sY) L).Fiber)) (fundD a))
        _ = ψ L (((FreeAddCommGroup.lift elt).comp curveToFree)
            ((curveEquivalence Y).symm (Finsupp.single a 1))) := by
          rw [hb]
          rfl
    have hkey : ∀ g : {y : Y // Order.height y = 1} →₀ ℤ,
        oneCyclePairing sY L ((curveEquivalence Y).symm g) =
          ψ L (((FreeAddCommGroup.lift elt).comp curveToFree) ((curveEquivalence Y).symm g)) := by
      intro g
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | single a n =>
        have hsmul : Finsupp.single a n = n • (Finsupp.single a 1) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsmul, map_smul ((curveEquivalence Y).symm), AddMonoidHom.map_zsmul,
          AddMonoidHom.map_zsmul, AddMonoidHom.map_zsmul]
        exact congrArg (n • ·) (hsingle a)
    have hz := hkey ((curveEquivalence Y) z)
    rw [LinearEquiv.symm_apply_apply] at hz
    exact hz
  · haveI : IsEmpty Y := not_nonempty_iff.mp hY
    refine ⟨ℤ, inferInstance, inferInstance, 0, fun _ => 0, ?_⟩
    intro L z
    have hz : z = 0 := by
      apply Subtype.ext
      ext x
      exact (IsEmpty.false x).elim
    simp [hz]

/-- For an integral scheme projective over `ℂ`, the integral span of the degree pairings
of invertible sheaves with one-cycles is finitely generated. -/
@[blueprint "pairing_spans_fg_of_isProjective"]
theorem pairing_spans_fg_of_isProjective {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ))
    [IsIntegral Y] [IsProjective sY] :
    (Submodule.span ℤ (Set.range (oneCyclePairing sY))).FG := by
  obtain ⟨M, hMadd, hMfin, b, ψ, hψ⟩ := pairing_factor_projective sY
  letI := hMadd
  letI := hMfin
  exact fg_span_of_comp b ψ (oneCyclePairing sY) (fun L z => hψ L z)
