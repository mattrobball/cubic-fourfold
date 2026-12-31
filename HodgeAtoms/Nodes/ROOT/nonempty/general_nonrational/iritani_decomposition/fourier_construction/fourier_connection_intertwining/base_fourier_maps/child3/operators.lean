module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.complexified_tangent_chern_class
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps
import HodgeAtoms.Nodes.«def».iritani.master_center_normal_first_chern
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.affine
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.parameters
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation.lambda
import HodgeAtoms.Nodes.«def».iritani.master_blowup_stable_map_target.dimensions
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.lambda_directions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- An additive map to the integers along a line. -/
private theorem addHom_add_zsmul {A : Type} [AddCommGroup A] (f : A →+ ℤ) (u : A) (c : ℤ)
    (hu : f u = c) (l : A) (k : ℤ) : f (l + k • u) = f l + k * c := by
  rw [map_add, map_zsmul, hu, smul_eq_mul]

/-- Two sign rearrangements: a coefficient `a - (-1) b` is `a + 1 b`, and subtracting
`((-1) p) w` adds `(1 p) w`. -/
private theorem sub_neg_one_mul_smul_add_sub {V : Type} [AddCommGroup V] [Module ℂ V]
    (a b p : ℂ) (x y w : V) :
    (a - (-1) * b) • x + y - ((-1 : ℂ) * p) • w = (a + 1 * b) • x + y + ((1 : ℂ) * p) • w := by
  rw [neg_one_mul, neg_one_mul, neg_smul, sub_neg_eq_add, sub_neg_eq_add, one_mul, one_mul]

/-- `ι(0) + 1 · λ = λ` in the localized Borel cohomology of a space with the trivial action. -/
private theorem embed_zero_add_one_smul_lambda (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    embedOrdinaryToLocalized F 0 + (1 : ℂ) • localizedLambda F = localizedLambda F :=
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  (congrArg₂ (· + ·) (map_zero (embedOrdinaryToLocalized F)) (one_smul ℂ _)).trans (zero_add _)

/-- The negative of `ι(a) + c λ` is `ι(-a) + (-c) λ`. -/
private theorem neg_embed_add_smul_lambda (F : Type) [TopologicalSpace F]
    (a : OrdinaryCohomologyRing F ℂ) (c : ℂ) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    (-(embedOrdinaryToLocalized F a + c • localizedLambda F) =
      embedOrdinaryToLocalized F (-a) + (-c) • localizedLambda F) :=
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  (neg_add _ _).trans
    (congrArg₂ (· + ·) (map_neg (embedOrdinaryToLocalized F) a).symm (neg_smul c _).symm)

/-- The negative of `ι(a) + λ` is `ι(-a) + (-1) λ`. -/
private theorem neg_embed_add_lambda (F : Type) [TopologicalSpace F]
    (a : OrdinaryCohomologyRing F ℂ) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    (-(embedOrdinaryToLocalized F a + localizedLambda F) =
      embedOrdinaryToLocalized F (-a) + (-1 : ℂ) • localizedLambda F) :=
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  (neg_add _ _).trans
    (congrArg₂ (· + ·) (map_neg (embedOrdinaryToLocalized F) a).symm (neg_one_smul ℂ _).symm)

/-- Multiplication by the equivariant parameter `λ` on the three Fourier images: on `X` and `X̃` it is
`z` times the last coordinate plus the Kirwan value of `λ`, and on the center it is the same with the
shift of the ramified exponent. -/
@[blueprint "master_fourier_images_lambda_mul"]
theorem masterFourierImages_lambda_mul
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) (M : Type) :
    letI : IsProjective (W[X.over,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    let F := ComplexPoint W[X.over,I]
    let FX := ComplexPoint X.over
    let Ft := ComplexPoint Bl[X.over,I]
    let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
    letI : MulAction ℂˣ FX := Action.instMulAction (Action.trivial (V := Type) ℂˣ FX)
    letI : ContinuousSMul ℂˣ FX := trivialTorusAction_continuousSMul FX
    letI : MulAction ℂˣ Ft := Action.instMulAction (Action.trivial (V := Type) ℂˣ Ft)
    letI : ContinuousSMul ℂˣ Ft := trivialTorusAction_continuousSMul Ft
    letI : MulAction ℂˣ FZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ FZ)
    letI : ContinuousSMul ℂˣ FZ := trivialTorusAction_continuousSMul FZ
    let wt := lat.1.2.2.2
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Zv := (masterCenterNormalData X I r hr codimension).1
    let rho := (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.2.2.2.2.2.2
    let kir := equivariantRestrictionMaps g h rho r hr
    let lamξ : borelCohomology (ModuleCat.of ℂ ℂ) F 2 := (borelLambda F ℂ) 2
    ∀ (f : D → M → LocalizedBorelLoopCohomology F ℂ)
      (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (cz : Fin (r - 1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Zv.over) ℂ),
      MasterFourierImages X I r hr codimension g M f bx bt cz →
      MasterFourierImages X I r hr codimension g M
        (fun d m => localizedLambda F * f d m)
        (fun l m z => ((l.2 2 : ℤ) : ℂ) • bx l m (z - 1) +
          (DirectSum.of _ 2 (ConcreteCategory.hom (kir.1 2) lamξ) :
            OrdinaryCohomologyRing (ComplexPoint X.over) ℂ) * bx l m z)
        (fun l m z => ((l.2 2 : ℤ) : ℂ) • bt l m (z - 1) +
          (DirectSum.of _ 2 (ConcreteCategory.hom (kir.2.1 2) lamξ) :
            OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ) * bt l m z)
        (fun j l m z =>
          (((l.1.2 2 : ℤ) : ℂ) - (-1) * (((l.2 : ℂ) + (r : ℂ) / 2) / ((r : ℂ) - 1))) •
              cz j l m (z - 1) +
            (DirectSum.of _ 2 (ConcreteCategory.hom kir.2.2 lamξ) :
              OrdinaryCohomologyRing (ComplexPoint Zv.over) ℂ) * cz j l m z -
            ((-1 : ℂ) * lambdaPhase r j) • cz j (l.1, l.2 + 1) m z) := by
  letI : IsProjective (W[X.over,I]).hom :=
    (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let FX := ComplexPoint X.over
  let Ft := ComplexPoint Bl[X.over,I]
  let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
  letI : MulAction ℂˣ FX := Action.instMulAction (Action.trivial (V := Type) ℂˣ FX)
  letI : ContinuousSMul ℂˣ FX := trivialTorusAction_continuousSMul FX
  letI : MulAction ℂˣ Ft := Action.instMulAction (Action.trivial (V := Type) ℂˣ Ft)
  letI : ContinuousSMul ℂˣ Ft := trivialTorusAction_continuousSMul Ft
  letI : MulAction ℂˣ FZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ FZ)
  letI : ContinuousSMul ℂˣ FZ := trivialTorusAction_continuousSMul FZ
  refine fun f bx bt cz him => ?_
  have hlat := (equivariantCurveLattice_lambda_directions ℂ X.over I r hr codimension _ g).2
  have hkir := masterKirwanMaps_borelLambda X.over I r hr codimension g h
  have hrho := masterCenterNormalData_rho_eq X I r hr codimension
  have hpar := (masterBorelRestrictionHom_affine_mul X I g).1
  have key := masterFourierImages_affine X I r hr codimension g M M f bx bt cz him id
    (fun _ => localizedLambda (ComplexPoint W[X.over,I])) (fun _ _ => 0)
    (fun l _ => ((l.2 2 : ℤ) : ℂ)) (fun l _ => ((l.2 2 : ℤ) : ℂ)) (fun l _ => ((l.2 2 : ℤ) : ℂ))
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun m => hpar.trans (Prod.ext (embed_zero_add_one_smul_lambda FX).symm
      (Prod.ext (embed_zero_add_one_smul_lambda FZ).symm (embed_zero_add_one_smul_lambda Ft).symm)))
    (fun m => by rw [map_zero]; exact Subalgebra.zero_mem _)
    (fun d k m => ?_) (fun d k m => ?_) (fun d m => ?_)
  · convert key using 1
    · funext d m
      rw [zero_smul, zero_add]
      rfl
    · funext l m z
      rw [zero_mul, id]
      refine congrArg _ ?_
      exact (congrArg (· * bx l m z) ((congrArg _ hkir.1).trans (map_zero _))).trans (zero_mul _)
    · funext l m z
      rw [zero_add, id]
      exact congrArg _ (congrArg (· * bt l m z) ((congrArg _ hkir.2).trans (one_smul ℂ _).symm))
    · funext j l m z
      have h3 : (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint
          (masterCenterNormalData X I r hr codimension).1.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
          (ConcreteCategory.hom (equivariantRestrictionMaps g h
            (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.2.2.2.2.2.2 r hr).2.2
            ((borelLambda (ComplexPoint W[X.over,I]) ℂ) 2))) = (1 / ((r : ℂ) - 1)) • _ :=
        ((congrArg _ (kappaZ_borelLambda _ _ _ _ _ r hr)).trans
          ((DirectSum.lof ℂ ℕ _ 2).map_smul _ _)).trans
          (congrArg₂ (· • ·) (one_div _).symm hrho.symm)
      exact (sub_neg_one_mul_smul_add_sub _ _ _ _ _ _).trans (congrArg₂ (fun a b => a + b * cz j l m z +
        ((1 : ℂ) * lambdaPhase r j) • cz j (l.1, l.2 + 1) m z) rfl (h3.trans (zero_add _).symm))
  · have h0 := hlat (masterBlowupCurveEquiv X.over I d.val)
    change ((((_ : Fin 3 → ℤ) 2 + k * 1 : ℤ)) : ℂ) = _
    rw [h0]
    push_cast
    ring
  · have h0 := hlat (masterBlowupCurveEquiv X.over I d.val)
    change ((((_ : Fin 3 → ℤ) 2 + k * 1 : ℤ)) : ℂ) = _
    rw [h0]
    push_cast
    ring
  · have h0 := hlat (masterBlowupCurveEquiv X.over I d.val)
    exact (congrArg (fun q : ℤ => (q : ℂ)) h0).trans Int.cast_zero

/-- The connection `z ∂_z` in the coordinates of the fundamental solution on the three Fourier
images. On the master side it is `((w - wt - dim W + 1) / 2) z - c₁(W)`; on each fixed component it is
the same operator with the dimension and first Chern class of the component, with the shift of the
ramified exponent on the center. -/
@[blueprint "master_fourier_images_z_connection"]
theorem masterFourierImages_z_connection
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (M : Type) :
    letI : IsProjective (W[X.over,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    let F := ComplexPoint W[X.over,I]
    let FX := ComplexPoint X.over
    let Ft := ComplexPoint Bl[X.over,I]
    let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
    letI : MulAction ℂˣ FX := Action.instMulAction (Action.trivial (V := Type) ℂˣ FX)
    letI : ContinuousSMul ℂˣ FX := trivialTorusAction_continuousSMul FX
    letI : MulAction ℂˣ Ft := Action.instMulAction (Action.trivial (V := Type) ℂˣ Ft)
    letI : ContinuousSMul ℂˣ Ft := trivialTorusAction_continuousSMul Ft
    letI : MulAction ℂˣ FZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ FZ)
    letI : ContinuousSMul ℂˣ FZ := trivialTorusAction_continuousSMul FZ
    let wt := lat.1.2.2.2
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Zv := (masterCenterNormalData X I r hr codimension).1
    let rho := (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.2.2.2.2.2.2
    let cn (Y : SmoothProjectiveComplexVariety) : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
      DirectSum.of _ 2 ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) 2).hom.hom
        (complexifiedTangentChernClass Y))
    let dim (Y : SmoothProjectiveComplexVariety) : ℂ := TopologicalSpace.dim Y.scheme
    letI : AlgebraicGeometry.IsIntegral (W[X.over,I]).left := (masterBlowupStableMapTarget X I).1
    let dimW : ℂ := TopologicalSpace.dim (W[X.over,I]).left
    let res := masterBorelRestrictionEquiv X.over I r hr codimension g
    let Dexc : OrdinaryCohomologyRing Ft ℂ := DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)
    let tangentXt : OrdinaryCohomologyRing Ft ℂ := cn Xt
    let tangentZ : OrdinaryCohomologyRing FZ ℂ := cn Zv
    let cW := res.symm (embedOrdinaryToLocalized FX (cn X) - localizedLambda FX,
      embedOrdinaryToLocalized FZ (tangentZ + DirectSum.of _ 2 rho) + (1 - (r : ℂ)) • localizedLambda FZ,
      embedOrdinaryToLocalized Ft (tangentXt - Dexc) + localizedLambda Ft)
    ∀ (e : M → ℤ) (w : ℤ),
    ∀ (f : D → M → LocalizedBorelLoopCohomology F ℂ)
      (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (cz : Fin (r - 1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Zv.over) ℂ),
      MasterFourierImages X I r hr codimension g M f bx bt cz →
      MasterFourierImages X I r hr codimension g M
        (fun d m => ((((w : ℂ) - ((wt (coord d) + e m : ℤ) : ℂ) - dimW + 1) / 2) • localizedZ F - cW) * f d m)
        (fun l m z => (((w : ℂ) - ((wt l + e m : ℤ) : ℂ) - dim X) / 2) • bx l m (z - 1) - cn X * bx l m z)
        (fun l m z => (((w : ℂ) - ((wt l + e m : ℤ) : ℂ) - dim Xt) / 2) • bt l m (z - 1) - cn Xt * bt l m z)
        (fun j l m z => (((w : ℂ) - ((wt l.1 + e m : ℤ) : ℂ) + 2 * (l.2 : ℂ) - dim Zv) / 2) • cz j l m (z - 1) -
          cn Zv * cz j l m z + (((r : ℂ) - 1) * lambdaPhase r j) • cz j (l.1, l.2 + 1) m z) := by
  letI : IsProjective (W[X.over,I]).hom :=
    (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let FX := ComplexPoint X.over
  let Ft := ComplexPoint Bl[X.over,I]
  let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
  letI : MulAction ℂˣ FX := Action.instMulAction (Action.trivial (V := Type) ℂˣ FX)
  letI : ContinuousSMul ℂˣ FX := trivialTorusAction_continuousSMul FX
  letI : MulAction ℂˣ Ft := Action.instMulAction (Action.trivial (V := Type) ℂˣ Ft)
  letI : ContinuousSMul ℂˣ Ft := trivialTorusAction_continuousSMul Ft
  letI : MulAction ℂˣ FZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ FZ)
  letI : ContinuousSMul ℂˣ FZ := trivialTorusAction_continuousSMul FZ
  refine fun e w f bx bt cz him => ?_
  letI : AlgebraicGeometry.IsIntegral (W[X.over,I]).left := (masterBlowupStableMapTarget X I).1
  have hwt := (equivariantCurveLattice_lambda_directions ℂ X.over I r hr codimension _ g).1
  obtain ⟨d1, d2, d3⟩ := masterBlowup_dimensions X I r hr codimension
  have hrho := masterCenterNormalData_rho_eq X I r hr codimension
  have hr1 : (r : ℂ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (by omega : r ≠ 1))
  let wt := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
  have hw1 : wt (0, ![-1, 0, 1]) = -2 := (hwt (0, ![-1, 0, 1]) rfl).trans (by
    change 4 * (-1 : ℤ) + 2 * (r : ℤ) * 0 + 2 * 1 = -2
    ring)
  have hw2 : wt (0, ![0, 0, 1]) = 2 := (hwt (0, ![0, 0, 1]) rfl).trans (by
    change 4 * (0 : ℤ) + 2 * (r : ℤ) * 0 + 2 * 1 = 2
    ring)
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  let Zv := (masterCenterNormalData X I r hr codimension).1
  let rho := (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.2.2.2.2.2.2
  let cn (Y : SmoothProjectiveComplexVariety) : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    DirectSum.of _ 2 ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) 2).hom.hom
      (complexifiedTangentChernClass Y))
  let dimX : ℕ := TopologicalSpace.dim X.scheme
  let dimW : ℂ := TopologicalSpace.dim (W[X.over,I]).left
  have e1 : dimW = (dimX : ℂ) + 1 := 
    (congrArg (Nat.cast : ℕ → ℂ) d1).trans (Nat.cast_add_one _)
  have e2 : (TopologicalSpace.dim Xt.scheme : ℂ) = dimX := congrArg (fun n : ℕ => (n : ℂ)) d2
  have e3 : (TopologicalSpace.dim Zv.scheme : ℂ) + r = dimX := by
    exact_mod_cast congrArg (fun n : ℕ => (n : ℂ)) d3
  let Dexc : OrdinaryCohomologyRing Ft ℂ := DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)
  let tangentXt : OrdinaryCohomologyRing Ft ℂ := cn Xt
  let tangentZ : OrdinaryCohomologyRing FZ ℂ := cn Zv
  let v := (embedOrdinaryToLocalized FX (cn X) - localizedLambda FX,
    embedOrdinaryToLocalized FZ (tangentZ + DirectSum.of _ 2 rho) + (1 - (r : ℂ)) • localizedLambda FZ,
    embedOrdinaryToLocalized Ft (tangentXt - Dexc) + localizedLambda Ft)
  let cW := (masterBorelRestrictionEquiv X.over I r hr codimension g).symm v
  have hcW : masterBorelRestrictionHom X.over I g (-cW) = -v :=
    (map_neg _ cW).trans (congrArg Neg.neg
      ((masterBorelRestrictionEquiv_apply X.over I r hr codimension g cW).symm.trans
        ((masterBorelRestrictionEquiv X.over I r hr codimension g).apply_symm_apply v)))
  have key := masterFourierImages_affine X I r hr codimension g M M f bx bt cz him id
    (fun _ => -cW)
    (fun d m => ((w : ℂ) - ((wt ((equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1
      (masterBlowupCurveEquiv X.over I d.val)) + e m : ℤ) : ℂ) - dimW + 1) / 2)
    (fun l m => ((w : ℂ) - ((wt l + e m : ℤ) : ℂ) - (dimX : ℂ)) / 2)
    (fun l m => ((w : ℂ) - ((wt l + e m : ℤ) : ℂ) - (TopologicalSpace.dim Xt.scheme : ℂ)) / 2)
    (fun l m => ((w : ℂ) - ((wt l + e m : ℤ) : ℂ) - dimW + 1) / 2)
    (fun _ => 1) (fun _ => (r : ℂ) - 1) (fun _ => -1)
    (fun _ => -cn X) (fun _ => -(tangentZ + DirectSum.of _ 2 rho)) (fun _ => -(tangentXt - Dexc))
    (fun m => hcW.trans ?_) (fun m => ?_) (fun d k m => ?_) (fun d k m => ?_) (fun d m => rfl)
  · convert key using 1
    · funext d m
      rw [sub_eq_add_neg _ cW]
      rfl
    · funext l m z
      rw [sub_eq_add_neg, neg_mul]
      rfl
    · funext l m z
      have h1 : -(tangentXt - Dexc) + (-1 : ℂ) • Dexc = -tangentXt := by
        rw [neg_one_smul, neg_sub, sub_eq_add_neg, add_right_comm, add_neg_cancel, zero_add]
      refine Eq.trans ?_ (congrArg₂ (fun a b => a + b * bt l m z) rfl h1.symm)
      exact (sub_eq_add_neg _ _).trans (congrArg _ (neg_mul _ _).symm)
    · funext j l m z
      have h1 : ∀ q : OrdinaryCohomologyRing FZ ℂ, q = DirectSum.of _ 2 rho →
          -(tangentZ + DirectSum.of _ 2 rho) + (((r : ℂ) - 1) / ((r : ℂ) - 1)) • q =
            -tangentZ := fun q hq =>
        (congrArg (-(tangentZ + DirectSum.of _ 2 rho) + ·)
          (((congrArg (· • q) (div_self hr1)).trans (one_smul ℂ q)).trans hq)).trans
            (by rw [neg_add, neg_add_cancel_right])
      have h2 : ((w : ℂ) - ((wt l.1 + e m : ℤ) : ℂ) + 2 * (l.2 : ℂ) -
          (TopologicalSpace.dim Zv.scheme : ℂ)) / 2 =
          ((w : ℂ) - ((wt l.1 + e m : ℤ) : ℂ) - dimW + 1) / 2 +
            ((r : ℂ) - 1) * (((l.2 : ℂ) + (r : ℂ) / 2) / ((r : ℂ) - 1)) := by
        rw [mul_div_cancel₀ _ hr1, e1, ← e3]
        ring
      refine Eq.trans ?_ (congrArg₂ (fun a b => a • cz j l m (z - 1) + b * cz j l m z +
        (((r : ℂ) - 1) * lambdaPhase r j) • cz j (l.1, l.2 + 1) m z) h2 (h1 _ hrho).symm)
      exact congrArg (· + _) ((sub_eq_add_neg _ _).trans (congrArg _ (neg_mul _ _).symm))
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change -(embedOrdinaryToLocalized FX (cn X) - localizedLambda FX) =
        embedOrdinaryToLocalized FX (-cn X) + (1 : ℂ) • localizedLambda FX
      rw [map_neg, one_smul, neg_sub, sub_eq_neg_add]
    · change -(embedOrdinaryToLocalized FZ (tangentZ + DirectSum.of _ 2 rho) +
          (1 - (r : ℂ)) • localizedLambda FZ) =
        embedOrdinaryToLocalized FZ (-(tangentZ + DirectSum.of _ 2 rho)) +
          ((r : ℂ) - 1) • localizedLambda FZ
      exact (neg_embed_add_smul_lambda FZ _ _).trans
        (congrArg₂ (· + ·) rfl (congrArg (· • localizedLambda FZ) (neg_sub _ _)))
    · change -(embedOrdinaryToLocalized Ft (tangentXt - Dexc) + localizedLambda Ft) =
        embedOrdinaryToLocalized Ft (-(tangentXt - Dexc)) + (-1 : ℂ) • localizedLambda Ft
      exact neg_embed_add_lambda Ft _
  · refine laurentPolynomial_C_mem_center _ fun x => ?_
    have h1 := ordinaryCohomologyRing_commute_of_even FZ even_two
      ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Zv.over)) 2).hom.hom
        (complexifiedTangentChernClass Zv)) x
    have h2 := ordinaryCohomologyRing_commute_of_even FZ even_two rho x
    exact (h1.add_right h2).neg_right
  · change ((w : ℂ) - ((wt (_ + k • _) + e m : ℤ) : ℂ) - (dimX : ℂ)) / 2 = _
    rw [addHom_add_zsmul wt _ _ hw1, e1]
    push_cast
    ring
  · change ((w : ℂ) - ((wt (_ + k • _) + e m : ℤ) : ℂ) - (TopologicalSpace.dim Xt.scheme : ℂ)) / 2 = _
    rw [addHom_add_zsmul wt _ _ hw2, e1, e2]
    push_cast
    ring

end HodgeAtoms
