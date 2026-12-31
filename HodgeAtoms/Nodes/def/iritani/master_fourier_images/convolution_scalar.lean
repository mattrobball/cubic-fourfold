module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.affine
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.translate

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

open scoped Classical in
/-- The scalar, sign and monomial-shift step: multiplying a master family by a
scalar depending on the bulk monomial and shifting the monomial by `m₀` shifts
its three Fourier images in the same way. -/
theorem masterFourierImages_convolution_scalar
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {J : Type} [LinearOrder J] :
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
    let F := ComplexPoint W[X.over,I]
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    ∀ (f : D → (J →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ)
      (bx : Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (bt : Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (cz : Fin (r - 1) → (Λ × ℤ) → (J →₀ ℕ) → ℤ →
        OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
      (m0 : J →₀ ℕ) (c : ℂ) (sgnF : (J →₀ ℕ) → ℤ),
      MasterFourierImages X I r hr codimension g (J →₀ ℕ) f bx bt cz →
      MasterFourierImages X I r hr codimension g (J →₀ ℕ)
        (fun d m => (((sgnF m : ℂ)) * c) • f d (m - m0))
        (fun l m z => (((sgnF m : ℂ)) * c) • bx l (m - m0) z)
        (fun l m z => (((sgnF m : ℂ)) * c) • bt l (m - m0) z)
        (fun j l m z => (((sgnF m : ℂ)) * c) • cz j l (m - m0) z) := by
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
  let F := ComplexPoint W[X.over,I]
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  let Z := (masterCenterNormalData X I r hr codimension).1
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  letI : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.structureMap))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.structureMap))))
  letI : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.structureMap))) :=
    trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.structureMap)))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.structureMap))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.structureMap))))
  letI : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.structureMap))) :=
    trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.structureMap)))
  refine fun f bx bt cz m0 c sgnF him => ?_
  have hres_smul : ∀ (s : ℂ) (y : LocalizedBorelLoopCohomology F ℂ),
      masterBorelRestrictionHom X.over I g (s • y) =
        s • masterBorelRestrictionHom X.over I g y := by
    intro s y
    exact map_smul ((masterBorelRestrictionHom X.over I g).restrictScalars ℂ) s y
  -- Step 1: scalar, sign and monomial shift, via the affine lemma with `θ = 0`.
  have step1 := masterFourierImages_affine X I r hr codimension g (J →₀ ℕ) (J →₀ ℕ)
    f bx bt cz him
    (fun m => m - m0)
    (fun m => (((sgnF m : ℂ)) * c) • (1 : LocalizedBorelLoopCohomology F ℂ))
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun m => algebraMap ℂ (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (((sgnF m : ℂ)) * c))
    (fun m => algebraMap ℂ (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
      (((sgnF m : ℂ)) * c))
    (fun m => algebraMap ℂ (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (((sgnF m : ℂ)) * c))
    (by
      intro m
      have eX : embedOrdinaryToLocalized (ComplexPoint X.over)
          (algebraMap ℂ (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
            (((sgnF m : ℂ)) * c)) =
          algebraMap ℂ (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ)
            (((sgnF m : ℂ)) * c) := AlgHom.commutes _ _
      have eZ : embedOrdinaryToLocalized
          (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
          (algebraMap ℂ (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
            (((sgnF m : ℂ)) * c)) =
          algebraMap ℂ
            (LocalizedBorelLoopCohomology
              (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ)
            (((sgnF m : ℂ)) * c) := AlgHom.commutes _ _
      have eT : embedOrdinaryToLocalized (ComplexPoint Bl[X.over,I])
          (algebraMap ℂ (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
            (((sgnF m : ℂ)) * c)) =
          algebraMap ℂ (LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ)
            (((sgnF m : ℂ)) * c) := AlgHom.commutes _ _
      simp only [zero_smul, add_zero]
      rw [hres_smul, map_one]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show (((sgnF m : ℂ)) * c) •
            (1 : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ) = _
        rw [eX, Algebra.algebraMap_eq_smul_one]
      · show (((sgnF m : ℂ)) * c) •
            (1 : LocalizedBorelLoopCohomology
              (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) = _
        dsimp only
        rw [eZ, Algebra.algebraMap_eq_smul_one]
      · show (((sgnF m : ℂ)) * c) •
            (1 : LocalizedBorelLoopCohomology (ComplexPoint Bl[X.over,I]) ℂ) = _
        dsimp only
        rw [eT, Algebra.algebraMap_eq_smul_one])
    (by
      intro m
      have heq : LaurentPolynomial.C
          (algebraMap ℂ (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
            (((sgnF m : ℂ)) * c)) =
          algebraMap ℂ (LaurentPolynomial
            (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)) (((sgnF m : ℂ)) * c) := by
        rfl
      show LaurentPolynomial.C _ ∈ _
      rw [heq]
      exact Subalgebra.algebraMap_mem _ _)
    (by intro d k m; simp)
    (by intro d k m; simp)
    (by intro d m; simp)
  convert step1 using 2
  · funext m; simp [smul_mul_assoc]
  · funext m z; simp only [zero_smul, ← Algebra.smul_def]; rw [zero_add]
  · funext m z
    have hbtgen : ∀ (a b dex : OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
        (s : ℂ), s • a =
        (0 : ℂ) • b + (algebraMap ℂ _ s + (0 : ℂ) • dex) * a := by
      intro a b dex s
      simp only [zero_smul, add_zero, ← Algebra.smul_def]
      rw [zero_add]
    exact hbtgen _ _ _ _
  · funext l m z
    have hczgen : ∀ (a b c3 dex c1 : OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
        (s t1 t2 t3 : ℂ), t1 = 0 → t2 = 0 → t3 = 0 → s • a =
        t1 • b + (algebraMap ℂ _ s + t2 • dex) * a + t3 • c3 := by
      intro a b c3 dex c1 s t1 t2 t3 ht1 ht2 ht3
      rw [ht1, ht2, ht3]
      simp only [zero_smul, add_zero, ← Algebra.smul_def]
      rw [zero_add]
    exact hczgen _ _ _ _ 0 _ _ _ _ (by simp) (by simp) (by simp)

