module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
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
/-- Multiplying a master family by `z ^ k` shifts its three Fourier images by
`k` in the loop exponent. -/
theorem masterFourierImages_convolution_zpow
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
    ∀ (k : ℕ) (g0 : D → (J →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ)
      (bx0 : Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (bt0 : Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (cz0 : Fin (r - 1) → (Λ × ℤ) → (J →₀ ℕ) → ℤ →
        OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
      MasterFourierImages X I r hr codimension g (J →₀ ℕ) g0 bx0 bt0 cz0 →
      MasterFourierImages X I r hr codimension g (J →₀ ℕ)
        (fun d m => localizedZ F ^ k * g0 d m)
        (fun l m z => bx0 l m (z - k)) (fun l m z => bt0 l m (z - k))
        (fun j l m z => cz0 j l m (z - k)) := by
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
  refine fun k => Nat.rec (motive := fun k => ∀ (g0 : D → (J →₀ ℕ) →
      LocalizedBorelLoopCohomology F ℂ)
      (bx0 : Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (bt0 : Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (cz0 : Fin (r - 1) → (Λ × ℤ) → (J →₀ ℕ) → ℤ →
        OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
      MasterFourierImages X I r hr codimension g (J →₀ ℕ) g0 bx0 bt0 cz0 →
      MasterFourierImages X I r hr codimension g (J →₀ ℕ)
        (fun d m => localizedZ F ^ k * g0 d m)
        (fun l m z => bx0 l m (z - k)) (fun l m z => bt0 l m (z - k))
        (fun j l m z => cz0 j l m (z - k))) ?_ ?_ k
  · intro g0 bx0 bt0 cz0 h0
    simpa using h0
  · intro k ih g0 bx0 bt0 cz0 h0
    -- Step 2: one factor `z`, via the affine lemma with `θ = 1`.
    have hzstep : ∀ (g0 : D → (J →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ)
        (bx0 : Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
        (bt0 : Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
        (cz0 : Fin (r - 1) → (Λ × ℤ) → (J →₀ ℕ) → ℤ →
          OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
        MasterFourierImages X I r hr codimension g (J →₀ ℕ) g0 bx0 bt0 cz0 →
        MasterFourierImages X I r hr codimension g (J →₀ ℕ)
          (fun d m => localizedZ F * g0 d m)
          (fun l m z => bx0 l m (z - 1)) (fun l m z => bt0 l m (z - 1))
          (fun j l m z => cz0 j l m (z - 1)) := by
      intro g0 bx0 bt0 cz0 h0
      have hz := masterFourierImages_affine X I r hr codimension g (J →₀ ℕ) (J →₀ ℕ)
        g0 bx0 bt0 cz0 h0 (fun m => m) (fun _ => 0)
        (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
        (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (by
          intro m
          show masterBorelRestrictionHom X.over I g 0 =
            (embedOrdinaryToLocalized (ComplexPoint X.over) 0 +
                (0 : ℂ) • localizedLambda (ComplexPoint X.over),
              embedOrdinaryToLocalized
                  (ComplexPoint (Over.mk (I.subschemeι ≫ X.structureMap))) 0 +
                (0 : ℂ) • localizedLambda
                  (ComplexPoint (Over.mk (I.subschemeι ≫ X.structureMap))),
              embedOrdinaryToLocalized
                  (ComplexPoint (Over.mk (I.blowUpπ ≫ X.structureMap))) 0 +
                (0 : ℂ) • localizedLambda
                  (ComplexPoint (Over.mk (I.blowUpπ ≫ X.structureMap))))
          rw [map_zero]
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp)
        (by intro m; simp)
        (by intro d k m; simp)
        (by intro d k m; simp)
        (by intro d m; simp)
      convert hz using 2
      · funext m; simp only [one_smul, add_zero] <;> rfl
      · funext m z; simp
      · funext m z
        have hbt : ∀ (a b dex : OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ),
            a = (1 : ℂ) • a + (0 + (0 : ℂ) • dex) * b := by
          intro a b dex; simp
        exact hbt _ _ _
      · funext l m z; simp
    have hz := hzstep _ _ _ _ (ih g0 bx0 bt0 cz0 h0)
    convert hz using 2
    · funext m; rw [pow_succ', mul_assoc]
    · funext m z; congr 1; push_cast; ring
    · funext m z; congr 1; push_cast; ring
    · funext l m z; congr 1; push_cast; ring

