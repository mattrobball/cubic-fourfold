module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.linear
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.finset_sum
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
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

/-- Fourier images on the blowup chamber depend linearly on the master series: if at one bulk
index a series is a finite linear combination of other series, then its blowup image at that
index is the same combination of their blowup images. -/
@[blueprint "master_fourier_images_blowup_linear"]
theorem masterFourierImages_blowup_linear
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (M M' : Type) {ν : Type} [Nonempty ν] (s : Finset ν) (α : ν → ℂ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    ∀ (f : ν → D → M → LocalizedBorelLoopCohomology F ℂ)
      (bx : ν → Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (bt : ν → Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (cz : ν → Fin (r-1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
      (f' : D → M' → LocalizedBorelLoopCohomology F ℂ)
      (bx' : Λ → M' → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (bt' : Λ → M' → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (cz' : Fin (r-1) → (Λ × ℤ) → M' → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
      (∀ i, MasterFourierImages X I r hr codimension g M (f i) (bx i) (bt i) (cz i)) →
      MasterFourierImages X I r hr codimension g M' f' bx' bt' cz' →
      ∀ (m : M) (m' : M'), (∀ d, f' d m' = ∑ i ∈ s, α i • f i d m) →
        ∀ l z, bt' l m' z = ∑ i ∈ s, α i • bt i l m z := by
  dsimp only
  intro f bx bt cz f' bx' bt' cz' h h' m m' hf l z
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ _)
  let : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    trivialTorusAction_continuousSMul _
  let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  obtain ⟨e', he', -, hbt', -⟩ :=
    (masterFourierImages_def X I r hr codimension g M' ▸ h' :)
  have hb := fun i => (masterFourierImages_def X I r hr codimension g M ▸ h i :)
  choose e he hX hbt hZ using hb
  obtain rfl : e = fun _ => e' := funext fun i => Subtype.ext ((he i).trans he'.symm)
  have hsum := fixedDivisorFourierImage_finset_sum (ComplexPoint Bl[X.over,I]) _ _ _ s α hbt
  have hrestr : ∀ d, (masterBorelRestrictionHom X.over I g (f' d m')).2.2 =
      (∑ i ∈ s, α i • fun (d : effectiveNumericalCurveClasses (W[X.over,I]).hom) (m : M) =>
        (masterBorelRestrictionHom X.over I g (f i d m)).2.2) d m := by
    intro d
    let R := masterBorelRestrictionHom X.over I g
    have h1 : R (∑ i ∈ s, α i • f i d m) = ∑ i ∈ s, α i • R (f i d m) :=
      (map_sum R _ _).trans (Finset.sum_congr rfl fun i _ =>
        LinearMap.map_smul_of_tower R.toLinearMap (α i) (f i d m))
    refine ((congrArg (fun y => (R y).2.2) (hf d)).trans (congrArg (fun y => y.2.2) h1)).trans ?_
    simp only [Finset.sum_apply, Pi.smul_apply, Prod.snd_sum, Prod.smul_snd]
    rfl
  refine (fixedDivisorFourierImage_unique (ComplexPoint Bl[X.over,I]) _ _ _ hbt' hsum
    (m := m') (m' := m) hrestr l z).trans ?_
  have happ : ∀ {A B C E : Type} [AddCommMonoid E] [Module ℂ E] (F : ν → A → B → C → E)
      (a : A) (b : B) (c : C), (∑ i ∈ s, α i • F i) a b c = ∑ i ∈ s, α i • F i a b c := by
    intro A B C E _ _ F a b c
    simp only [Finset.sum_apply, Pi.smul_apply]
  exact happ (E := OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ) bt l m z

end HodgeAtoms
