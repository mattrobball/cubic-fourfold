module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.affine
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.translate
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.convolution_zpow
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.convolution_scalar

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
/-- One term of a convolution: a scalar and sign times `z ^ k` times a family
shifted by a bulk monomial `m₀`, with the curve degree translated by `d₀`, has
Fourier images given by the same scalar, sign, monomial shift, `z`-shift and
the translated images of the family. -/
@[blueprint "master_fourier_images_convolution_term"]
theorem masterFourierImages_convolution_term
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {J : Type} [LinearOrder J] (θ : J → ℤ) {B : Type} :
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
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    ∀ (f : B × ℕ → D → (J →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ)
      (bx : B × ℕ → Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (bt : B × ℕ → Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (cz : B × ℕ → Fin (r - 1) → (Λ × ℤ) → (J →₀ ℕ) → ℤ →
        OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)
      (b : B) (k n : ℕ) (d0 : D) (m0 : J →₀ ℕ) (c : ℂ),
      MasterFourierImages X I r hr codimension g (J →₀ ℕ) (f (b, n)) (bx (b, n))
        (bt (b, n)) (cz (b, n)) →
      MasterFourierImages X I r hr codimension g (J →₀ ℕ)
        (fun d m => if h : ∃ d', d = d0 + d' then
          (((if m0 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
            bulkKoszulSign θ (m0.toMultiset.sort ++ (m - m0).toMultiset.sort).get
            else 0 : ℤ) : ℂ) * c) •
            (localizedZ F ^ k * f (b, n) h.choose (m - m0)) else 0)
        (fun l m z => (((if m0 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
            bulkKoszulSign θ (m0.toMultiset.sort ++ (m - m0).toMultiset.sort).get
            else 0 : ℤ) : ℂ) * c) •
          bx (b, n) (l - coord d0) (m - m0) (z - k))
        (fun l m z => (((if m0 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
            bulkKoszulSign θ (m0.toMultiset.sort ++ (m - m0).toMultiset.sort).get
            else 0 : ℤ) : ℂ) * c) •
          bt (b, n) (l - coord d0) (m - m0) (z - k))
        (fun j l m z => (((if m0 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
            bulkKoszulSign θ (m0.toMultiset.sort ++ (m - m0).toMultiset.sort).get
            else 0 : ℤ) : ℂ) * c) •
          cz (b, n) j (l.1 - coord d0, l.2) (m - m0) (z - k)) := by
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
  let coord : D → Λ := fun d => lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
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
  refine fun f bx bt cz b k n d0 m0 c him => ?_
  classical
  set sgnF : (J →₀ ℕ) → ℤ := fun m => if m0 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
    bulkKoszulSign θ (m0.toMultiset.sort ++ (m - m0).toMultiset.sort).get else 0 with hsgnF
  have hcancelD : ∀ {a b c : D}, a + b = a + c → b = c :=
    fun h => Subtype.ext (add_left_cancel (congrArg Subtype.val h))
  -- Restriction commutes with complex scalars, through scalars restricted from
  -- the localized parameter ring.
  have him1 := masterFourierImages_convolution_scalar X I r hr codimension g
    _ _ _ _ m0 c sgnF him
  have hpowk := masterFourierImages_convolution_zpow X I r hr codimension g k _ _ _ _ him1
  -- Step 4: translate by `d0`.
  have hv : ∀ d' m,
      (if h : ∃ d'', d0 + d' = d0 + d'' then
        (((sgnF m : ℂ)) * c) • (localizedZ F ^ k * f (b, n) h.choose (m - m0))
        else 0) =
        localizedZ F ^ k * ((((sgnF m : ℂ)) * c) • f (b, n) d' (m - m0)) := by
    intro d' m
    have hc : (⟨d', rfl⟩ : ∃ d'', d0 + d' = d0 + d'').choose = d' :=
      hcancelD (⟨d', rfl⟩ : ∃ d'', d0 + d' = d0 + d'').choose_spec.symm
    rw [dite_eq_left ⟨d', rfl⟩, hc]
    simp only [mul_smul_comm]
  have hv0 : ∀ d, (∀ d', d ≠ d0 + d') → ∀ m,
      (if h : ∃ d'', d = d0 + d'' then
        (((sgnF m : ℂ)) * c) • (localizedZ F ^ k * f (b, n) h.choose (m - m0))
        else 0) = 0 := by
    intro d hd m
    exact dite_eq_right fun ⟨d'', hdd⟩ => hd d'' hdd
  have htr := masterFourierImages_translate X I r hr codimension g (J →₀ ℕ) d0
    _ (fun d m => if h : ∃ d', d = d0 + d' then
      (((sgnF m : ℂ)) * c) • (localizedZ F ^ k * f (b, n) h.choose (m - m0))
      else 0) _ _ _ hpowk hv hv0
  exact htr

end HodgeAtoms
