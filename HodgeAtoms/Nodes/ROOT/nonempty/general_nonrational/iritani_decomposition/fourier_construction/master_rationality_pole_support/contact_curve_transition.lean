module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_family_over_test
public import HodgeAtoms.Nodes.Concepts.scheme_section_cotangent_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_chart_cotangent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_chart_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_pullback_curve_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_cocone_family
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite TopologicalSpace
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Scheme.Modules
open scoped MonObj MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

open HodgeAtoms.Nodes.Concepts

open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.MarkedCurveSections
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
theorem contact_curve_transition
    (X : SmoothProjectiveComplexVariety) (act : ModObj (T₀).X X.over)
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint X.over)) :
    let a₀ := act
    let lifted : ModObj (T).X X.over := Mod.scalarRestriction contactTorusTransport.hom.hom X.over
    let hT : IsSplitTorusOver T :=
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack X T hT (n+1) β (𝟙 T)
    let Q := (stackActionQuotient T X₀.stack X₀.action).X
      ∀ (L : StackFiniteLocallyFreeModule Q),
        IsStableMapQuotientMarkedLine X T hT (n+1) β (𝟙 T) (Fin.last n) L →
    let H := stackActionQuotientSlicePresentation T X₀.stack X₀.action
    let W := sliceExtensionTotalComparison H.1 ⋙ H.2.val.functor
    ∀ y : Q.toSchPseudofunctor.CoGrothendieck,
      let v := W.obj y
      ∀ (r : v.base.base ⟶ ((torsorTotalSpace T).obj v.base).X), r ≫ v.base.fiber.π = 𝟙 _ →
      let z := coherentEquivariantMap_at T X₀.action ((torsorTotalSpace T).obj v.base)
        v.base.base r v.fiber
      ∀ (P : PointedPrestableFamily y.base (n+1)) (f : P.total ⟶ X.over.left),
        HEq P z.obj.of.obj.curve →
        HEq f (z.obj.of.obj.map ≫ Limits.pullback.fst X.over.hom v.base.base.hom) →
    let j := Fin.last n
    ∃ α : gwMarkedSectionCotangentLine P.toBase (P.marking j) ≅ (L.pullback y).obj,
    ∀ (w : Q.toSchPseudofunctor.CoGrothendieck) (a b : w ⟶ y),
    ∃ (R : PointedPrestableFamily w.base (n+1)) (φ ψ : R.total ⟶ P.total)
      (hφ : IsPullback φ R.toBase P.toBase a.base) (hψ : IsPullback ψ R.toBase P.toBase b.base)
      (eφ : R.marking j ≫ φ = a.base ≫ P.marking j)
      (eψ : R.marking j ≫ ψ = b.base ≫ P.marking j)
      (δ : gwMarkedSectionCotangentLine R.toBase (R.marking j) ≅ (L.pullback w).obj),
      ContactSectionChange X.over X₀.stack X₀.action y r w a b R.total (R.marking j)
        (φ ≫ f) (ψ ≫ f) ∧
      (pullback a.base).map α.hom ≫ (contactTransIso L a).hom =
        schemeSectionCotangentPullback P.toBase (P.marking j) R.toBase (R.marking j)
          a.base φ a.base hφ.w eφ ≫ δ.hom ∧
      (pullback b.base).map α.hom ≫ (contactTransIso L b).hom =
        schemeSectionCotangentPullback P.toBase (P.marking j) R.toBase (R.marking j)
          b.base ψ b.base hψ.w eψ ≫ δ.hom := by
  intro _a₀ _lifted hT X₀ Q L hL H W y v r hr z P f hP hf j
  obtain ⟨hG, hS, hC, d, i, b, M, hc, hi, ⟨iso⟩, hM, ⟨eL⟩⟩ :=
    (isStableMapQuotientMarkedLine_iff X T hT (n+1) β (𝟙 T) j L).mp hL
  obtain ⟨e, he, me, action⟩ := contact_cocone_family X hT n β hC d b hc i hi iso y r hr P f hP hf
  obtain ⟨α, hα⟩ := contact_chart_cotangent (Q := Q) j hG hS b M hM L eL
  refine ⟨α y P e he me, ?_⟩
  intro w a b'
  let B := Pseudofunctor.CoGrothendieck.map b
  let R := P.pullback a.base
  obtain ⟨l, hl, ml⟩ := contact_pullback_curve_chart (B.map a) P e he me
  obtain ⟨φ, kφ, hφ, eφ⟩ := contact_chart_map (B.map a) R l hl ml P e he me
  obtain ⟨ψ, kψ, hψ, eψ⟩ := contact_chart_map (B.map b') R l hl ml P e he me
  refine ⟨R, φ, ψ, hφ, hψ, eφ j, eψ j, α w R l hl ml, ?_,
    hα w y a R l hl ml P e he me φ kφ hφ.w (eφ j),
    hα w y b' R l hl ml P e he me ψ kψ hψ.w (eψ j)⟩
  exact action w a b' R l hl φ ψ kφ kψ

end HodgeAtoms
