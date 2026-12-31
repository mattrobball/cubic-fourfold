module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_div
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
public import TauCeti.AlgebraicGeometry.Chow.Basic
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.canonical_closure
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order

/-! # Principal divisors on the stack of a scheme match the reduced closure cycle component

Step of `def.chow.stack_chow_scheme.ratequiv`: for a scheme `U` locally of finite type over a
field, a point `x` of `U` of dimension `n + 1`, and a unit `f` of `R(φ(x))`, the stack principal
coefficient `div(h_U, φ(x), f, φ(y))` agrees at every point `y` of `U` with the pushforward along
the reduced closed subscheme `cycleComponentι U x : cycleComponent U x ⟶ U` of the principal cycle
`AlgebraicCycle.div r` of some nonzero rational function `r` on `cycleComponent U x`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a field `k`, a scheme `U` locally of finite type over `k` (and locally Noetherian), an
integer `n`, a point `x` of `U` of dimension `n + 1`, and a unit `f` of `R(φ(x))`, there exists a
nonzero rational function `r` on the reduced closed subscheme `cycleComponent U x` whose pushed
forward principal cycle agrees coefficientwise with `div (schemeStack U) (φ x) f (φ y)`. -/
@[blueprint "def.chow.stack_chow_scheme.div_forward_cycle_component"]
theorem stack_chow_scheme_div_forward_cycle_component (k : Type u) [Field k] (U : Scheme.{u})
    [U.Over (Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))] [IsLocallyNoetherian U]
    (n : ℤ) (x : U) (hx : x ∈ Chow.pointsOfDimension U (n + 1))
    (f : (functionField (schemeStack U)
      (StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x))ˣ) :
    haveI : IsLocallyNoetherian (cycleComponent U x) :=
      LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι U x)
    ∃ r : (cycleComponent U x).functionFieldˣ,
      ∀ y : U,
        AlgebraicCycle.map (cycleComponentι U x) height height (AlgebraicCycle.div r) y =
          div (schemeStack U)
            (StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x) f
            (StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) y) := by
  have : IsLocallyNoetherian (cycleComponent U x) :=
    LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι U x)
  let φ : U → StackPoints (schemeStack U) :=
    StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor)
  have hhomeo : IsHomeomorph φ := isHomeomorph_stackPointsOfScheme_id U
  let eHomeo : U ≃ₜ StackPoints (schemeStack U) := hhomeo.homeomorph
  have hξ : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints (schemeStack U))) (φ x) = m ∧
      (m : ℤ) = n + 1 := by
    obtain ⟨m, hm, hmn⟩ := Chow.mem_pointsOfDimension.mp hx
    let _ : Preorder (StackPoints (schemeStack U)) :=
      specializationPreorder (StackPoints (schemeStack U))
    let eOrd : U ≃o StackPoints (schemeStack U) :=
      { toEquiv := eHomeo.toEquiv
        map_rel_iff' := by
          intro a b
          change eHomeo b ⤳ eHomeo a ↔ b ⤳ a
          rw [specializes_iff_mem_closure, specializes_iff_mem_closure]
          have hcl : closure ({eHomeo b} : Set (StackPoints (schemeStack U))) =
              eHomeo '' closure ({b} : Set U) := by
            rw [← Set.image_singleton, ← eHomeo.image_closure]
          rw [hcl, eHomeo.injective.mem_set_image] }
    exact ⟨m, (Order.height_orderIso eOrd x).trans hm, hmn⟩
  obtain ⟨W, i, hInt, hNoeth, hCI, hW, hξi, hclosure, hξW, e, he⟩ :=
    div_forward_canonical_closure k U n (φ x) hξ
  -- Show `Set.range i = closure {x}` so `i` identifies `W` with `cycleComponent U x`.
  have hrange_i : Set.range i = (⟨closure {x}, isClosed_closure⟩ : TopologicalSpace.Closeds U) := by
    have hcomp : ∀ w : W, StackPoints.ofScheme (schemeStackMap i) w = φ (i w) := by
      intro w
      refine Quot.sound ⟨Spec (W.residueField w),
        ⟨W.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, Spec.map (i.residueFieldMap w), ⟨eqToIso (ULift.ext (Discrete.ext (by
          change 𝟙 _ ≫ (W.fromSpecResidueField w ≫ (𝟙 W ≫ i)) =
            Spec.map (i.residueFieldMap w) ≫ (U.fromSpecResidueField (i w) ≫ 𝟙 U)
          simp)))⟩⟩
    apply hhomeo.injective.image_injective
    have h1 : φ '' Set.range i = Set.range (StackPoints.ofScheme (schemeStackMap i)) := by
      rw [← Set.range_comp]
      congr 1
      ext w
      exact (hcomp w).symm
    rw [h1, ← hclosure]
    change closure {φ x} = φ '' closure {x}
    rw [hhomeo.image_closure, Set.image_singleton]
  let gHom : W ⟶ cycleComponent U x :=
    AlgebraicGeometry.IsClosedImmersion.lift (cycleComponentι U x) i
      (by
        change (Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι.ker ≤ i.ker
        simpa using Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset i hrange_i.le)
  have hgHom_iso : IsIso gHom :=
    Scheme.Hom.isIso_lift_subschemeι_vanishingIdeal i hrange_i
  let g : W ≅ cycleComponent U x := asIso gHom
  have hg_comp : g.hom ≫ cycleComponentι U x = i :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have hrange_cc : Set.range (cycleComponentι U x) = Set.range i := by
    rw [← hg_comp]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨g.inv z, by
        rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply g.inv g.hom, g.inv_hom_id]
        rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨g.hom w, (Scheme.Hom.comp_apply g.hom (cycleComponentι U x) w).symm⟩
  let rW : W.functionFieldˣ := Units.map e.symm.toMonoidHom f
  let r : (cycleComponent U x).functionFieldˣ :=
    Units.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap g.inv).hom.toMonoidHom rW
  refine ⟨r, fun y => ?_⟩
  rw [← div_forward_coeff_eq k U n (φ x) hξ f W i hW hξi hclosure hξW e he y]
  by_cases hy : y ∈ Set.range i
  · obtain ⟨w, rfl⟩ := hy
    have hiw : i w = cycleComponentι U x (g.hom w) := by
      rw [← hg_comp, Scheme.Hom.comp_apply]
    rw [hiw, AlgebraicCycle.map_height_apply_of_isClosedImmersion (cycleComponentι U x),
      ← hiw, AlgebraicCycle.map_height_apply_of_isClosedImmersion i,
      AlgebraicCycle.div_apply, AlgebraicCycle.div_apply]
    change (cycleComponent U x).ord (AlgebraicGeometry.Scheme.Hom.functionFieldMap g.inv (rW : W.functionField)) (g.hom w) =
      W.ord (rW : W.functionField) w
    rw [Scheme.ord_functionFieldMap g.inv, ← Scheme.Hom.comp_apply g.hom g.inv, g.hom_inv_id]
    rfl
  · have hy' : y ∉ Set.range (cycleComponentι U x) := by rwa [hrange_cc]
    rw [AlgebraicCycle.map_apply_eq_zero_of_notMem_range (cycleComponentι U x) _ _ _ hy',
      AlgebraicCycle.map_apply_eq_zero_of_notMem_range i _ _ _ hy]

end HodgeAtoms.Stack
