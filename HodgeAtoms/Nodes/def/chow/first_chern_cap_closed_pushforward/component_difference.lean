module

import HodgeAtoms.Nodes.«def».chow.first_chern_cap_closed_pushforward.cycleComponent_closedImmersion
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_closed_pushforward.rational_section_divisor_iso
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.chernCapComponent

/-!
# One component of `c₁(L) ∩ -` along a closed immersion

At a single point `w` of `W`, the chosen rational sections of `L` on the reduced closure of
`i(w)` and of `i^* L` on the reduced closure of `w` live on isomorphic integral schemes, so
their divisors differ by a principal divisor.
-/

public section

open AlgebraicGeometry CategoryTheory Order

universe u

namespace HodgeAtoms.Chow

open TauCeti.AlgebraicGeometry

/-- At one point `w`, the component `(i_{i(w)})_* div(s_{i(w)})` of `c₁(L) ∩ -` equals the
pushforward along `i` of the component of `c₁(i^* L) ∩ -` at `w`, plus the pushforward of a
principal divisor on the reduced closure of `w`. -/
theorem exists_chernCapComponent_eq_push_add_div {X : Scheme.{u}} [IsLocallyNoetherian X]
    (L : X.Modules) [SheafOfModules.isInvertible X L] {W : Scheme.{u}} [IsLocallyNoetherian W]
    (i : W ⟶ X) [IsClosedImmersion i] (w : W) :
    ∃ f : (cycleComponent W w).functionFieldˣ,
      chernCapComponent L (i w) =
        AlgebraicCycle.map i height height
          (chernCapComponent ((Scheme.Modules.pullback i).obj L) w +
            AlgebraicCycle.map (cycleComponentι W w) height height (AlgebraicCycle.div f)) := by
  -- The reduced closures of `w` and of `i(w)` are isomorphic over `X`.
  obtain ⟨φ, hφ⟩ := exists_cycleComponent_iso_of_isClosedImmersion i w
  unfold chernCapComponent
  let ψ : (Scheme.Modules.pullback φ.hom).obj
      ((Scheme.Modules.pullback (cycleComponentι X (i w))).obj L) ≅
      (Scheme.Modules.pullback (cycleComponentι W w)).obj ((Scheme.Modules.pullback i).obj L) :=
    (Scheme.Modules.pullbackComp φ.hom (cycleComponentι X (i w))).app L ≪≫
      (Scheme.Modules.pullbackCongr hφ).app L ≪≫
      ((Scheme.Modules.pullbackComp (cycleComponentι W w) i).app L).symm
  obtain ⟨f, hf⟩ := exists_rationalSectionDivisor_eq_map_add_div_of_iso φ _ _ ψ
    (TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback (cycleComponentι W w)).obj
        ((Scheme.Modules.pullback i).obj L))).choose_spec.2.2.some
    (TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback (cycleComponentι W w)).obj
        ((Scheme.Modules.pullback i).obj L))).choose_spec.2.1
    (TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback (cycleComponentι X (i w))).obj L)).choose_spec.2.2.some
    (TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback (cycleComponentι X (i w))).obj L)).choose_spec.2.1
  refine ⟨f, ?_⟩
  rw [hf]
  rw [← AlgebraicCycle.map_height_comp_of_isClosedImmersion φ.hom (cycleComponentι X (i w))]
  -- `map` carries a quasi-compactness proof, so rewrite cannot substitute `hφ` in place.
  -- The two morphisms agree as functions, and the height weight depends only on that.
  have hmorph (c : AlgebraicCycle (cycleComponent W w) ℤ) :
      AlgebraicCycle.map (φ.hom ≫ cycleComponentι X (i w)) height height c =
        AlgebraicCycle.map (cycleComponentι W w ≫ i) height height c := by
    have hfun :
        (⇑(φ.hom ≫ cycleComponentι X (i w))) = (⇑(cycleComponentι W w ≫ i)) :=
      congr_arg (fun g : cycleComponent W w ⟶ X ↦ (g : cycleComponent W w → X)) hφ
    ext y
    simp only [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
    refine finsum_mem_congr ?_ fun x _ ↦ ?_
    · exact congr_arg (fun f ↦ f ⁻¹' {y}) hfun
    · congr 1
      simp only [AlgebraicCycle.mapCoeff]
      have hxy : (φ.hom ≫ cycleComponentι X (i w)) x = (cycleComponentι W w ≫ i) x :=
        congr_fun hfun x
      rw [hxy]
      split_ifs
      · exact congr_arg Nat.cast (congr_fun (congr_arg Scheme.Hom.residueDegree hφ) x)
      · rfl
  rw [hmorph]
  rw [AlgebraicCycle.map_height_comp_of_isClosedImmersion (cycleComponentι W w) i]
  rw [AlgebraicCycle.map_add]

end HodgeAtoms.Chow
