module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.laurent_coeff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.borel_comparison.api
public import HodgeAtoms.Nodes.change.represented_stable_map_numerical_fiber
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line
import HodgeAtoms.Nodes.Concepts.stable_map_mixed_obstruction_theory_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cor_string_divisor

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open _root_.AlgebraicGeometry

/-- Localize one represented class with the original geometric stage cycle,
all quotient cotangent lines and the original Laurent coordinate. The same
presentation works for every descendant insertion. -/
theorem bigJFixed_represented_localization (Y : SmoothProjectiveComplexVariety)
    [actY : ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (hd : d ≠ 0 ∨ 3 ≤ n)
    (j : representedStableMapNumericalFiber Y d) :
    let β := j.val.2
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    ∃ (v₀ : ℤ) (w₀ : EquivariantChowGroup X₀ v₀), v₀ = gwVirtualDimension Y n β ∧
    (∀ (s : ℕ) (stage : FiniteBorelDescendantStage PUnit n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)),
      IsGeometricStableMapBorelStage Y n β s stage →
      ∀ hc : X₀.toStackOver.chowDimension - v₀ < (↑(s+1) : ℤ),
        HEq ((Equiv.ofBijective _ (stage.homotopy PUnit.unit)).symm (stage.cone PUnit.unit))
          (w₀.val (mkStandardStablePair (k := ℂ) (r := 1) v₀ X₀.toStackOver.chowDimension (s+1) hc))) ∧
    ∃ b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let M := X.toStackOver
    let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    letI := (torusReparametrizations_isFiltered hT).1
    ∃ R : ReparametrizedHomotopyFixedData X.stack X.action,
    let s := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
    (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
      (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) ∧
    ∃ (actS : DmStackGroupAction (G := (T).X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T).X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
        (inferInstance : Flat (T).X.hom))
      (r₁ r₀ : ℕ), IsMarkedNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E ∧
      E.underlying.HasRanks r₁ r₀ ∧
      let v := (r₀ : ℤ) - r₁
      v = gwVirtualDimension Y n β ∧
      ∃ (w : EquivariantChowGroup X v),
        HEq (equivariantChowHomologicalRestriction b.val X₀ v₀ w₀) w ∧
        ∃ (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
          (coeff : Localization (equivariantChowDenominators.{0} 1) →+* LaurentPolynomial ℂ)
          (χ : ULift.{0} (Fin 1) →₀ ℤ),
        (∀ i, IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i (L i)) ∧
        (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
          TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ ∧
        coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
          (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 ∧
        let C := ConnectedComponents (StackPoints R.stackOver.X)
        ∃ (_ : Fintype C) (I : ∀ c, FixedComponentLocalizationInclusion X R.toOriginalOver c),
          let F := fun c => trivialEquivariantDMStack (I c).stack (I c).isDM 1
          let g := equivariantChowCharacterGenerator (r := 1) (Finsupp.single (ULift.up (0 : Fin 1)) 1)
          ∃ (x : ∀ c, LocalizedEquivariantChow (F c)) (d : ℕ) (y : ∀ c, equivariantChowTotalModule (F c)),
            (∀ c, CoherentFixedComponentContribution 1 (I c).stack (I c).isDM X.stack rfl X.isDM.1 hS
              X.action (degreeStableMapStrictSliceAction Y T hT n β) act hGX (I c).equivariant
              E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso (F c) (x c)) ∧
            (∀ c, algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) (g ^ d) • x c =
              LocalizedEquivariantChow.tmul (F c) 1 (y c)) ∧
            (equivariantOpCap X (equivariantChowCoefficientMap X g) ^ d)
                (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) v w) =
              ∑ c, equivariantChowTotalMap (F c) X id
                (equivariantChowPushforward (F c) X (I c).equivariant (I c).proper) (y c) := by
  intro β hT X₀
  obtain ⟨hm, he⟩ := (mem_representedStableMapNumericalFiber Y d j.val).mp j.property
  rw [he] at hm
  have hX := bigJFixed_represented_point Y T hT d β hm n
    (hd.imp_left (represented_homology_ne_zero_of_ne_zero Y d β hm)) (𝟙 T)
  obtain ⟨a, t, m, E, i, l, hn, hr, hv⟩ := bigJFixed_natural_theory Y n β hX
  have hid : CategoryTheory.Mod.scalarRestriction (𝟙 T : T ⟶ T).hom.hom Y.over = actY := by
    apply ModObj.ext
    change ((𝟙 T : T ⟶ T).hom.hom ▷ Y.over) ≫ ModObj.smul (M := (T).X) (X := Y.over) = _
    rw [Grp.id_hom_hom, MonoidalCategory.id_whiskerRight, Category.id_comp]
  have desc := stableMapMixedObstructionTheoryDescent Y T hT 1 (𝟙 T) n β
  dsimp only at desc
  rw [hid] at desc
  obtain ⟨A, H, hA, _⟩ := desc a t m E i l hr ((l : ℤ) - i)
  obtain ⟨w, hw, _⟩ := bigJFixed_virtual_lift X₀ hX (show (l : ℤ) - i = 0 + (l : ℤ) - i by simp) A H
  refine ⟨_, w, hv, ?_, ?_⟩
  · intro s stage hs hc
    rw [hw]
    suffices ∀ (v : ℤ), v = gwVirtualDimension Y n β →
        ∀ (B : EdidinGrahamCompatibleObstructionTheories
          (absoluteEdidinGrahamMixedSpaces (stackActionQuotientForget T X₀.stack X₀.action))
          (X₀.comparisons v) 0 i l) (K : EdidinGrahamVirtualConeHypotheses B),
          IsAbsoluteMixedObstructionDescent X₀ E B →
          ∀ (e : v = 0 + (l : ℤ) - i) (h : X₀.toStackOver.chowDimension - v < (↑(s+1) : ℤ)),
          HEq ((Equiv.ofBijective _ (stage.homotopy PUnit.unit)).symm (stage.cone PUnit.unit))
            ((tequivariantVirtualFundamentalClass e B K).val
              (mkStandardStablePair (k := ℂ) (r := 1) v X₀.toStackOver.chowDimension (s+1) h)) from
      this _ hv A H hA (by simp) hc
    rintro v rfl B K hB e h
    exact bigJFixed_borel_comparison Y n β s stage hs h a m E i l B K hn.natural hr hB e
  · obtain ⟨b, h⟩ := bigJFixed_isogeny Y n β hX a t m E i l hn.natural hr hv A H w hA hw
    refine ⟨b, ?_⟩
    let : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    obtain ⟨R, hs, a', t', m', E', i', l', hn', hr', hv', A', H', w', _, _, heq, hcomp⟩ := h
    obtain ⟨L, hL⟩ := stableMapQuotientMarkedLinesExist Y T hT n β (𝟙 T)
    obtain ⟨c, χ, hb, hc⟩ := bigJFixed_laurent_coeff b.val b.property
    exact ⟨R, hs, a', t', m', E', i', l', hn', hr', hv', w', heq, L, c, χ, hL, hb, hc, hcomp⟩

end HodgeAtoms
