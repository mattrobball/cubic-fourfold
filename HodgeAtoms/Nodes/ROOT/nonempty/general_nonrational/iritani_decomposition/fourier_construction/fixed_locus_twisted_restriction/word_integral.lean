module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cleared_fiber.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.capped_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_ratio
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.word_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_integral
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.marked_change_group
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.exists_identityEvaluationCocone
public noncomputable section
open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

/-- The stage value of the marked descendant word, for any stack equal to the stable-map stack. -/
private theorem stage_value_at (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y.over] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (hd : d ≠ 0 ∨ 3 ≤ n)
    (j : representedStableMapNumericalFiber Y d) [orig : ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (k : Fin n → ℕ) (s : ℕ)
    (D : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s))
    (hD : IsGeometricStableMapBorelStage Y n j.val.2 s D)
    (X₀ : AffineEquivariantDMStack ℂ 1)
    (hX₀ : X₀ = stableMapEquivariantChowStack Y T (⟨ULift (Fin 1), inferInstance,
      ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩ : IsSplitTorusOver T) n j.val.2 (𝟙 T))
    (hX : Nonempty (GeometricPoint X₀.toStackOver.X))
    (Φ : equivariantChowTotalModule X₀ →+ OrdinaryCohomologyRing (borelApproximation PUnit.{1} s) ℂ)
    (hΦ : bigJFixed_stage_law D (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) X₀ hX Φ)
    (w₀ : EquivariantChowGroup X₀ (gwVirtualDimension Y n j.val.2))
    (hstage : ∀ hc : X₀.toStackOver.chowDimension - gwVirtualDimension Y n j.val.2 <
        ((s + 1 : ℕ) : ℤ),
      HEq ((Equiv.ofBijective _ (D.homotopy PUnit.unit)).symm (D.cone PUnit.unit))
        (w₀.val (mkStandardStablePair (k := ℂ) (r := 1) (gwVirtualDimension Y n j.val.2)
          X₀.toStackOver.chowDimension (s + 1) hc)))
    (hc0 : X₀.toStackOver.chowDimension - gwVirtualDimension Y n j.val.2 < ((s + 1 : ℕ) : ℤ))
    (ht : X₀.toStackOver.chowDimension -
        (gwVirtualDimension Y n j.val.2 - ∑ i, (k i : ℤ)) < ((s + 1 : ℕ) : ℤ))
    (hn : 0 ≤ gwVirtualDimension Y n j.val.2 - ∑ i, (k i : ℤ) + (s : ℤ)) :
    ∃ L₀ : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X₀.stack X₀.action).X,
      (∀ i, IsStableMapQuotientMarkedLine Y T (⟨ULift (Fin 1), inferInstance,
      ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩ : IsSplitTorusOver T) n j.val.2 (𝟙 T) i
        (cast (congrArg (fun Z : AffineEquivariantDMStack ℂ 1 =>
          StackFiniteLocallyFreeModule (stackActionQuotient T Z.stack Z.action).X) hX₀) (L₀ i))) ∧
      Φ (equivariantOpCap X₀ (((List.ofFn fun i => List.replicate (k i) i).flatten.reverse.map
          (fun i => (⟨(equivariantChowChernClass X₀ (L₀ i) 1).val,
            Algebra.subset_adjoin (Set.mem_iUnion_of_mem (1 : ℤ)
              (SetLike.mem_coe.mpr (equivariantChowChernClass X₀ (L₀ i) 1).property))⟩ :
              equivariantOperationalChowRing X₀))).prod)
          (DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup X₀ l) (gwVirtualDimension Y n j.val.2) w₀)) =
        cohomologyInvTotal (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
          (fun _ => d) (fun _ => True) (by intro u; simp) (D.reindex Subtype.val)
          (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) k) := by
  subst hX₀
  obtain ⟨L₀, h, _, _, hv⟩ := bigJFixed_stage_value Y n d hd j ins k s D hD hX Φ hΦ w₀ hstage hc0 ht hn
  refine ⟨L₀, fun i => ?_, hv⟩
  rw [cast_eq]
  exact h i

/-- Evaluate only the restricted descendant on the original mixed stage. -/
theorem bigJFixed_word_integral (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y.over] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (hd : d ≠ 0 ∨ 3 ≤ n)
    (j : representedStableMapNumericalFiber Y d) [orig : ModObj (T).X Y.over] :
    letI : MulAction (𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Y.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
    orig = liftedTorusModObj Y.over →
    ∀ (ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (k : Fin n → ℕ),
    let β := j.val.2
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let good := fun (s : ℕ) (stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)) =>
      IsGeometricStableMapBorelStage Y n β s stage
    ∀ (v₀ : ℤ) (w₀ : EquivariantChowGroup X₀ v₀), v₀ = gwVirtualDimension Y n β →
    (∀ (s : ℕ) (stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)),
      IsGeometricStableMapBorelStage Y n β s stage →
      ∀ hc : X₀.toStackOver.chowDimension - v₀ < (↑(s+1) : ℤ),
        HEq ((Equiv.ofBijective _ (stage.homotopy PUnit.unit)).symm (stage.cone PUnit.unit))
          (w₀.val (mkStandardStablePair (k := ℂ) (r := 1) v₀ X₀.toStackOver.chowDimension (s+1) hc))) →
    ∀ b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
    let hres := bigJFixed_restrict_action Y b.val n β
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    ∀ (v : ℤ) (w : EquivariantChowGroup X v), v = v₀ →
    HEq (equivariantChowHomologicalRestriction b.val X₀ v₀ w₀) w →
        ∀ (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
          (coeff : Localization (equivariantChowDenominators.{0} 1) →+* LaurentPolynomial ℂ)
          (χ : ULift.{0} (Fin 1) →₀ ℤ),
        (∀ i, IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i (L i)) →
        (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
          TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ →
        coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
          (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 →
    ∀ (hX : Nonempty (GeometricPoint X₀.toStackOver.X)),
    let E := (bigJFixed_total_restriction b.val b.property X₀ X hres).choose
          let g := equivariantChowCharacterGenerator (r := 1) (Finsupp.single (ULift.up (0 : Fin 1)) 1)
    ∀ (m : ℕ) (u : ℂˣ), coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) g) =
      (u : ℂ) • LaurentPolynomial.T 1 →
    ∃ N, ∀ s : ℕ, N ≤ s →
      ∀ D : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s),
      good s D → ∀ Φ, bigJFixed_stage_law D
        (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) X₀ hX Φ →
      Φ (E.symm (bigJFixed_capped_source X
        (DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup X l) v w) L k m)) =
        (u : ℂ) ^ m • (borelStageRestriction PUnit.{1} s (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (Polynomial.X ^ m)) *
            cohomologyInvTotal (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
            (fun _ => d) (fun _ => True) (by intro u; simp) (D.reindex Subtype.val)
            (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) k)) := by
  intro ho ins k β hT X₀ good v₀ w₀ hv₀ hstage b hres X v w hv heq L coeff χ hl hb hc hX E g m u hu
  subst hv₀
  subst hv
  obtain ⟨q, hq⟩ := exists_identityEvaluationCocone T X₀.stack X₀.action
  obtain ⟨N, hN⟩ := bigJFixed_character_integral Y n d hd j (orig := orig) ho ins b coeff χ
    hb hc hX m u hu (equivariantOpCap X
      (((List.ofFn fun i => List.replicate (k i) i).flatten.reverse.map
        (fun i => (⟨(equivariantChowChernClass X (L i) 1).val,
          Algebra.subset_adjoin (Set.mem_iUnion_of_mem (1 : ℤ)
            (SetLike.mem_coe.mpr (equivariantChowChernClass X (L i) 1).property))⟩ :
            equivariantOperationalChowRing X))).prod)
      (DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup X l) (gwVirtualDimension Y n β) w))
  let A : ℤ := X₀.toStackOver.chowDimension
  let G : ℤ := gwVirtualDimension Y n β
  let K : ℤ := ∑ i, (k i : ℤ)
  refine ⟨N + (A - G).toNat + (A - (G - K)).toNat + (K - G).toNat,
    fun s hs D hD Φ hΦ => ?_⟩
  have hc0 : A - G < ((s + 1 : ℕ) : ℤ) := by omega
  have ht : A - (G - K) < ((s + 1 : ℕ) : ℤ) := by omega
  have hn : 0 ≤ G - K + (s : ℤ) := by omega
  obtain ⟨L₀, hL₀, hval⟩ := @stage_value_at Y _ n d hd j orig
    (letI : MulAction (𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X)
        (ComplexPoint Y.over) := CategoryTheory.Hom.mulAction (𝟙_ (Over S))
     MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom)
    (complexPoint_continuousSMul Y.over) ins k s D hD X₀ rfl hX Φ hΦ w₀
    (fun hc => hstage s D hD hc) hc0 ht hn
  have hL := fun i => IsStableMapQuotientMarkedLine.changeGroup_carrier_iso Y hT hT n β b.val i
    hres q hq (L₀ i) (L i) (hL₀ i) (hl i)
  have hE := (bigJFixed_total_restriction b.val b.property X₀ X hres).choose_spec
  exact bigJFixed_capped_source_value b.val X₀ X hres q hq E hE L₀ L hL k m _ _
    (hE _ _ w₀ w rfl heq) Φ
    (fun y => (u : ℂ) ^ m • (borelStageRestriction PUnit.{1} s
      (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (Polynomial.X ^ m)) * y)) _
    (fun y hy => by
      subst hy
      exact hN s (by omega) D hD Φ hΦ) hval

end HodgeAtoms
