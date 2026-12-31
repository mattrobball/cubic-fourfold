module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_natural.api

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula
public import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
import all HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula
import all HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
import all HodgeAtoms.Nodes.«def».chow.localized_equivariant_virtual_fundamental_class
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.sum_formula
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.rank_difference
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_clear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clear_one

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- On a stabilizing torus the virtual localization formula gives the cycle identity for a descent
of any constant-rank equivariant obstruction theory on the stable-map stack. -/
theorem bigJFixed_cycle_formula_of
    (r : ℕ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))).X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (formula : StableMapVirtualLocalizationFormula r Y n β) :
  let S := Spec (CommRingCat.of ℂ)
  let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
  let hT : IsSplitTorusOver T := ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
  let M := X.toStackOver
  let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
  let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
  let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
  let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
  let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
  letI := (torusReparametrizations_isFiltered hT).1
  ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
  let s := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
  (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
    (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) →
  ∀ (actS : DmStackGroupAction (G := T.X) base.X base.toBase)
    (_ : actS.smul = groupSchemeActionProjectionPseudofunctor T.X base)
    (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
    (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS (inferInstance : Flat T.X.hom))
    (r₁ r₀ : ℕ), E.underlying.HasRanks r₁ r₀ →
    let v := (r₀ : ℤ) - r₁
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    ∃ (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons v) 0 r₁ r₀)
      (H : EdidinGrahamVirtualConeHypotheses A), IsAbsoluteMixedObstructionDescent X E A ∧
      let virtualClass := localizedEquivariantVirtualFundamentalClass X
        (show v = 0 + (r₀ : ℤ) - r₁ by simp [v]) A H
      let C := ConnectedComponents (StackPoints R.stackOver.X)
      let term (c : C) (I : FixedComponentLocalizationInclusion X R.toOriginalOver c) (F : AffineEquivariantDMStack ℂ r) :=
        let U := I.stack
        let actStrict := degreeStableMapStrictSliceAction Y T hT n β
        fun x : LocalizedEquivariantChow F =>
          CoherentFixedComponentContribution r U I.isDM X.stack rfl X.isDM.1 hS
            X.action actStrict act hGX I.equivariant
            E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso F x
      ∃ ins, ComponentwiseVirtualLocalizationFormula X R.toOriginalOver term ins virtualClass := by
  dsimp only [StableMapVirtualLocalizationFormula] at formula
  dsimp only
  intro R hs actS ht m E i j hr
  have hc := (formula R hs).2 actS ht m E i j hr
  refine hc.1.elim fun A hA => hA.elim fun H hd => ?_
  refine ⟨A, H, hd, ?_⟩
  refine (hc.2 A H hd).elim fun ins h => h.elim fun cycle hh => ?_
  refine ⟨ins, ?_⟩
  have he := eq_of_heq hh.2.1
  subst cycle
  exact hh.2.2


local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- On a nonempty stack the localized virtual class admits the homogeneous
representative whose evaluations are the prescribed mixed virtual classes. -/
theorem bigJFixed_virtual_lift {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    {v b : ℤ} {r₁ r₀ : ℕ}
    {D : EdidinGrahamRelativeMixedSpaces (stackActionQuotientForget
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action)}
    (degree : v = b + (r₀ : ℤ) - r₁)
    (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons v) b r₁ r₀)
    (H : EdidinGrahamVirtualConeHypotheses A) :
    ∃ x : EquivariantChowGroup X v, x.val = (tequivariantVirtualFundamentalClass degree A H).val ∧
      localizedEquivariantVirtualFundamentalClass X degree A H =
        LocalizedEquivariantChow.tmul X 1 (DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X i) v x) := by
  classical
  unfold localizedEquivariantVirtualFundamentalClass
  simp only [dite_eq_left hX, localizedHomogeneousChowClass_eq]
  refine ⟨_, ?_, rfl⟩
  have transport {V : Type 1} [AddCommGroup V] [Module ℚ V] {p q : Submodule ℚ V}
      (e : p = q) (x : p) (h : (p : Type _) = (q : Type _)) :
      (cast h x : q).val = x.val := by subst q; rfl
  exact transport (p := edidinGrahamEquivariantChowGroup (X.comparisons v))
    (q := EquivariantChowGroup X v) (equivariantChowGroup_eq_of_nonempty X v hX).symm
    (tequivariantVirtualFundamentalClass degree A H) _

/-- Choose a natural equivariant obstruction theory of the expected virtual rank
for the original coordinate action. -/
theorem bigJFixed_natural_theory (Y : SmoothProjectiveComplexVariety)
    [actY : ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let M := X.toStackOver
    let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    Nonempty (GeometricPoint M.X) →
    ∃ (actS : DmStackGroupAction (G := (T).X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T).X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
        (inferInstance : Flat (T).X.hom))
      (r₁ r₀ : ℕ), IsMarkedNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E ∧
      E.underlying.HasRanks r₁ r₀ ∧
      (r₀ : ℤ) - r₁ = gwVirtualDimension Y n β := by
  intro hT X M act base hS hGX hGS hX
  have : Smooth (T).X.hom := splitTorus_smooth 1
  have hid : CategoryTheory.Mod.scalarRestriction (𝟙 T : T ⟶ T).hom.hom Y.over = actY := by
    apply ModObj.ext
    change ((𝟙 T : T ⟶ T).hom.hom ▷ Y.over) ≫ ModObj.smul (M := (T).X) (X := Y.over) = _
    rw [Grp.id_hom_hom, MonoidalCategory.id_whiskerRight, Category.id_comp]
  have pot := bigJFixed_markedNatural Y T hT 1 (𝟙 T) n β
  dsimp only at pot
  rw [hid] at pot
  obtain ⟨actS, ht, m, E, i, j, hr, hn⟩ := pot
  have hdim := stableMapAbsolutePOT_rankDifference Y n β (M := M) X.isDM.1 hS E.underlying hn.natural.1 i j hr hX
  exact ⟨actS, ht, m, E, i, j, hn, hr, hdim⟩


/-- On a stabilizing torus, choose a natural stable-map theory and clear
the contributions of its actual fixed components by a single coordinate power. -/
theorem bigJFixed_stable_localization (Y : SmoothProjectiveComplexVariety)
    [actY : ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let M := X.toStackOver
    let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
    let s := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
    Nonempty (GeometricPoint M.X) →
    (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
      (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) →
    ∃ (actS : DmStackGroupAction (G := (T).X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T).X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
        (inferInstance : Flat (T).X.hom))
      (r₁ r₀ : ℕ), IsMarkedNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E ∧
      E.underlying.HasRanks r₁ r₀ ∧
      let v := (r₀ : ℤ) - r₁
      let D := absoluteEdidinGrahamMixedSpaces (stackActionQuotientForget T X.stack X.action)
      v = gwVirtualDimension Y n β ∧
      ∃ (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons v) 0 r₁ r₀)
        (H : EdidinGrahamVirtualConeHypotheses A) (w : EquivariantChowGroup X v),
        IsAbsoluteMixedObstructionDescent X E A ∧
        w.val = (tequivariantVirtualFundamentalClass (show v = 0 + (r₀ : ℤ) - r₁ by simp [v]) A H).val ∧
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
  intro hT X M act base hS hGX hGS R s hX hs
  let := (torusReparametrizations_isFiltered hT).1
  obtain ⟨actS, ht, m, E, i, j, hn, hr, hdim⟩ := bigJFixed_natural_theory Y n β hX
  obtain ⟨A, H, hd, fin, I, x, hx, hsum⟩ :=
    exists_stableMapVirtualClass_eq_sum_contributions Y n β R hs actS ht m E i j hr hX
  obtain ⟨w, hw, hv⟩ := bigJFixed_virtual_lift X hX
    (show (j : ℤ) - i = 0 + (j : ℤ) - i by omega) A H
  let F := fun c => trivialEquivariantDMStack (I c).stack (I c).isDM 1
  obtain ⟨a, y, hy, ha⟩ := bigJFixed_clear X F (fun c => (I c).equivariant)
    (fun c => (I c).proper)
    (DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup X l) ((j : ℤ) - i) w) x
    (hv.symm.trans hsum)
  obtain ⟨d, z, hz, heq⟩ := bigJFixed_clear_one X F
    (fun c => equivariantChowTotalMap (F c) X id
      (equivariantChowPushforward (F c) X (I c).equivariant (I c).proper))
    (DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup X l) ((j : ℤ) - i) w) x a y hy ha
  exact ⟨actS, ht, m, E, i, j, hn, hr, hdim, A, H, w, hd, hw, fin, I, x, d, z, hx, hz, heq⟩

end HodgeAtoms
