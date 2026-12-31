module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_euler.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.presentation_lemmas
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.unique.euler_correction
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- The moving part of the arm has finite rank support, with the zero
character removed and the original weight realizations at every nonzero character. -/
theorem bigJFixed_arm_support {k : Type u} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (E : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F) E
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)) :
    let Z := trivialEquivariantDMStack F hF r
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    ∀ (π : StackInGroupoids.Hom (stackActionQuotient T Z.stack Z.action).X (OnBase F).X)
      (corr : LocalizedEquivariantChow Z → LocalizedEquivariantChow Z),
      (∀ y, RestrictedMovingEulerCorrection r F hF E desc Z π y (corr y)) →
      ∃ V : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
        (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
        (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F)
        (groupSchemeActionProduct_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
        (groupSchemeActionTriple_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
        E desc,
        (∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l)) ∧
        ∃ (B : ℤ → (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
          (ρ : ℤ → (Fin r →₀ ℤ) → ℕ) (support : List (Fin r →₀ ℤ)),
          0 ∉ support ∧ (∀ l χ x, ∀ t : x.base, ((B l χ).pullback x).rank t = ρ l χ) ∧
          (∀ χ ∉ support, ρ 0 χ = 0 ∧ ρ (-1) χ = 0) ∧
          (∀ l χ, χ ≠ 0 → Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison
            (OnBase F).X).hom).obj (stackFiniteLocallyFree_toEtale (B l χ)) ≅
            (moduleWeightSubsheaf r F hF.1 (V.complex.X l) (V.quasicoherent l) (V.lin l)
              (Multiplicative.ofAdd χ)).dual)) ∧
          ∀ L : List (Fin r →₀ ℤ), L.Nodup → 0 ∉ L → support ⊆ L →
          let g := fun l => (L.map fun χ => localizedEquivariantChowCap Z
            (characterWeightEulerFactor Z (stackFiniteLocallyFree_pullback π (B l χ)) (ρ l χ)
              (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
                (-χ)))).prod
          ∀ y, g 0 (corr y) = g (-1) y := by
  classical
  intro Z T π corr hm
  obtain ⟨V,hV,B,ρ,s,h0,hr,hB,he⟩ := bigJFixed_arm_euler F hF E desc π corr hm
  have gp : Nonempty (GeometricPoint (OnBase F).X) := by
    by_contra hn
    have := stackPoints_isEmpty_of_not_nonempty_geometricPoint _ hn
    exact this.elim (Classical.arbitrary (StackPoints (OnBase F).X))
  obtain ⟨gp⟩ := gp
  obtain ⟨N₁⟩ := movingWeightBundlePresentation_exists hF V (-1)
  obtain ⟨N₀⟩ := movingWeightBundlePresentation_exists hF V 0
  have hz (l : ℤ) (N : MovingWeightBundlePresentation r F hF.1
      (V.complex.X l) (V.quasicoherent l) (V.lin l)) (χ : Fin r →₀ ℤ)
      (hn : χ ≠ 0) (hχ : χ ∉ N.characters) : ρ l χ = 0 := by
    let P : MovingWeightBundlePresentation r F hF.1
        (V.complex.X l) (V.quasicoherent l) (V.lin l) :=
      { characters := χ :: N.characters
        distinct := List.nodup_cons.mpr ⟨hχ,N.distinct⟩
        moving := by simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hn,N.moving⟩
        complete := fun i hi hi' => N.complete i hi fun h => hi' (List.mem_cons_of_mem _ h)
        bundle := fun i => B l i.1
        realization := fun i => (hB l i.1).some
        rank := fun i => ρ l i.1
        hasRank := fun i => hr l i.1 }
    exact movingWeightBundlePresentation_rank_eq_zero_of_mem_notMem hF.1 P N χ
      (List.mem_cons_self ..) hχ gp
  let B' := fun l χ => if χ = 0 then stackFiniteLocallyFree_zero (OnBase F).X else B l χ
  let ρ' := fun l χ => if χ = 0 then 0 else ρ l χ
  refine ⟨V,hV,B',ρ',s ++ N₀.characters ++ N₁.characters,?_,?_,?_,?_,?_⟩
  · simp only [List.mem_append, not_or]
    exact ⟨⟨h0,N₀.moving⟩,N₁.moving⟩
  · intro l χ x t
    by_cases hχ : χ = 0
    · simp only [B',ρ',ite_eq_left hχ]
      exact (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mp
        (stackFiniteLocallyFree_zero_pullback_obj_isZero x) t
    · simpa only [B',ρ',ite_eq_right hχ] using hr l χ x t
  · intro χ hχ
    simp only [List.mem_append, not_or] at hχ
    by_cases hn : χ = 0
    · simp only [ρ',ite_eq_left hn,and_self]
    · simp only [ρ',ite_eq_right hn]
      exact ⟨hz 0 N₀ χ hn hχ.1.2,hz (-1) N₁ χ hn hχ.2⟩
  · intro l χ hn
    simpa only [B',ite_eq_right hn] using hB l χ
  · intro L hL hzero hs g y
    let e := fun l => (L.map fun χ => localizedEquivariantChowCap Z
      (characterWeightEulerFactor Z (stackFiniteLocallyFree_pullback π (B l χ)) (ρ l χ)
        (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r)) (-χ)))).prod
    have eq (l : ℤ) : g l = e l := by
      refine congrArg List.prod (List.map_congr_left fun χ hχ => ?_)
      have hn : χ ≠ 0 := fun h => hzero (h ▸ hχ)
      simp only [B',ρ',ite_eq_right hn]
    rw [eq 0, eq (-1)]
    exact he L hL hzero (fun _ h => hs (List.mem_append_left _ (List.mem_append_left _ h))) y

end HodgeAtoms
