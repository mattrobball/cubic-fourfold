module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_exact_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_infinite_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_invariant_comap_action.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.compare.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite Limits TopologicalSpace
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj MonoidalCategory

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

theorem contact_divisor_stages
    (X : SmoothProjectiveComplexVariety) (act : ModObj (T₀).X X.over)
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint X.over))
    (D : X.over.left.IdealSheafData) (hD : D.IsEffectiveCartier)
    (hfix : ∃ (Y : Over S) (j : Y ⟶ X.over), IsClosedImmersion j.left ∧ j.left.ker = D ∧
      letI := act
      letI := ModObj.trivialAction (T₀).X Y
      IsModHom (T₀).X j)
    (lin : @CoherentLinearizationGeneral S (T₀).X inferInstance X.over.left X.over.hom act
      hD.toInvertibleSheaf.dual.obj)
    (hlin : ContactCartierLinearization X.over.hom act D hD lin)
    (A : AnalyticLineLinearization X.over.hom act hD.toInvertibleSheaf.dual lin)
    (P : ℕ → Prop) :
    letI := act
    letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint X.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ModObj (T).X X.over := Mod.scalarRestriction contactTorusTransport.hom.hom X.over
    ∀ [ContinuousSMul ℂˣ (ComplexPoint X.over)],
    ∀ E : BorelCohomologyRing (ComplexPoint X.over) ℂ,
    E =
    DirectSum.lof ℂ ℕ (borelRingFamily (ComplexPoint X.over)) 2
      (equivariantFirstChernClass (ComplexPoint X.over)
        (topologicalLineBundleOnPoints X.over hD.toInvertibleSheaf.dual.obj
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible hD.toInvertibleSheaf.dual.obj)).Fiber
        A.lift A.lift_one A.lift_mul A.lift_continuous) →
    (letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
     ∀ (j : ℕ), 0 < j → ∀ F : GenusZeroStableMap X.over (n+1) β (Over.mk (𝟙 S)),
        let m := F.toStableMap.obj.of.obj
        let J := D.comap (m.map ≫ pullback.fst X.over.hom (𝟙 S))
        let H := fun r : ℕ => ∃ Ω : m.curve.total.Opens,
          Set.range (m.curve.marking (Fin.last n)) ⊆ (Ω : Set m.curve.total) ∧
          ∀ W : m.curve.total.affineOpens, W.val ≤ Ω →
            J.ideal W ≤ ((m.curve.marking (Fin.last n)).ker ^ r).ideal W
        H j → ¬ H (j+1) → P j) →
    ∃ (K : Finset ℕ) (_ : 0 ∉ K) (_ : ∀ k ∈ K, P k) (l e : ℕ),
      ∀ s : ℕ, 2 ≤ s →
      ∀ F : FiniteBorelDescendantStage PUnit.{1} (n+1) s (2*s)
        (borelApproximation (ComplexPoint X.over) s) (borelApproximation PUnit.{1} s),
      IsGeometricStableMapBorelStage X (n+1) β s F →
      ∃ O : ContactStageOperators F (borelStageRestriction (ComplexPoint X.over) s E)
          (borelStageRestriction (ComplexPoint X.over) s (borelLambda (ComplexPoint X.over) ℂ)),
        O.divisor.op * O.weight.op ^ l * O.psi ^ e *
          ((K.sort (· ≤ ·)).map fun r : ℕ => (O.divisor.op + (r : ℚ) • O.psi) ^ (1 : ℕ)).prod = 0 := by
  intro cont E hE hadm
  let _ := act
  let _ : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint X.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint X.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ : ModObj (T).X X.over := Mod.scalarRestriction contactTorusTransport.hom.hom X.over
  let hT : IsSplitTorusOver T :=
    ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  have ha : ∀ (V : Over S) (g : (yonedaGrp.obj T).obj (op V)),
      D.comap (((TargetPresheafAction.ofModObj T X.over).act V g).hom ≫
        pullback.fst X.over.hom V.hom) = D.comap (pullback.fst X.over.hom V.hom) := by
    intro V g
    rw [TargetPresheafAction.ofModObj_act_scalarRestriction_hom T₀ T contactTorusTransport X.over]
    exact contact_invariant_comap_action T₀ X.over D hlin.1 V _
  obtain ⟨u, t, sq, ht, chart, F, hc, anti, hn, spec, sample⟩ :=
    contact_order_filtration_chart X hT (n+1) β (Fin.last n) D hD ha
  obtain ⟨B, hr, hb⟩ :=
    contact_restricted_line contactTorusTransport X.over hD.toInvertibleSheaf.dual lin
  refine contact_fixed_divisor_word X n β E P B ?_ hr F hc anti hn ?_
  · rw [hE]
    exact contact_mixed_chern X act _ lin A B hr hb
  intro L hL hN hp hw
  have kill := contact_exact_cap X act n β D hD lin hlin B hb u t sq ht chart F hc spec L hL hN hp
  refine ⟨?_, ?_, contact_infinite_cap X act n β D hD hfix u t sq ht chart F hc spec L hL hp hw⟩
  · intro Z hz g hg m x
    simpa only [Nat.cast_zero, zero_smul, add_zero] using kill 0 Z hz g hg m x
  intro j hj hne
  obtain ⟨ξ, h1, h2⟩ := sample j hne
  refine ⟨hadm j hj ξ h1 h2, ?_⟩
  intro Z hz g hg
  exact kill j Z hz g (by rw [ite_eq_right hj.ne']; exact hg)

end HodgeAtoms
