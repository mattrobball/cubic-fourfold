module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.boundary_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.evaluation_map.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.boundary_cycle
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.evaluation_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.boundary_fold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.matched_image

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped DirectSum Classical Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms
open Stack
open TauCeti.AlgebraicGeometry.Chow (ChowGroup)
set_option backward.isDefEq.respectTransparency false

/-- Capping the boundary gives a homogeneous class whose evaluation
is the cut product in the dimension of the two capped factors. -/
@[blueprint "HodgeAtoms.trrBoundaryCycle_capped"]
theorem trrBoundaryCycle_capped
    (Y : SmoothProjectiveComplexVariety)
    (β δ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (s : ℕ) (I : Finset (Fin s)) (k l m : ℕ) (p : Fin s → ℕ)
    (z : ∀ m : ℤ, rationalChowGroup (stableMapDMRealization Y (s + 3) β).X m)
    (hz : trrBoundaryCycle Y β δ I z) :
    letI : IsLocallyNoetherian (schemePower Y.over (s + 3)).left :=
      (schemePower_projective_integral Y (s + 3)).2.1
    let v := Fin.snoc (α := fun _ => ℕ) (Fin.cons k (fun t => p (I.orderEmbOfFin rfl t))) 0
    let w : Fin (Iᶜ.card+3) → ℕ :=
      Fin.cons 0 (Fin.cons l (Fin.cons m (fun t => p (Iᶜ.orderEmbOfFin rfl t))))
    let c := descendantCycleDim Y (I.card+2) v δ
    let d := descendantCycleDim Y (Iᶜ.card+3) w (β-δ)
    let r := c + d - (TopologicalSpace.dim Y.over.left : ℤ)
    let b : Fin (s+3) → ℕ := Fin.cons k (Fin.cons l (Fin.cons m p))
    ∃ C : rationalChowGroup (stableMapDMRealization Y (s+3) β).X r,
      ((List.finRange (s+3)).flatMap (fun t => List.replicate (b t) t)).foldl
        (fun a t => stableMapPsiPowerStep Y (s+3) β t a) z = Pi.single r C ∧
      trrEvaluation_push Y (s+3) β r C =
        trrCutProduct Y I c d
          (trrEvaluation_push Y (I.card+2) δ c (descendantPsiCapClass Y (I.card+2) δ v c))
          (trrEvaluation_push Y (Iᶜ.card+3) (β-δ) d (descendantPsiCapClass Y (Iᶜ.card+3) (β-δ) w d)) := by
  intro v w c d r b
  unfold trrBoundaryCycle at hz
  obtain ⟨hX,hX',hM,P,hP,x,y,prod,hT,hW,test,ι,reg,hι,htest,cell₁,cell₂,
    q,hq,cell,hl,hr,hz⟩ := hz
  let N := TopologicalSpace.dim Y.over.left
  let hQ := twoFibreProduct_dmFiniteType hW hT hP ι test
  let ξ := descendantPsiCapClass Y (I.card+2) δ v c
  let η := descendantPsiCapClass Y (Iᶜ.card+3) (β-δ) w d
  let C := chowProperPushforward ℂ _ hQ hM q hq (refinedGysin hW hT hP ι test N reg (c+d)
    ((bigJFixed_chow_product hX hX' hP x y prod c d).exists.choose ξ η))
  refine ⟨C, ?_, ?_⟩
  · rw [hz]
    exact trrBoundary_fold Y β δ I k l m p hW hT hP ι test N reg
      hX hX' hM x y prod q hq hl hr
  · have H (n : ℕ) : IsSeparatedDMFiniteType (schemeOverStack (schemePower Y.over n)) :=
      let h := schemePower_projective_integral Y n
      @schemeStackOver_dm_ft _ _ h.2.2.2.2.1 h.2.2.2.1 h.2.2.2.2.2
    have E (n : ℕ) (a : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
        (h : IsSeparatedDMFiniteType (stableMapDMRealization Y n a)) :
        IsProperMorphismDMStacks h (H n) (evaluationProductMorphism Y n a) :=
      properDMStack_hom_isProper _ _ (stableMapDMRealization_properties.{0} Y n a).2.2.2.2.2 _
    exact trrMatched_image Y β δ I hX hX' hM P hP x y prod hT hW test ι reg
      hι htest cell₁ cell₂ q hq cell (H _) (H _) (H _) (E _ _ hX) (E _ _ hX') (E _ _ hM) c d ξ η

end HodgeAtoms
