module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_div
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.normal_scheme_stack_principal_divisor.scheme_stack_div.generic_point_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- On the dimension-`k` points of a whole normal scheme stack, the stack and scheme principal
coefficients agree under a ring isomorphism of their rational-function fields. -/
@[blueprint "normal_scheme_stack_div_eq_scheme_div_at_dimension_k"]
theorem normalSchemeStack_div_eq_schemeDiv_atDimensionK {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (S : Scheme.{u}) [S.Over (Spec (.of K))]
    [IsIntegral S] [IsNormalScheme S]
    [IsSeparated (S ↘ Spec (.of K))]
    [LocallyOfFiniteType (S ↘ Spec (.of K))]
    [QuasiCompact (S ↘ Spec (.of K))]
    (hS_dim : topologicalKrullDim S = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (SW : IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))))
    (hSW_top : SW.W.objects.prop = ⊤)
    (hSW_dim : SW.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) SW.W.toStack)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hts : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (ξ : StackPoints
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X)
    (hξ : closure {ξ} = Set.range (StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver _ SW.W).left))) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (S ↘ Spec (.of K))
    ∃ b : functionField
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X ξ ≃+*
      S.functionField,
      ∀ (g : (functionField
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X ξ)ˣ)
        (y : S),
        (∃ m : ℕ, @height _ (specializationPreorder
          (StackPoints (StackOver.ofAlgSpace
            (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X))
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) y) = m ∧
          (m : ℤ) = k) →
        div (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X ξ g
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) y) =
          TauCeti.AlgebraicGeometry.AlgebraicCycle.div (Units.map b.toMonoidHom g) y := by
  classical
  letI := LocallyOfFiniteType.isLocallyNoetherian (S ↘ Spec (.of K))
  let A := Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K)))
  let Sover : Over (Spec (.of K)) := Over.mk (S ↘ Spec (.of K))
  let X := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))
  have hgood := @HodgeAtoms.Stack.schemeStackOver_dm_ft (Spec (.of K)) Sover
    (by change IsSeparated (S ↘ Spec (.of K)); infer_instance)
    (by change LocallyOfFiniteType (S ↘ Spec (.of K)); infer_instance)
    (by change QuasiCompact (S ↘ Spec (.of K)); infer_instance)
  have hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X := by
    have hX_sep : dmFiniteTypeProperStacks.IsSeparatedStack X := by
      simpa [X, A, Sover, StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.2.1
    have hX_ft : dmFiniteTypeProperStacks.IsFiniteTypeStack X := by
      simpa [X, A, Sover, StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.2.2
    have hX_dm : IsDeligneMumford X.X := by
      simpa [X, A, Sover, StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.1
    exact ⟨hX_dm, hX_sep, hX_ft⟩
  have hξ_height : ∃ m : ℕ,
      @height _ (specializationPreorder (StackPoints X.X)) ξ = m ∧ (m : ℤ) = k + 1 := by
    apply (HodgeAtoms.Stack.pointHeight_iff_substackDimension X hX (k + 1) ξ).2
    exact ⟨SW, U, t, hSW_dim, ht, hts, hξ⟩
  let i := Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 S)))
      (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)
  let p := (schemeStackMap (𝟙 S)).vcomp i
  have hp : p = schemeStackMap (𝟙 S) := by
    obtain ⟨f, hf, _⟩ := schemeStackHom_representation p
    have hobj := congrArg (fun q : StackInGroupoids.Hom (schemeStack S) (schemeStack S) =>
      pt (yoneda.obj S) (T := S) ((q.app ⟨op S⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩))) hf
    change (𝟙 S ≫ 𝟙 S) ≫ 𝟙 S = 𝟙 S ≫ f at hobj
    have hf1 : f = 𝟙 S := by simpa using hobj.symm
    rw [hf, hf1]
  have hpFiber : StackInGroupoids.Hom.IsFiberwiseEquiv p := by
    have heq : p = Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor := by
      rw [hp]
      apply strongTrans_eq_of_pt
      intro T x
      change pt (yoneda.obj S) x ≫ 𝟙 S = pt (yoneda.obj S) x
      exact Category.comp_id _
    rw [heq]
    exact StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack S)
  obtain ⟨hξS, hclosure, hξSpec, b, hb⟩ := normalSchemeStack_genericPointData k hk S hS_dim
    SW hSW_top hSW_dim U t ht hts p hpFiber ξ hξ
  clear_value p
  subst hp
  refine ⟨b, ?_⟩
  intro g y hy
  have hS_dim' : topologicalKrullDim S = ((k + 1).toNat : WithBot ℕ∞) := by
    simpa [if_pos (by omega : 0 ≤ k + 1)] using hS_dim
  have hdim := HodgeAtoms.topologicalKrullDim_eq_height_of_isClosedImmersion (𝟙 S)
  have htopheight :
      (Order.height (genericPoint S) : WithBot ℕ∞) = ((k + 1).toNat : WithBot ℕ∞) := by
    calc
      _ = topologicalKrullDim S := by simpa using hdim.symm
      _ = _ := hS_dim'
  have hgenericHeight :
      @height _ (specializationPreorder S) (genericPoint S) = (k + 1).toNat := by
    have h := WithBot.coe_injective htopheight
    simpa using h
  have hW : genericPoint S ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension S (k + 1) := by
    rw [TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension]
    exact ⟨(k + 1).toNat, hgenericHeight, by omega⟩
  have h_coefficient :
      div (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X ξ g
        (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) y) =
      TauCeti.AlgebraicGeometry.AlgebraicCycle.div (Units.map b.toMonoidHom g) y := by
    have h := HodgeAtoms.Stack.div_forward_coeff_eq K S k ξ hξ_height g S (𝟙 S) hW
      hξS hclosure hξSpec b.symm hb y
    have hunit : Units.map b.symm.symm.toMonoidHom g = Units.map b.toMonoidHom g :=
      congrArg (fun e => Units.map e.toMonoidHom g) (RingEquiv.symm_symm b)
    have hcycle := congrArg AlgebraicCycle.div hunit
    have hmap := congrArg (fun c => AlgebraicCycle.map (𝟙 S) height height c y) hcycle
    have h' := h.symm.trans hmap
    simpa [X, StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace, AlgSpace.ofScheme,
      schemeStack, schemeStackMap] using h'
  exact h_coefficient

end HodgeAtoms.Stack
