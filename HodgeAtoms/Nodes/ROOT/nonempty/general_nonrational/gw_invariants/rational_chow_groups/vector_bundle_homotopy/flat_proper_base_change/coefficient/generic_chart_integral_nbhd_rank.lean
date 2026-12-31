module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_integral_open_nbhd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_coarse_restrict_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_fibre_finrank_pos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_point_of_scheme_specializes
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Integral neighbourhood of the generic point in a reduced étale chart,
with positive generic rank over the coarse open: a reduced scheme `U₁` with
a representable étale chart `a₁ : U₁ ⟶ V` to an integral closed substack,
a coarse factorisation through a dense open immersion `jB : B ⟶ M_V` via
`s₁ : U₁ ⟶ B`, and a point `x` over the generic point of `B` mapping to the
generic point of `V`, contains an integral open neighbourhood `U_V` of `x`
(modelled on `chartRegularRep_integralNbhd`); the restricted chart is still
representable étale and coarse-compatible, `sV` is dominant, and its
generic fibre over `B` is finite étale (pullback of the étale chart along
`Spec K(B) ⟶ V` composed with the coarse map) and nonempty (the point `x`
gives a point of the fibre), so the generic rank is positive. Step of
`genericFiberChartCoarseFactorisation_exists`. -/
@[blueprint "generic_chart_integral_nbhd_rank"]
theorem genericChartIntegralNbhdRank_exists {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (V : IntegralClosedSubstack X)
    (B : Scheme.{u}) (hB : IsIntegral B)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hjB : (@IsOpenImmersion).presheaf jB)
    (U₁ : Scheme.{u})
    (a₁ : StackInGroupoids.Hom (schemeStack U₁) V.W.toStack)
    (s₁ : U₁ ⟶ B)
    (ha₁ : IsRepresentableWith (HoldsViaSome @Etale) a₁)
    (hcoarse₁ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a₁.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map s₁ ≫ jB))))
    (hred₁ : IsReduced U₁)
    (x : U₁) (hx : s₁ x = genericPoint B)
    (hgenx : closure {StackPoints.ofScheme a₁ x} = Set.univ) :
    ∃ (U_V : Scheme.{u}) (sV : U_V ⟶ B)
      (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack) (_ : IsIntegral U_V),
      Nonempty U_V ∧ IsDominant sV ∧
      IsRepresentableWith (HoldsViaSome @Etale) aV ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))) ∧
      0 < (letI : Algebra B.functionField
              ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
              ((Scheme.ΓSpecIso B.functionField).inv ≫
                (Limits.pullback.snd (sV) (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
        Module.finrank B.functionField
          ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) ∧
      closure {StackPoints.ofScheme aV (genericPoint U_V)} = Set.univ := by
  classical
  haveI : IsIntegral B := hB
  obtain ⟨Ω, η, hη, hintΩ, hgenΩ, hηx⟩ :=
    genericChartIntegralOpenNbhd_exists V U₁ a₁ ha₁ hred₁ x
  haveI : IsIntegral Ω.toScheme := hintΩ
  -- `η` specialises to `x`, so `s₁ η` specialises to the generic point of
  -- `B`; a point specialising to the generic point is the generic point.
  have hsη : s₁ η = genericPoint B := by
    have hspec : s₁ η ⤳ genericPoint B := by
      have h := hηx.map s₁.continuous
      rwa [hx] at h
    have hgen : IsGenericPoint (s₁ η) Set.univ := by
      show closure ({s₁ η} : Set B) = Set.univ
      have hle : closure ({genericPoint B} : Set B) ⊆ closure ({s₁ η} : Set B) := by
        calc closure ({genericPoint B} : Set B)
            ⊆ closure (closure ({s₁ η} : Set B)) :=
              closure_mono (Set.singleton_subset_iff.mpr hspec.mem_closure)
          _ = closure ({s₁ η} : Set B) := closure_closure
      rw [genericPoint_closure] at hle
      exact Set.eq_univ_of_univ_subset hle
    exact hgen.eq (genericPoint_spec B)
  have hgenpt : genericPoint Ω.toScheme = ⟨η, hη⟩ :=
    (genericPoint_spec Ω.toScheme).eq hgenΩ
  refine ⟨Ω.toScheme, Ω.ι ≫ s₁, (schemeStackMap Ω.ι).vcomp a₁, hintΩ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨η, hη⟩⟩
  · -- Dominance: the generic point of `Ω.toScheme` maps to `genericPoint B`.
    apply isDominant_iff_genericPoint_eq.mpr
    show (Ω.ι ≫ s₁) (genericPoint Ω.toScheme) = genericPoint B
    rw [hgenpt]
    show s₁ (Ω.ι (⟨η, hη⟩ : Ω.toScheme)) = genericPoint B
    have hι : Ω.ι (⟨η, hη⟩ : Ω.toScheme) = η := Scheme.Opens.ι_apply Ω _
    rw [hι]
    exact hsη
  · -- The restricted chart is representable étale: composite of the open
    -- immersion (étale) with the étale chart.
    exact compositionRepresentableEtale (schemeStackMap Ω.ι) a₁
      (schemeMap_isRepresentableWith Ω.ι (P := @Etale) inferInstance) ha₁
  · exact genericChartCoarseRestrictOpen V B jB U₁ a₁ s₁ hcoarse₁ Ω
  · exact genericChartFibreFinrankPos V B hB jB hjB U₁ a₁ s₁ ha₁ hcoarse₁ Ω η hη hintΩ hsη
  · -- The generic point of `Ω.toScheme` maps to the generic point of `V`:
    -- it is `η`, which specialises to `x`, and `x` maps to the generic point.
    have hpoint : StackPoints.ofScheme ((schemeStackMap Ω.ι).vcomp a₁)
        (genericPoint Ω.toScheme) = StackPoints.ofScheme a₁ η := by
      rw [hgenpt]
      have hι : Ω.ι (⟨η, hη⟩ : Ω.toScheme) = η := Scheme.Opens.ι_apply Ω _
      have h := StackPoints.ofScheme_precomp a₁ Ω.ι (⟨η, hη⟩ : Ω.toScheme)
      rw [hι] at h
      exact h
    rw [hpoint]
    have hspec := stackPoint_ofScheme_specializes a₁ hηx
    have hle : closure ({StackPoints.ofScheme a₁ x} :
        Set (StackPoints V.W.toStack)) ⊆
        closure ({StackPoints.ofScheme a₁ η} : Set (StackPoints V.W.toStack)) := by
      calc closure ({StackPoints.ofScheme a₁ x} : Set (StackPoints V.W.toStack))
          ⊆ closure (closure ({StackPoints.ofScheme a₁ η} :
              Set (StackPoints V.W.toStack))) :=
            closure_mono (Set.singleton_subset_iff.mpr hspec.mem_closure)
        _ = closure ({StackPoints.ofScheme a₁ η} :
            Set (StackPoints V.W.toStack)) := closure_closure
    rw [hgenx] at hle
    exact Set.eq_univ_of_univ_subset hle

end HodgeAtoms.Stack

