module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_coarse_restrict_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fibre_finite_of_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionFormula
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The restriction of the chart to `Ω` still admits the coarse factorisation.
Its generic fibre is finite and has a point above the generic point of `B`,
so the algebra of global sections has positive finrank. -/
@[blueprint "generic_chart_fibre_finrank_pos"]
theorem genericChartFibreFinrankPos {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (V : IntegralClosedSubstack X)
    (B : Scheme.{u}) (hB : AlgebraicGeometry.IsIntegral B)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hjB : (@IsOpenImmersion).presheaf jB)
    (U₁ : Scheme.{u})
    (a₁ : StackInGroupoids.Hom (schemeStack U₁) V.W.toStack)
    (s₁ : U₁ ⟶ B)
    (ha₁ : IsRepresentableWith (HoldsViaSome @Etale) a₁)
    (hcoarse₁ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a₁.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map s₁ ≫ jB))))
    (Ω : U₁.Opens) (η : U₁) (hη : η ∈ Ω) (_hint : AlgebraicGeometry.IsIntegral Ω.toScheme)
    (hηB : s₁ η = genericPoint B) :
    0 < (letI : Algebra B.functionField
            ((Limits.pullback (Ω.ι ≫ s₁)
              (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd (Ω.ι ≫ s₁)
                (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
        Module.finrank B.functionField
          ((Limits.pullback (Ω.ι ≫ s₁)
            (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) := by
  classical
  haveI : AlgebraicGeometry.IsIntegral B := hB
  haveI : AlgebraicGeometry.IsIntegral Ω.toScheme := _hint
  have hchart := compositionRepresentableEtale _ _
    (schemeStackMap_openImmersion_representableEtale Ω.ι) ha₁
  have hcoarse := genericChartCoarseRestrictOpen V B jB U₁ a₁ s₁ hcoarse₁ Ω
  have hf := genericFibreFiniteOfEtaleChart V B hB jB hjB Ω.toScheme _hint
    ((schemeStackMap Ω.ι).vcomp a₁) (Ω.ι ≫ s₁) hchart hcoarse
  have hstalk := Stacks.AlgebraicGeometry.fromSpecStalk_genericPoint (genericPoint B)
  have hfst : (Ω.ι ≫ s₁) (⟨η, hη⟩ : Ω.toScheme) = genericPoint B := hηB
  have hEq : (Ω.ι ≫ s₁) (⟨η, hη⟩ : Ω.toScheme)
      = (B.fromSpecStalk (genericPoint B))
          (genericPoint (Spec (B.presheaf.stalk (genericPoint B)))) := by
    rw [hfst, hstalk]
  obtain ⟨q, -, -⟩ := Scheme.Pullback.exists_preimage_pullback _ _ hEq
  haveI : Nontrivial
      ↥((Limits.pullback (Ω.ι ≫ s₁)
        (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) := by
    refine ⟨⟨1, 0, ?_⟩⟩
    intro h10
    have hg := congrArg
      ((Limits.pullback (Ω.ι ≫ s₁)
        (B.fromSpecStalk (genericPoint B))).presheaf.germ ⊤ q trivial).hom h10
    rw [map_one, map_zero] at hg
    exact one_ne_zero hg
  letI : Algebra B.functionField
      ↥((Limits.pullback (Ω.ι ≫ s₁)
        (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
    (((Scheme.ΓSpecIso B.functionField).inv ≫
      (Limits.pullback.snd (Ω.ι ≫ s₁)
        (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra)
  haveI : Module.Finite B.functionField
      ↥((Limits.pullback (Ω.ι ≫ s₁) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
    @Scheme.Hom.moduleFinite_appTop B.functionField _ _
      (Limits.pullback.snd (Ω.ι ≫ s₁) (B.fromSpecStalk (genericPoint B))) hf
      (((Scheme.ΓSpecIso B.functionField).inv ≫
        (Limits.pullback.snd (Ω.ι ≫ s₁) (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra)
      rfl
  exact Module.finrank_pos

end HodgeAtoms.Stack
