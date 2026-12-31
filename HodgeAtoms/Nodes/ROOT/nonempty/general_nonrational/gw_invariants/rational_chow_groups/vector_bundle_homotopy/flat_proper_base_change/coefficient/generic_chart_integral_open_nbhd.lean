module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_finite_type
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ReducedComponents
import Hironaka.Scheme.IdealSheaf.Order.Specialization

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Minted sub-step of `genericChartIntegralNbhdRank_exists`: a reduced
scheme `U₁` with a representable étale chart to an integral closed substack
over a field is locally Noetherian (the chart is locally of finite type over
the field, via `chart_locallyOfFiniteType` as used in the proof of
`chartRegularRep_integralNbhd`; that lemma's conclusion is not invoked
here, since it needs a normalization datum, absent here). Take a
Noetherian affine open of `U₁` around a point `x` and an irreducible
component `C` of it containing `x`; `Ω` is `irreducibleComponentOpen C`
(Hironaka's `Resolution.isIntegral_irreducibleComponentOpen_of_isReduced`)
viewed as an open subset of `U₁`, and `η` is the generic point of `C`.
Then `Ω` is integral, `η ∈ Ω`, `η` is a generic point of `Ω`, and `η`
specialises to `x`. Note `x ∈ Ω` is not asserted and may fail: if `x`
lies on another component, that component is removed from `Ω`, so `x`
can lie outside `Ω` (a branch point; cf. Stacks Project, Lemma 37.36.2,
Tag 0CB4). No integral open neighbourhood of `x` is claimed; this weaker
form is what `genericChartIntegralNbhdRank_exists` uses. -/
@[blueprint "generic_chart_integral_open_nbhd"]
theorem genericChartIntegralOpenNbhd_exists {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (V : IntegralClosedSubstack X) (U₁ : Scheme.{u})
    (a₁ : StackInGroupoids.Hom (schemeStack U₁) V.W.toStack)
    (ha₁ : IsRepresentableWith (HoldsViaSome @Etale) a₁)
    (hred₁ : IsReduced U₁) (x : U₁) :
    ∃ (Ω : U₁.Opens) (η : U₁) (hη : η ∈ Ω),
      IsIntegral Ω.toScheme ∧
        IsGenericPoint (⟨η, hη⟩ : Ω.toScheme) Set.univ ∧ η ⤳ x := by
  classical
  haveI : IsReduced U₁ := hred₁
  have hS : dmFiniteTypeProperStacks.IsFiniteTypeStack (V.W.toStackOver X) :=
    closedSubstack_is_finite_type X V
  have hLFT : LocallyOfFiniteType ((V.W.toStackOver X).str
      ((a₁.app (.mk (op U₁))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U₁ ⟶ U₁)) from ⟨⟨𝟙 U₁⟩⟩))) :=
    chart_locallyOfFiniteType (V.W.toStackOver X) hS U₁ a₁ ha₁
  haveI := hLFT
  have hNoeth : IsLocallyNoetherian U₁ :=
    LocallyOfFiniteType.isLocallyNoetherian ((V.W.toStackOver X).str
      ((a₁.app (.mk (op U₁))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U₁ ⟶ U₁)) from ⟨⟨𝟙 U₁⟩⟩)))
  haveI := hNoeth
  obtain ⟨W, hWaff, hxW, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : U₁.Opens)) (x := x) trivial
  haveI : IsNoetherianRing Γ(U₁, W) := hNoeth.component_noetherian ⟨W, hWaff⟩
  haveI : IsAffine W.toScheme := hWaff
  haveI : IsNoetherianRing Γ(W.toScheme, ⊤) :=
    isNoetherianRing_of_ringEquiv _
      (Scheme.restrictFunctorΓ.app (op W)).symm.commRingCatIsoToRingEquiv
  haveI : IsNoetherian W.toScheme :=
    (isNoetherian_iff_of_finite_iSup_eq_top
      (S := fun _ : Unit => (⟨⊤, isAffineOpen_top _⟩ : W.toScheme.affineOpens))
      (by simp)).mpr
      (fun _ => inferInstance)
  obtain ⟨η', hη'gen, hη'x⟩ :=
    TopologicalSpace.Closeds.exists_mem_genericPoints_specializes
      (⊤ : TopologicalSpace.Closeds W.toScheme) (z := (⟨x, hxW⟩ : W.toScheme))
      (Set.mem_univ _)
  have hmax := (TopologicalSpace.Closeds.mem_genericPoints_iff
    (⊤ : TopologicalSpace.Closeds W.toScheme) η').mp hη'gen
  have hC : closure {η'} ∈ irreducibleComponents W.toScheme :=
    ⟨hmax.1.2, fun T hT hle => hmax.2 ⟨Set.subset_univ T, hT⟩ hle⟩
  set ΩW := W.toScheme.irreducibleComponentOpen (closure {η'}) with hΩWdef
  have hintW : IsIntegral ΩW.toScheme :=
    Hironaka.Resolution.isIntegral_irreducibleComponentOpen_of_isReduced _ hC
  haveI := hintW
  set ηΩ := genericPoint ΩW.toScheme with hηΩdef
  set ηW := ΩW.ι ηΩ with hηWdef
  have hηWgen : IsGenericPoint ηW (closure {η'}) := by
    have h := (genericPoint_spec ΩW.toScheme).image ΩW.ι.continuous
    rwa [Set.image_univ, Scheme.Opens.range_ι,
      Hironaka.Resolution.closure_irreducibleComponentOpen _ hC] at h
  have hηW : ηW = η' := hηWgen.eq isGenericPoint_closure
  refine ⟨(ΩW.ι ≫ W.ι).opensRange, (ΩW.ι ≫ W.ι) ηΩ, ?_, ?_, ?_, ?_⟩
  · exact Scheme.Hom.mem_opensRange.mpr ⟨ηΩ, rfl⟩
  · exact IsIntegral.of_isIso (ΩW.ι ≫ W.ι).isoOpensRange.hom
  · rw [isGenericPoint_iff_specializes]
    intro yΩ
    constructor
    · intro _
      exact Set.mem_univ _
    · intro _
      obtain ⟨yΩW, hyΩW⟩ := Scheme.Hom.mem_opensRange.mp yΩ.2
      rw [subtype_specializes_iff, ← hyΩW]
      exact (genericPoint_specializes yΩW).map (ΩW.ι ≫ W.ι).continuous
  · have h1 : ηW ⤳ (⟨x, hxW⟩ : W.toScheme) := hηW ▸ hη'x
    have h2 := h1.map W.ι.continuous
    simpa [hηWdef] using h2

end HodgeAtoms.Stack
