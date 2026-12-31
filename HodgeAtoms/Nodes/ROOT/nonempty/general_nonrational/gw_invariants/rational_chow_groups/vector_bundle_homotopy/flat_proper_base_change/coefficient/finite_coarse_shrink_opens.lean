module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
public import Mathlib.RingTheory.HopkinsLevitzki

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.finite_open_shrink_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.coarse_open_preimage_exists

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Shrink opens for a finite pullback chart so the coarse map of `W` lands
in the coarse open `A`: given a finite dominant `h : U_W ⟶ U_V` between the
chart schemes of a 2-Cartesian square over `q`, coarse factorisation data
through dense opens `jA`, `jB` compatible with `g` and the coarse map `f`,
and the generic point of `U_V` mapping to the generic point of `V`, shrink
`U_V` to the complement of the finite image `h(U_W ∖ ΩW₀)`, where `ΩW₀` is
the open of `U_W` whose coarse points lie in the image of `jA`
(`coarseOpenPointPreimage`, open by `coarsePairPointPreimage_open_dense` on
the dense open), and let `ΩV` be that open and `ΩW` its preimage under `h`.
The restricted `h'` is finite and dominant (base change of a finite morphism
along an open immersion, and the generic point survives), `ΩV` is integral
nonempty (open neighbourhood of the generic point, modelled on
`chartRegularRep_integralNbhd`) and `ΩW` is reduced. Step of
`genericFiberCoarseLiftChart_exists`. -/
@[blueprint "finite_coarse_shrink_opens"]
theorem finiteCoarseShrinkOpens_exists {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (U_W U_V A B : Scheme.{u})
    (h : U_W ⟶ U_V) (sV : U_V ⟶ B) (g : A ⟶ B)
    (hUW : IsReduced U_W) (hUV : IsIntegral U_V) (hUVne : Nonempty U_V)
    (hA : IsIntegral A) (hB : IsIntegral B)
    (hdh : IsDominant h) (hdsV : IsDominant sV) (hdg : IsDominant g)
    (hfinite : IsFinite h)
    (f : (selectedCoarseDenseAffineOpen S W).1 ⟶
      (selectedCoarseDenseAffineOpen X V).1)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hπf : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen S W).2.1.left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom f.left.hom))
      (q.left.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)))
    (hjA : (@IsOpenImmersion).presheaf jA)
    (hjB : (@IsOpenImmersion).presheaf jB)
    (hjAdense : DenseRange (Points.map jA))
    (hgcomm : yoneda.map g ≫ jB = jA ≫ f.left.hom)
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hcart : IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV)
    (hcoarseV : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))))
    (hposV : 0 < @Module.finrank B.functionField
          ↥((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) _ _
          (@Algebra.toModule _ _ _ _
            (((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra)))
    (hgenU : closure {StackPoints.ofScheme aV (genericPoint U_V)} = Set.univ) :
    ∃ (ΩW : U_W.Opens) (ΩV : U_V.Opens) (h' : ΩW.toScheme ⟶ ΩV.toScheme),
      genericPoint U_V ∈ ΩV ∧
      ΩW.ι ≫ h = h' ≫ ΩV.ι ∧
      ΩW = h ⁻¹ᵁ ΩV ∧
      IsFinite h' ∧ IsDominant h' ∧
      IsReduced ΩW.toScheme ∧ IsReduced ΩV.toScheme ∧ IsIntegral ΩV.toScheme ∧
      Nonempty ΩV.toScheme ∧
      (∀ y : ΩW.toScheme,
        StackPoints.ofScheme ((schemeStackMap ΩW.ι).vcomp aW) y ∈
          coarseOpenPointPreimage (M := (selectedCoarseDenseAffineOpen S W).1.left.obj)
            (selectedCoarseDenseAffineOpen S W).2.1.left jA) := by
  obtain ⟨ΩW₀, hΩW₀coarse, hgen⟩ := coarseOpenPreimage_exists W V q hdense
    U_W U_V A B h sV g hUW hUV hUVne hA hB hdh hdsV hdg hfinite f jA jB hπf hjA hjB
    hjAdense hgcomm aW aV haV hcart hcoarseV hposV hgenU
  haveI := hfinite
  haveI := hdh
  haveI := hUW
  haveI := hUV
  obtain ⟨ΩW, ΩV, h', hgenΩV, hfact, hpreimage, hfin', hdom', hredW, hredV, hintV, hneV, hle⟩ :=
    finiteOpenShrink_exists h ΩW₀ hgen
  refine ⟨ΩW, ΩV, h', hgenΩV, hfact, hpreimage, hfin', hdom', hredW, hredV, hintV, hneV, ?_⟩
  intro y
  have hy0 : ΩW.ι y ∈ ΩW₀ := hle y.2
  have hpoint := hΩW₀coarse (ΩW.ι y) hy0
  exact (StackPoints.ofScheme_precomp aW ΩW.ι y).symm ▸ hpoint

end HodgeAtoms.Stack
