module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import Mathlib.AlgebraicGeometry.Restrict

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Restricting a 2-Cartesian chart square to open subschemes: if
`aW : U_W ⟶ W` and `aV : U_V ⟶ V` form a 2-Cartesian square over `q` via
`h : U_W ⟶ U_V`, and `h'` is the restriction of `h` to open subschemes
`ΩW`, `ΩV` with `ΩW` the full preimage of `ΩV` under `h`
(`ΩW = h ⁻¹ᵁ ΩV`, not merely a smaller open through which `h` factors, so
`ΩW.ι ≫ h = h' ≫ ΩV.ι` with `h'` the induced map on that preimage), then
the restricted charts and
`h'` still form a 2-Cartesian square over `q` (the 2-fibre product over the
open `ΩV` is the corresponding open of the 2-fibre product over `U_V`, which
the original square identifies with `U_W`, and that open is the full
preimage `ΩW`), the restricted `V`-chart is
still representable étale (`compositionRepresentableEtale` applied to the
open immersion), and the coarse factorisation of `aV` whiskers to the
restricted chart. Step of `genericFiberCoarseLiftChart_exists`. -/
@[blueprint "finite_chart_two_cartesian_restrict"]
theorem finiteChartTwoCartesianRestrict {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (U_W U_V B : Scheme.{u})
    (h : U_W ⟶ U_V) (sV : U_V ⟶ B)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (ΩW : U_W.Opens) (ΩV : U_V.Opens) (h' : ΩW.toScheme ⟶ ΩV.toScheme)
    (hfact : ΩW.ι ≫ h = h' ≫ ΩV.ι)
    (hΩW : ΩW = h ⁻¹ᵁ ΩV)
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hcart : IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV)
    (aW' : StackInGroupoids.Hom (schemeStack ΩW.toScheme) W.W.toStack)
    (aV' : StackInGroupoids.Hom (schemeStack ΩV.toScheme) V.W.toStack)
    (haW' : aW' = (schemeStackMap ΩW.ι).vcomp aW)
    (haV' : aV' = (schemeStackMap ΩV.ι).vcomp aV)
    (sV' : ΩV.toScheme ⟶ B) (hsV' : sV' = ΩV.ι ≫ sV)
    (hcoarseV : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB)))) :
    IsTwoCartesian aW' (HodgeAtoms.schemeStackMap h') q.left aV' ∧
    IsRepresentableWith (HoldsViaSome @Etale) aV' ∧
    Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV'.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV' ≫ jB))) := by
  refine ⟨?_, ?_, ?_⟩
  · subst ΩW
    have hr : h' = morphismRestrict h ΩV := by
      apply (cancel_mono ΩV.ι).mp
      rw [← hfact, morphismRestrict_ι]
    subst h'
    exact isTwoCartesian_paste_left hcart
      (schemePullbackIsTwoCartesian (isPullback_morphismRestrict h ΩV).flip) haW' haV'
  · rw [haV']
    exact compositionRepresentableEtale _ _ (schemeStackMap_openImmersion_representableEtale ΩV.ι) haV
  · obtain ⟨μ⟩ := hcoarseV
    have μ2 := (Pseudofunctor.StrongTrans.whiskerLeft (schemeStackMap ΩV.ι)
      (θ := aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (ι := HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB)) ⟨μ⟩).as
    refine ⟨?_⟩
    rw [haV', hsV']
    have hcomp : yoneda.map (ΩV.ι ≫ sV) ≫ jB =
        yoneda.map ΩV.ι ≫ (yoneda.map sV ≫ jB) := by
      rw [yoneda.map_comp, CategoryTheory.Category.assoc]
    rw [hcomp]
    exact ((Pseudofunctor.StrongTrans.associator (schemeStackMap ΩV.ι) aV
        (selectedCoarseDenseAffineOpen X V).2.1.left).hom.as.vcomp μ2).vcomp
      (Pseudofunctor.ofPresheafMapComp (yoneda.map ΩV.ι) (yoneda.map sV ≫ jB)).inv.as

end HodgeAtoms.Stack
