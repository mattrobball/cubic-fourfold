module
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_chart_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_cotangent_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_shift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section
namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "dm" X:arg => schemeStack_isDeligneMumford X

/-- On a smooth ordered smoothing chart the relative cotangent complex of the
closed node stratum is the shifted kernel of the ordinary differential. -/
theorem bigJFixed_smoothing_shift {X Y S : Scheme.{0}} (i : X ⟶ Y) (p : Y ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion i] [Smooth p] [Smooth (i ≫ p)]
    (E : RelativeDmCotangentPresentation (schemeStackMap i)) :
    let g := schemeStackMap i
    let h := schemeStackMap p
    let q := g.vcomp h
    let A := (dmModulePullback g (dm Y) (dm X)).obj (dmBaseDifferentials (dm Y) h)
    let B := dmBaseDifferentials (dm X) q
    ∃ d : A ⟶ B, DmRelativeDifferentialOnSections (dm S) (dm Y) (dm S) (dm X) h q g d ∧
      Epi d ∧ Nonempty (E.cotangentObject (dm X) (dm Y).isAlgebraicStack ≅
        ((DerivedCategory.singleFunctor _ 0).obj (kernel d))⟦(1 : ℤ)⟧) := by
  intro g h q A B
  let W : StackOver S := ⟨schemeStack Y,h⟩
  let Z : StackOver S := ⟨schemeStack X,q⟩
  let e := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm
  let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := g) (dm X)
    (dm Y).isAlgebraicStack (schemeStackSmoothAtlas Y)
  refine (bigJFixed_scheme_triangle (dm X) (dm Y)
    (dm S).isAlgebraicStack g h e).elim fun U hU => hU.elim fun V hV =>
      hV.elim fun b hb => hb.elim fun c ht => ?_
  refine (dmCotangent_homologyZero_square W Z (dm Y) (dm X)
    g (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) e U V).elim fun d hd₀ =>
      hd₀.elim fun w hw => hw.elim fun z hz => ?_
  have hd := hz.1
  have hsq := hz.2.2.2
  have hep : Epi d := (dmConormal_differential_exact_right W Z (dm Y) (dm X)
    g (schemeStackMap_isClosedImmersion i) e (dm S) d hd).1
  refine ⟨d,hd,hep,?_⟩
  let L := DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack X)) 0
  let a := ((bigJFixed_smoothChartPullback p U).2 (dm X) g).some
  have aux (f : StackInGroupoids.Hom (schemeStack X) (schemeStack S))
      (hf : f = schemeStackMap (i ≫ p)) (D : RelativeDmCotangentPresentation f) :
      Nonempty (D.cotangentObject (dm X) (dm S).isAlgebraicStack ≅
        L.obj (dmBaseDifferentials (dm X) f)) := by
    subst f
    exact (bigJFixed_smoothChartPullback (i ≫ p) D).1
  let k := (aux q (schemeStackMap_comp_eq i p).symm V).some
  let j := (bigJFixed_kernel_shift ht d a k w z hsq).some
  exact ⟨(dmCotangentPresentationIso (dm X) (dm Y) g E).symm ≪≫
    dmCotangentPresentationIso (dm X) (dm Y) g P ≪≫ j⟩

end HodgeAtoms
