module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_atlas_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.two_fibre_product_lift_fst_snd_etale
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.dm_of_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

set_option backward.isDefEq.respectTransparency false

/-- For the chosen forgetting contraction in the stable range, if the atlas data is
expressed relative to a morphism `M` with `f ≫ t ≅ u` and an étale surjective chart
`b` over the base, then the derived pullback-pushforward adjunction unit of `f` is
invertible at every shifted finite locally free sheaf. -/
theorem forgettingRelativeAtlasUnit
    (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed V n β
    letI := degreeStableMapProperty_isClosed V (n + 1) β
    let Mn1 := (degreeStableMapProperty V (n + 1) β).fullsubcategory
    let d := (actualStabilizationStableRange V n β hStable).2.val
    ∀ (S : Over (Spec (.of ℂ))) (η : Mn1.obj ⟨op S⟩) [IsLocallyNoetherian S.left],
      let ζ := (d.1.app ⟨op S⟩).toFunctor.obj η
      let r := d.2.2.2 S η
      ∀ {X Y : StackInGroupoids.{0}}
        (f : StackInGroupoids.Hom X Y)
        (a : StackInGroupoids.Hom (schemeStack ζ.obj.of.obj.curve.total) Y)
        (k : StackInGroupoids.Hom (schemeStack η.obj.of.obj.curve.total) X)
        (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
        {M : StackInGroupoids.{0}}
        (t : StackInGroupoids.Hom Y M) (u : StackInGroupoids.Hom X M)
        (ht : IsRepresentableWith (fun _ _ _ => True) t)
        (hu : IsRepresentableWith (fun _ _ _ => True) u)
        (over : (f ≫ t : X.toSchPseudofunctor ⟶ M.toSchPseudofunctor) ≅ u)
        (b : StackInGroupoids.Hom (schemeStack S.left) M)
        (be : IsRepresentableWith (HoldsViaSome @Etale) b)
        (bs : IsRepresentableWith (HoldsViaSome @Surjective) b)
        (hc : IsTwoCartesian a (schemeStackMap ζ.obj.of.obj.curve.toBase) t b)
        (Q : TwoCartesianSquare f a)
        (_apex : Q.apex = (schemeStack η.obj.of.obj.curve.total).toSchPseudofunctor)
        (_fst : HEq Q.fst k) (_snd : HEq Q.snd (schemeStackMap r))
        (W : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
        (_hW : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) W)
        (j : ℤ),
        IsIso ((derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism f hY hX)).derivedAdj.unit.app
            ((DerivedCategory.singleFunctor _ j).obj W)) := by
  have := degreeStableMapProperty_isClosed V n β
  have := degreeStableMapProperty_isClosed V (n + 1) β
  intro Mn1 d S η _ ζ r X Y f a k hX hY M t u ht hu over b be bs hc Q apex fst snd W hW j
  have hf : IsRepresentableWith (fun _ _ _ => True) f :=
    isRepresentableWith_of_postcomp f t u over ht hu
  have ha : IsRepresentableWith (HoldsViaSome @Etale) a :=
    isRepresentableWith_fst_of_isTwoCartesian hc be
  have hs : IsRepresentableWith (HoldsViaSome @Surjective) a :=
    isRepresentableWith_fst_of_isTwoCartesian hc bs
  have haTrue : IsRepresentableWith (fun _ _ _ => True) a := by
    obtain ⟨hF, hG, hR⟩ := (isRepresentableWith_iff a).mp ha
    exact (isRepresentableWith_iff a).mpr ⟨hF, hG, fun T t => by
      obtain ⟨R, _⟩ := hR T t
      exact ⟨R, trivial⟩⟩
  have hfst : IsRepresentableWith (fun _ _ _ => True)
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f a) :=
    twoFiberProductFst_isRepresentableWith_gen f a hf.1 haTrue.1 haTrue
  have hP : IsDeligneMumford (twoFibreProductStack f a) :=
    isDeligneMumford_of_representable
      (show StackInGroupoids.Hom (twoFibreProductStack f a) X from
        TauCeti.Stack.twoFiberProduct.fst.{1, 0} f a) hfst hX
  exact forgettingAtlasFamily V n β hStable S η (X := X) (Y := Y) f a k hX hY hP hf ha hs
    Q apex fst snd W hW j

end HodgeAtoms.Stack
