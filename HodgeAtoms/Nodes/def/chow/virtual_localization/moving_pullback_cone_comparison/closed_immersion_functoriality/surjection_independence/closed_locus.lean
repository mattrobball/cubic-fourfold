module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stratum_sets
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stratum_lifts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.closed_immersion_etale_local
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.support_points
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.open_complement
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import TauCeti.CategoryTheory.Sites.Descent.Discrete.TwoFiberProduct
import Mathlib.CategoryTheory.MorphismProperty.Representable
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle

/-!
# The open locus over which a map is a closed immersion
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack


/-- **The locus over which a map is a closed immersion is open.** Let `H : D ⟶ Y` be a map to a separated
Deligne–Mumford stack of finite type. There is a closed substack `T` of `Y` such that `H` is a closed
immersion over the complement of `T`, and a map to `Y` lands in this complement as soon as each of its
points is in the image of an étale scheme chart of `Y` over which `H` is a closed immersion. -/
theorem exists_isClosedImmersion_over_openComplement {k : Type} [Field k]
    {D Y : StackOver (Spec (CommRingCat.of k))}
    (hY : IsSeparatedDMFiniteType Y) (H : StackOver.Hom D Y) :
    ∃ (T : ClosedSubstack Y.X) (h : StackOver.Hom ((T.inverseImage H.left).openComplement D).1
        (T.openComplement Y).1),
      IsTwoCartesian ((T.inverseImage H.left).openComplement D).2.left h.left H.left
        (T.openComplement Y).2.left ∧
      IsClosedImmersion h.left ∧
      ∀ {G : StackOver (Spec (CommRingCat.of k))} (g : StackOver.Hom G Y),
        (∀ x : StackPoints G.X, ∃ (A P : Scheme.{0}) (v : StackInGroupoids.Hom (schemeStack A) Y.X)
          (_ : IsRepresentableWith (HoldsViaSome @Etale) v) (a : A)
          (d : StackInGroupoids.Hom (schemeStack P) D.X) (q : P ⟶ A),
          StackPoints.ofScheme v a = stackPointsMap g.left x ∧
          AlgebraicGeometry.IsClosedImmersion q ∧
          IsTwoCartesian d (schemeStackMap q) H.left v) →
        ∃ g' : StackOver.Hom G (T.openComplement Y).1,
          g'.left.vcomp (T.openComplement Y).2.left = g.left := by
  let O : Set (StackPoints Y.X) := {z | ∃ (A P : Scheme.{0})
    (v : StackInGroupoids.Hom (schemeStack A) Y.X)
    (_ : IsRepresentableWith (HoldsViaSome @Etale) v) (a : A)
    (d : StackInGroupoids.Hom (schemeStack P) D.X) (q : P ⟶ A),
    StackPoints.ofScheme v a = z ∧ AlgebraicGeometry.IsClosedImmersion q ∧
      IsTwoCartesian d (schemeStackMap q) H.left v}
  have hO : @IsOpen _ (StackPoints.instTopologicalSpace Y.X) O := by
    rw [@isOpen_iff_forall_mem_open]
    rintro z ⟨A, P, v, hv, a, d, q, rfl, hq, hcart⟩
    refine ⟨Set.range (StackPoints.ofScheme v), ?_, isOpen_range_ofScheme v hv, ⟨a, rfl⟩⟩
    rintro _ ⟨a', rfl⟩
    exact ⟨A, P, v, hv, a', d, q, rfl, hq, hcart⟩
  obtain ⟨T, hT⟩ := exists_closedSubstack_with_point_range hY Oᶜ
    (by
      rw [dmFiniteTypeProperStacks_pointsTopology]
      exact (@isClosed_compl_iff _ (StackPoints.instTopologicalSpace Y.X) O).2 hO)
  obtain ⟨mU, hmU⟩ := exists_openComplement_isTwoCartesian D Y H T (T.inverseImage H.left)
    (fun S x => ClosedSubstack.mem_inverseImage_iff T H.left ⟨Opposite.op S⟩ x)
  refine ⟨T, mU, isTwoCartesian_swap hmU, ?_, ?_⟩
  · refine isClosedImmersion_of_etaleLocal mU.left fun S t => ?_
    have key : ∀ x : S, ∃ (W : Scheme.{0}) (p : W ⟶ S), Etale p ∧ (∃ w, p w = x) ∧
        ∃ R : SpaceRep mU.left ((schemeStackMap p).vcomp t),
          MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R.toBase := by
      intro x
      have hmemO : StackPoints.ofScheme (t.vcomp (T.openComplement Y).2.left) x ∈ O := by
        have h1 : stackPointsMap (T.openComplement Y).2.left (StackPoints.ofScheme t x) ∈
            Set.range (stackPointsMap (T.openComplement Y).2.left) :=
          ⟨StackPoints.ofScheme t x, rfl⟩
        rw [range_openComplement_eq, hT, compl_compl] at h1
        rwa [stackPointsMap_ofScheme_comp] at h1
      obtain ⟨A, P, v, hv, aPt, d, q, ha, hqCI, hcartP⟩ := hmemO
      obtain ⟨W, -, p, s, o, hpEt, hpo, ⟨eLift⟩⟩ :=
        exists_affine_etale_chart_lift v hv (t.vcomp (T.openComplement Y).2.left) aPt x ha
      have hcell : @Iso ((schemeStack (CategoryTheory.Limits.pullback q s)).toSchPseudofunctor ⟶
            (schemeStack A).toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
          ((schemeStackMap (CategoryTheory.Limits.pullback.fst q s)).vcomp (schemeStackMap q))
          ((schemeStackMap (CategoryTheory.Limits.pullback.snd q s)).vcomp (schemeStackMap s)) := by
        simp only [HodgeAtoms.schemeStackMap_def]
        exact Pseudofunctor.ofPresheafMapCompIsoOfEq
          (by rw [← yoneda.map_comp, ← yoneda.map_comp]
              exact congrArg yoneda.map CategoryTheory.Limits.pullback.condition)
      have hlift : ∀ b : Scheme.{0}ᵒᵖ,
          ((TauCeti.Stack.twoFiberProduct.lift.{1, 0} (schemeStackMap q) (schemeStackMap s)
            (schemeStackMap (CategoryTheory.Limits.pullback.fst q s))
            (schemeStackMap (CategoryTheory.Limits.pullback.snd q s)) hcell).app ⟨b⟩).toFunctor.IsEquivalence := by
        intro b
        exact TauCeti.Stack.twoFiberProduct.isEquivalence_lift_ofPresheafMap_app hcell
          ((IsPullback.of_hasPullback q s).map yoneda) ⟨b⟩
      have hsq1 : IsTwoCartesian (schemeStackMap (CategoryTheory.Limits.pullback.fst q s))
          (schemeStackMap (CategoryTheory.Limits.pullback.snd q s))
          (schemeStackMap q) (schemeStackMap s) :=
        isTwoCartesian_of_lift_isEquivalence _ _ _ _ hcell hlift
      have hsq2 : IsTwoCartesian
          ((schemeStackMap (CategoryTheory.Limits.pullback.fst q s)).vcomp d)
          (schemeStackMap (CategoryTheory.Limits.pullback.snd q s)) H.left
          ((schemeStackMap s).vcomp v) :=
        isTwoCartesian_paste_left hcartP hsq1 rfl rfl
      have hassoc : ((schemeStackMap p).vcomp t).vcomp (T.openComplement Y).2.left =
          (schemeStackMap p).vcomp (t.vcomp (T.openComplement Y).2.left) :=
        strongTrans_vcomp_assoc _ _ _
      have eIso : @Iso ((schemeStack W).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory
          (((schemeStackMap p).vcomp t).vcomp (T.openComplement Y).2.left)
          ((schemeStackMap s).vcomp v) :=
        eqToIso hassoc ≪≫ eLift.symm
      obtain ⟨wTop, hFinal, -⟩ :=
        exists_isTwoCartesian_of_paste (isTwoCartesian_swap hmU) eIso hsq2
      obtain ⟨cellF, hLF⟩ := hFinal.exists_lift_isEquivalence
      let LF := TauCeti.Stack.twoFiberProduct.lift.{1, 0} mU.left ((schemeStackMap p).vcomp t)
        wTop (schemeStackMap (CategoryTheory.Limits.pullback.snd q s)) cellF
      let R : SpaceRep mU.left ((schemeStackMap p).vcomp t) :=
        { space := yoneda.obj (CategoryTheory.Limits.pullback q s)
          isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj _
          equiv := fun b => (LF.app ⟨b⟩).toFunctor
          isEquivalence := hLF
          naturality := fun u => Cat.Hom.toNatIso (LF.naturality u.toLoc) }
      have hbase : R.toBase = yoneda.map (CategoryTheory.Limits.pullback.snd q s) := by
        ext b x
        change R.toBase.app b x = (yoneda.map (CategoryTheory.Limits.pullback.snd q s)).app b x
        rw [SpaceRep.toBase_app]
        change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) b
          (((schemeStackMap (CategoryTheory.Limits.pullback.snd q s)).app ⟨b⟩).toFunctor.obj
            (ULift.up (Discrete.mk x))) = _
        erw [HodgeAtoms.schemeStackMap_def _,
          Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
      have hCI2 : AlgebraicGeometry.IsClosedImmersion
          (CategoryTheory.Limits.pullback.snd q s) :=
        MorphismProperty.of_isPullback (IsPullback.of_hasPullback q s) hqCI
      exact ⟨W, p, hpEt, ⟨o, hpo⟩, R, by rw [hbase]; exact MorphismProperty.relative_map hCI2⟩
    choose W hW hEt hhit hRep using key
    exact ⟨W, hW, hEt, hhit, hRep⟩
  · intro G g hg
    refine liftOpenComplement_of_points T g fun x hx => ?_
    rw [hT] at hx
    obtain ⟨A, P, v, hv, a, d, q, ha, hq, hcart⟩ := hg x
    exact hx ⟨A, P, v, hv, a, d, q, ha, hq, hcart⟩

end HodgeAtoms.Stack
