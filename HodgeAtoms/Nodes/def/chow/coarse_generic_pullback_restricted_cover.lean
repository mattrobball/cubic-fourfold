module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.coarse_generic_pullback_cover
import HodgeAtoms.Nodes.«def».chow.coarse_generic_pullback_opening
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_fst_surjective_of_range
import HodgeAtoms.Nodes.«def».stack_layer.stack_surjective_of_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.categoryStruct

open IntegralSubstack

universe u

/-- Restricted geometric cover for `stack_coarse_generic_pullback_purely_inseparable_descent`:
for every open neighbourhood `D` of `q` there is a smaller open neighbourhood `V'` of `η`
such that the first projection `(W ×_M V') ×_W D → W ×_M V'` is representable étale and
representably surjective. This is assessment #239 step 2, using the open-image shrinking
of `coarseGenericPullback_cover_of_generic`. -/
@[blueprint "coarse_generic_pullback_restricted_cover"]
theorem coarseGenericPullback_restrictedCover_of_generic
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hEtale : IsRepresentableWith (HoldsViaSome @Etale) t) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let α : yoneda.obj U ⟶ c.1.left.obj :=
      homOfStrongTrans (t.vcomp c.2.1.left)
    ∀ (Q : Scheme.{u}) (aQ : Q ⟶ U) (ψ : Q ⟶ V),
      IsPullback (yoneda.map ψ) (yoneda.map aQ) c.2.2.2.1 α →
      ∀ (q : Q) (hqψ : ψ q = genericPoint V) (D : Q.Opens) (hqD : q ∈ D),
        ∃ VV : V.Opens, genericPoint V ∈ VV ∧
          IsRepresentableWith (HoldsViaSome @Etale)
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} c.2.1.left
                ((schemeStackMap VV.ι).vcomp (ofPresheafHom c.2.2.2.1)))
              ((schemeStackMap (D.ι ≫ aQ)).vcomp t)) ∧
          IsRepresentableWith (HoldsViaSome @Surjective)
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} c.2.1.left
                ((schemeStackMap VV.ι).vcomp (ofPresheafHom c.2.2.2.1)))
              ((schemeStackMap (D.ι ≫ aQ)).vcomp t)) := by
  classical
  dsimp only
  intro Q aQ ψ hpb q hqψ D hqD
  obtain ⟨haQopen, -, -⟩ :=
    coarseGenericPullback_opening X W U t hEtale Q aQ ψ hpb q hqψ
  haveI : IsOpenImmersion aQ := haQopen
  obtain ⟨VV, hηVV, hcover⟩ :=
    coarseGenericPullback_cover_of_generic X W U t hEtale Q aQ ψ hpb q hqψ D hqD
  -- The map `D → W` is representably étale: an open immersion of schemes, then `t`.
  haveI : Etale (D.ι ≫ aQ) := inferInstance
  have hpEtale : IsRepresentableWith (HoldsViaSome @Etale)
      ((schemeStackMap (D.ι ≫ aQ)).vcomp t) :=
    compositionRepresentableEtale _ _
      (schemeMap_isRepresentableWith (D.ι ≫ aQ) inferInstance) hEtale
  -- Hence its base change along `W ×_M V' → W` is representably étale.
  have hfstEtale := isRepresentableEtale_twoFiberProduct_fst hpEtale
    (fun T => twoFibreProduct_isGroupoid
      (selectedCoarseDenseAffineOpen X W).2.1.left
      ((schemeStackMap VV.ι).vcomp
        (ofPresheafHom (selectedCoarseDenseAffineOpen X W).2.2.2.1))
      (fun S => W.W.toStack.isGroupoid S) (fun S => (schemeStack _).isGroupoid S) T)
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (selectedCoarseDenseAffineOpen X W).2.1.left
      ((schemeStackMap VV.ι).vcomp
        (ofPresheafHom (selectedCoarseDenseAffineOpen X W).2.2.2.1)))
  -- Surjectivity on stack points: every point of `W ×_M V'` has its `W`-projection hit by `D`.
  have hrange : Set.range (stackPointsMap
        (X := twoFibreProductStack (selectedCoarseDenseAffineOpen X W).2.1.left
          ((schemeStackMap VV.ι).vcomp
            (ofPresheafHom (selectedCoarseDenseAffineOpen X W).2.2.2.1)))
        (Y := W.W.toStack)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (selectedCoarseDenseAffineOpen X W).2.1.left
          ((schemeStackMap VV.ι).vcomp
            (ofPresheafHom (selectedCoarseDenseAffineOpen X W).2.2.2.1)))) ⊆
      Set.range (stackPointsMap ((schemeStackMap (D.ι ≫ aQ)).vcomp t)) := by
    set π := (selectedCoarseDenseAffineOpen X W).2.1.left with hπ
    set eM : StackInGroupoids.Hom (schemeStack _)
        (ofAlgSpace (selectedCoarseDenseAffineOpen X W).1.left) :=
      ofPresheafHom (selectedCoarseDenseAffineOpen X W).2.2.2.1 with heM
    set eVV : StackInGroupoids.Hom (schemeStack _)
        (ofAlgSpace (selectedCoarseDenseAffineOpen X W).1.left) :=
      (schemeStackMap VV.ι).vcomp eM with heVV
    set r : StackInGroupoids.Hom (twoFibreProductStack π eVV) W.W.toStack :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π eVV with hr
    set s : StackInGroupoids.Hom (twoFibreProductStack π eVV) (schemeStack _) :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π eVV with hs
    set p : StackInGroupoids.Hom (schemeStack _) W.W.toStack :=
      (schemeStackMap (D.ι ≫ aQ)).vcomp t with hp
    intro w hw
    obtain ⟨z, rfl⟩ := hw
    -- The coarse image of the `W`-projection is the coarse image of the `V'`-projection.
    have hcoarse : stackPointsMap π (stackPointsMap r z) =
        stackPointsMap eVV (stackPointsMap s z) := by
      have h1 := congrFun (stackPointsMap_comp_of_iso r π (s.vcomp eVV)
        (TauCeti.Stack.twoFiberProduct.iso π eVV)) z
      have h2 := congrFun (stackPointsMap_comp_of_iso s eVV (s.vcomp eVV)
        (@Iso.refl _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory
          (s.vcomp eVV))) z
      exact h1.trans h2.symm
    obtain ⟨v', hv'⟩ := (isHomeomorph_stackPointsOfScheme_id _).surjective
      (stackPointsMap s z)
    have hid : ∀ {Y : StackInGroupoids.{u}} {T : Scheme.{u}}
        (f : StackInGroupoids.Hom (schemeStack T) Y) (x : T),
        StackPoints.ofScheme ((Pseudofunctor.StrongTrans.id
          (schemeStack T).toSchPseudofunctor).vcomp f) x = StackPoints.ofScheme f x :=
      fun f x => StackPoints.ofScheme_eq_of_modification
        (Pseudofunctor.StrongTrans.leftUnitor f).hom.as x
    have hVVpoint : stackPointsMap eVV (stackPointsMap s z) =
        StackPoints.ofScheme eM (VV.ι v') := by
      rw [← hv', stackPointsMap_ofScheme_comp, hid, heVV, schemeStackMap_def]
      exact StackPoints.ofScheme_precomp eM VV.ι v'
    have hmem : VV.ι v' ∈ VV := v'.2
    obtain ⟨d, hdD, hdEq⟩ := hcover (stackPointsMap r z)
      ⟨VV.ι v', hmem, hcoarse.trans hVVpoint⟩
    refine ⟨StackPoints.ofScheme (Pseudofunctor.StrongTrans.id
      (schemeStack _).toSchPseudofunctor) ⟨d, hdD⟩, ?_⟩
    have step := (stackPointsMap_ofScheme_comp
      (Pseudofunctor.StrongTrans.id (schemeStack _).toSchPseudofunctor) p
      ⟨d, hdD⟩).trans (hid p ⟨d, hdD⟩)
    refine step.trans ?_
    have h1 : StackPoints.ofScheme p ⟨d, hdD⟩ =
        StackPoints.ofScheme t (aQ d) := by
      rw [hp, schemeStackMap_def]
      exact StackPoints.ofScheme_precomp t (D.ι ≫ aQ) ⟨d, hdD⟩
    have h2 : stackPointsMap r z = stackPointsMap
          (X := twoFibreProductStack (selectedCoarseDenseAffineOpen X W).2.1.left
            ((schemeStackMap VV.ι).vcomp
              (ofPresheafHom (selectedCoarseDenseAffineOpen X W).2.2.2.1)))
          (Y := W.W.toStack)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            (selectedCoarseDenseAffineOpen X W).2.1.left
            ((schemeStackMap VV.ι).vcomp
              (ofPresheafHom (selectedCoarseDenseAffineOpen X W).2.2.2.1))) z := rfl
    exact h1.trans (hdEq.trans h2)
  have hPoints := stackPointsMap_twoFiberProduct_fst_surjective_of_range_subset _ _ hrange
  have hSurj := isRepresentableWithSurjective_of_etale_stackPointsMap_surjective _
    hfstEtale hPoints
  exact ⟨VV, hηVV, hfstEtale, hSurj⟩

end HodgeAtoms.Stack
