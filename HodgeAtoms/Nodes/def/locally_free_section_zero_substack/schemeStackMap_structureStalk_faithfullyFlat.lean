module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_pullback_reflects_zero.geometric_stalks_detect_zero_module
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_map_flat_at_geometric_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.FaithfullyFlatLocalHom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stalkIso_of_etaleChart_at_geometric_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt


public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Faithful flatness of the étale stalk ring map of a flat scheme morphism, read on scheme
stacks: the stalk at a point represented by a geometric point of the structure map of the
induced étale ringed-topos morphism of a flat morphism of schemes is faithfully flat. It is
flat by the representable-flat stalk lemma, and it is a local homomorphism of local rings
(the étale stalks at geometric points, with the maps to the residue field of the geometric
point), hence faithfully flat. -/
@[blueprint "schemeStackMap_structureStalk_faithfullyFlat"]
theorem schemeStackMap_structureStalk_faithfullyFlat {T T' : Scheme.{u}} (f : T' ⟶ T)
    [AlgebraicGeometry.Flat f]
    (p' : GrothendieckTopology.Point.{u + 1}
      (etaleTopology (schemeStack T').toSchPseudofunctor))
    (x' : GeometricPoint (schemeStack T'))
    (e' : p'.fiber ≅ geometricPointEtaleFiber x'.point) :
    RingHom.FaithfullyFlat
      (((p'.sheafFiber (A := CommRingCat.{u + 1})).map
        (inducedEtaleRingedToposMorphism (schemeStackMap f)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T')).structureMap).hom) := by
  have hflat : RingHom.Flat
      (((p'.sheafFiber (A := CommRingCat.{u + 1})).map
        (inducedEtaleRingedToposMorphism (schemeStackMap f)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T')).structureMap).hom) :=
    structureMap_stalk_flat (schemeStackMap f)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T')
      (schemeStackMap_representableFlat f) p' x' e'
  let t : Spec (CommRingCat.of x'.K) ⟶ T' :=
    CategoryTheory.yoneda.preimage (homOfStrongTrans x'.point)
  have ht : CategoryTheory.yoneda.map t = homOfStrongTrans x'.point :=
    CategoryTheory.yoneda.map_preimage _
  have hφs : ∀ (T0 : Scheme.{u}) (w : T0 ⟶ T'),
      ((schemeStackMap f).app ⟨op T0⟩).toFunctor.obj (ULift.up (Discrete.mk w)) =
        ULift.up (Discrete.mk (w ≫ f)) := fun T0 w => rfl
  have hφs_id' : ∀ (T0 : Scheme.{u}) (w : T0 ⟶ T'),
      ((schemeStackMap (𝟙 T')).app ⟨op T0⟩).toFunctor.obj (ULift.up (Discrete.mk w)) =
        ULift.up (Discrete.mk (w ≫ 𝟙 T')) := fun T0 w => rfl
  have hφs_id : ∀ (T0 : Scheme.{u}) (w : T0 ⟶ T),
      ((schemeStackMap (𝟙 T)).app ⟨op T0⟩).toFunctor.obj (ULift.up (Discrete.mk w)) =
        ULift.up (Discrete.mk (w ≫ 𝟙 T)) := fun T0 w => rfl
  have hobj_x : (x'.point.app ⟨op (Spec (CommRingCat.of x'.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x'.K))))) =
      ULift.up (Discrete.mk t) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := CategoryTheory.yoneda.obj T')
      (op (Spec (CommRingCat.of x'.K)))).injective
    show (homOfStrongTrans x'.point).app (op (Spec (CommRingCat.of x'.K)))
        (𝟙 (Spec (CommRingCat.of x'.K))) = t
    have h : (CategoryTheory.yoneda.map t).app (op (Spec (CommRingCat.of x'.K)))
        (𝟙 (Spec (CommRingCat.of x'.K))) =
        (homOfStrongTrans x'.point).app (op (Spec (CommRingCat.of x'.K)))
          (𝟙 (Spec (CommRingCat.of x'.K))) := by rw [ht]
    rw [← h]
    simp
  obtain ⟨ξ, y, _hy, φr, hφr, i₁, i₂, hsq⟩ :=
    stalkIso_of_etaleChart_at_geometricPoint (schemeStackMap f)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T') p' x' e'
      T (schemeStackMap (𝟙 T)) (schemeStackMap_openImmersion_representableEtale (𝟙 T))
      T' (schemeStackMap (𝟙 T')) (schemeStackMap_openImmersion_representableEtale (𝟙 T'))
      f (schemeStackMap f) hφs
      (eqToIso (by
        apply strongTrans_eq_of_pt
        intro T0 x
        obtain ⟨⟨w⟩⟩ := x
        show (w ≫ 𝟙 T') ≫ f = (w ≫ f) ≫ 𝟙 T
        simp))
      (t ≫ f) t rfl
      (eqToIso (by
        have e1 : ((schemeStackMap (𝟙 T')).app
              ⟨op (Spec (CommRingCat.of x'.K))⟩).toFunctor.obj
            (ULift.up (Discrete.mk t)) = ULift.up (Discrete.mk t) := by
          simpa using hφs_id' (Spec (CommRingCat.of x'.K)) t
        rw [e1, hobj_x]))
      (eqToIso (by
        have e1 : ((schemeStackMap (𝟙 T)).app
              ⟨op (Spec (CommRingCat.of x'.K))⟩).toFunctor.obj
            (ULift.up (Discrete.mk (t ≫ f))) = ULift.up (Discrete.mk (t ≫ f)) := by
          simpa using hφs_id (Spec (CommRingCat.of x'.K)) (t ≫ f)
        have e2 : ((schemeStackMap f).app ⟨op (Spec (CommRingCat.of x'.K))⟩).toFunctor.obj
            ((x'.point.app ⟨op (Spec (CommRingCat.of x'.K))⟩).toFunctor.obj
              (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x'.K)))))) =
            ULift.up (Discrete.mk (t ≫ f)) := by
          rw [hobj_x]
          exact hφs (Spec (CommRingCat.of x'.K)) t
        rw [e1, e2]))
      (by
        haveI : Subsingleton
            (((schemeStackMap f).app ⟨op (Spec (CommRingCat.of x'.K))⟩).toFunctor.obj
              (((schemeStackMap (𝟙 T')).app ⟨op (Spec (CommRingCat.of x'.K))⟩).toFunctor.obj
                (ULift.up (Discrete.mk t))) ⟶
              ((schemeStackMap (𝟙 T)).app ⟨op (Spec (CommRingCat.of x'.K))⟩).toFunctor.obj
                (ULift.up (Discrete.mk (t ≫ f)))) :=
          inferInstanceAs (Subsingleton
            ((show ULift.{u + 1} (Discrete (Spec (CommRingCat.of x'.K) ⟶ T)) from
              (((schemeStackMap f).app ⟨op (Spec (CommRingCat.of x'.K))⟩).toFunctor.obj
                (((schemeStackMap (𝟙 T')).app ⟨op (Spec (CommRingCat.of x'.K))⟩).toFunctor.obj
                  (ULift.up (Discrete.mk t))))).down ⟶
              (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of x'.K) ⟶ T)) from
                (((schemeStackMap (𝟙 T)).app ⟨op (Spec (CommRingCat.of x'.K))⟩).toFunctor.obj
                  (ULift.up (Discrete.mk (t ≫ f))))).down))
        exact Subsingleton.elim _ _)
  haveI : IsLocalRing ↥((p'.sheafFiber (A := CommRingCat.{u + 1})).obj
      ((Sheaf.ringedInverseImage
        (inducedEtaleRingedToposMorphism (schemeStackMap f)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T')).geometric).obj
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) :=
    i₁.symm.isLocalRing
  haveI : IsLocalRing ↥((p'.sheafFiber (A := CommRingCat.{u + 1})).obj
      (structureSheafCommRing (schemeStack T').toSchPseudofunctor)) :=
    i₂.symm.isLocalRing
  haveI : IsLocalHom φr := by
    refine ⟨?_⟩
    intro a ha
    rw [isUnit_iff_ne_zero] at ha ⊢
    intro ha0
    apply ha
    rw [ha0, map_zero]
  have hm_local : IsLocalHom (TauCeti.StrictHenselization.map (f.stalkMap y).hom φr hφr) :=
    TauCeti.StrictHenselization.isLocalHom_map _ _ hφr
  haveI : IsLocalHom
      (((p'.sheafFiber (A := CommRingCat.{u + 1})).map
        (inducedEtaleRingedToposMorphism (schemeStackMap f)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T')).structureMap).hom) := by
    refine ⟨?_⟩
    intro a hua
    have h2 : (TauCeti.StrictHenselization.map (f.stalkMap y).hom φr hφr) (i₁ a) =
        i₂ ((((p'.sheafFiber (A := CommRingCat.{u + 1})).map
          (inducedEtaleRingedToposMorphism (schemeStackMap f)
            (schemeStack_isDeligneMumford T)
            (schemeStack_isDeligneMumford T')).structureMap).hom) a) := by
      have h := DFunLike.congr_fun hsq a
      simpa using h
    have h1 : IsUnit (i₁ a) :=
      hm_local.map_nonunit (i₁ a) (by rw [h2]; exact hua.map i₂.toRingHom)
    have h3 : IsUnit (i₁.symm.toRingHom (i₁ a)) := h1.map i₁.symm.toRingHom
    simpa using h3
  exact Stacks.RingHom.Flat.faithfullyFlat_of_isLocalHom hflat

end HodgeAtoms.Stack
