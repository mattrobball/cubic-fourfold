module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.CategoryTheory.Sites.Point.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_map_flat_at_geometric_point
import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import Mathlib.AlgebraicGeometry.Morphisms.Etale

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Evaluating the section-pair functor of a scheme morphism at a geometric point of the
source gives the functor of lifts of the composite point. -/
@[blueprint "schemeStack_etale_section_pair_fiber"]
theorem sectionPairFunctor_sheafFiber_schemeStackMap {T T' : Scheme.{u}} (f : T' ⟶ T)
    {K : Type u} [Field K] [IsAlgClosed K]
    (s : Spec (CommRingCat.of K) ⟶ T) (s' : Spec (CommRingCat.of K) ⟶ T')
    (hss' : s' ≫ f = s)
    (p' : GrothendieckTopology.Point.{u + 1}
      (etaleTopology (schemeStack T').toSchPseudofunctor))
    (e' : p'.fiber ≅ geometricPointEtaleFiber (schemeStackMap s')) :
    Nonempty ((sectionPairFunctor (schemeStackMap f)
        (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T')) ⋙
        p'.sheafFiber (A := Type (u + 1)) ≅
      geometricPointEtaleFiber (schemeStackMap s)) := by
  have ha : IsRepresentableWith (HoldsViaSome @Etale)
      (𝟙 (schemeStack T).toSchPseudofunctor) := by
    refine IsRepresentableWith.of_fiberwiseEquiv (𝟙 (schemeStack T))
      (StackInGroupoids.Hom.isFiberwiseEquiv_id _) _ ?_
    intro S
    refine ⟨⟨S, 𝟙 (yoneda.obj S), EtaleAtlas.of_isIso _⟩, ?_⟩
    have hid : yoneda.preimage (𝟙 (yoneda.obj S) ≫ 𝟙 (yoneda.obj S)) = 𝟙 S := by simp
    rw [hid]
    exact inferInstanceAs (Etale (𝟙 S))
  have hb : IsRepresentableWith (HoldsViaSome @Etale)
      (𝟙 (schemeStack T').toSchPseudofunctor) := by
    refine IsRepresentableWith.of_fiberwiseEquiv (𝟙 (schemeStack T'))
      (StackInGroupoids.Hom.isFiberwiseEquiv_id _) _ ?_
    intro S
    refine ⟨⟨S, 𝟙 (yoneda.obj S), EtaleAtlas.of_isIso _⟩, ?_⟩
    have hid : yoneda.preimage (𝟙 (yoneda.obj S) ≫ 𝟙 (yoneda.obj S)) = 𝟙 S := by simp
    rw [hid]
    exact inferInstanceAs (Etale (𝟙 S))
  have hηeq : Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f))
        (𝟙 (schemeStack T).toSchPseudofunctor) =
      Pseudofunctor.StrongTrans.vcomp (𝟙 (schemeStack T').toSchPseudofunctor)
        (schemeStackMap f) :=
    strongTrans_eq_of_pt (P := yoneda.obj T) (fun _ _ => rfl)
  have hη : @Iso ((schemeStack T').toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack T').toSchPseudofunctor) (G := (schemeStack T).toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f))
        (𝟙 (schemeStack T).toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (𝟙 (schemeStack T').toSchPseudofunctor)
        (schemeStackMap f)) :=
    eqToIso hηeq
  have hebt : (Pseudofunctor.StrongTrans.app (𝟙 (schemeStack T').toSchPseudofunctor)
        ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk s')) ≅
      ((schemeStackMap s').app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of K))))) :=
    eqToIso (congrArg (fun w : Spec (CommRingCat.of K) ⟶ T' => ULift.up (Discrete.mk w))
      (Category.id_comp s').symm)
  have hcomp : Pseudofunctor.StrongTrans.vcomp (schemeStackMap s') (schemeStackMap f) =
      schemeStackMap s :=
    (schemeStackMap_comp_eq s' f).symm.trans (congrArg schemeStackMap hss')
  obtain ⟨hiso⟩ := sectionPairFunctor_sheafFiber_of_charts (schemeStackMap f)
    (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T') p'
    (⟨K, schemeStackMap s'⟩ : GeometricPoint (schemeStack T')) e'
    (𝟙 (schemeStack T)) ha (𝟙 (schemeStack T')) hb f hη s s' hss' hebt
  exact ⟨hiso ≪≫ eqToIso (congrArg geometricPointEtaleFiber hcomp)⟩

end HodgeAtoms.Stack
