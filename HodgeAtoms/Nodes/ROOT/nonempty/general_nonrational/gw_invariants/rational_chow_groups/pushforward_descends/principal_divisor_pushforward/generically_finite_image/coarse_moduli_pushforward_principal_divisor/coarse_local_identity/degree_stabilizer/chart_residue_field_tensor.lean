module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import HodgeAtoms.Nodes.«def».chow.presheaf_open_immersion_lift_generic
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.generically_finite_principal_divisor_norm_pushforward.fromSpecStalk_appTop_ext
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.eqvGen_rel_iff
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_factorization_of_substack
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_function_field
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import Mathlib.RingTheory.TensorProduct.Nontrivial
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_of_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.coarse_dense_affine_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.dominant_equal_dimension_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.relative_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_coarse_factorisation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_closure_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_local_identity.degree_stabilizer.inseparable_tensor_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.dominant_dimension_eq_of_finite_function_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Reduced
import StacksFrontier.AlgebraicGeometry.Spaces.Decent.ResidueFieldObjectMapEtale
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

private lemma ofPresheaf_hom_eq {P : SchemePresheaf.{u}} {T : LocallyDiscrete Scheme.{u}ᵒᵖ}
    {x y : (Pseudofunctor.ofPresheaf.{u + 1} P).obj T} (f g : x ⟶ y) : f = g :=
  Subsingleton.elim (α := x.down ⟶ y.down) f g

private noncomputable def closedSubstack_subpresheaf
    {K : Type u} [Field K]
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (V₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M)) : SchemePresheaf.{u} :=
  let _ : V₁.W.objects.IsClosedUnderMapObj := V₁.W.isClosedUnderMapObj
  { obj := fun T =>
      { x : M.left.obj.obj T //
          V₁.W.objects.prop ⟨T⟩ ((Pseudofunctor.ofPresheaf.objEquiv (P := M.left.obj) T).symm x) }
    map := fun {T T'} f => TypeCat.ofHom fun x =>
      ⟨M.left.obj.map f x.1,
        ((V₁.W.toStack.toSchPseudofunctor.map f.toLoc).toFunctor.obj ⟨_, x.2⟩).property⟩
    map_id := fun T => by
      ext x
      exact congrFun (congrArg (fun g : M.left.obj.obj T ⟶ M.left.obj.obj T => (g : _ → _))
        (M.left.obj.map_id T)) x.1
    map_comp := fun {T₁ T₂ T₃} f g => by
      ext x
      exact congrFun (congrArg (fun h : M.left.obj.obj T₁ ⟶ M.left.obj.obj T₃ => (h : _ → _))
        (M.left.obj.map_comp f g)) x.1 }

private theorem closedSubstack_subpresheaf_isAlgSpace
    {K : Type u} [Field K]
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (V₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M)) :
    IsAlgebraicSpace (closedSubstack_subpresheaf M V₁) := by
  classical
  let _ : V₁.W.objects.IsClosedUnderIsomorphisms := V₁.W.isClosedUnderIsomorphisms
  let _ : V₁.W.objects.IsClosedUnderMapObj := V₁.W.isClosedUnderMapObj
  let V₁_sub := closedSubstack_subpresheaf M V₁
  let ιV_sub : V₁_sub ⟶ M.left.obj :=
    { app := fun _ => TypeCat.ofHom Subtype.val
      naturality := fun {_ _} _ => by ext x; rfl }
  have hMono_sub : Mono ιV_sub := by
    have : ∀ T : Scheme.{u}ᵒᵖ, Mono (ιV_sub.app T) := fun _ =>
      (CategoryTheory.mono_iff_injective _).mpr Subtype.val_injective
    exact NatTrans.mono_of_mono_app ιV_sub
  apply isAlgebraicSpace_of_relative ιV_sub M.left.property
  intro Z z
  let zSt : StackInGroupoids.Hom (schemeStack Z) (StackOver.ofAlgSpace M).X := ofPresheafHom z
  obtain ⟨RZ, hRZ⟩ := IsClosedImmersion.exists_spaceRep (X := V₁.W.toStack)
    (Y := (StackOver.ofAlgSpace M).X) (i := V₁.W.objects.ι) V₁.W.isClosedImmersion Z zSt
  let Z_sub : Scheme.{u} := hRZ.rep.pullback (𝟙 (yoneda.obj Z))
  let ιZ : Z_sub ⟶ Z := hRZ.rep.snd (𝟙 (yoneda.obj Z))
  have hιZ_ci : AlgebraicGeometry.IsClosedImmersion ιZ := hRZ.property_snd (𝟙 (yoneda.obj Z))
  have hιZ_mono : Mono ιZ := inferInstance
  have hpbZ : IsPullback (hRZ.rep.fst (𝟙 (yoneda.obj Z))) (yoneda.map ιZ)
      RZ.toBase (𝟙 (yoneda.obj Z)) := hRZ.rep.isPullback (𝟙 (yoneda.obj Z))
  let eZ : yoneda.obj Z_sub ≅ RZ.space :=
    hpbZ.isoIsPullback RZ.space (yoneda.obj Z) (IsPullback.id_horiz RZ.toBase)
  have heZ : eZ.hom ≫ RZ.toBase = yoneda.map ιZ :=
    hpbZ.isoIsPullback_hom_snd RZ.space (yoneda.obj Z) (IsPullback.id_horiz RZ.toBase)
  have hZ_mem : ∀ (T : Scheme.{u}) (u : T ⟶ Z),
      (∃ v : T ⟶ Z_sub, v ≫ ιZ = u) ↔
        V₁.W.objects.prop ⟨op T⟩
          ((Pseudofunctor.ofPresheaf.objEquiv (P := M.left.obj) (op T)).symm (z.app (op T) u)) := by
    intro T u
    constructor
    · rintro ⟨v, rfl⟩
      let w : RZ.space.obj (op T) := eZ.hom.app (op T) v
      have hw_base : RZ.toBase.app (op T) w = v ≫ ιZ := by
        have h := congrArg (fun α : yoneda.obj Z_sub ⟶ yoneda.obj Z => α.app (op T) v) heZ
        simpa [w] using h
      let c := RZ.objOf w
      have hc_snd : c.snd = ULift.up (Discrete.mk (v ≫ ιZ)) := by
        have htb := RZ.toBase_app (op T) w
        exact (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Z) (op T)).injective
          (htb.symm.trans hw_base)
      have hiso : c.fst.obj ≅ (zSt.app ⟨op T⟩).toFunctor.obj ⟨⟨v ≫ ιZ⟩⟩ :=
        c.iso ≪≫ eqToIso (congrArg (zSt.app ⟨op T⟩).toFunctor.obj hc_snd)
      have _ := V₁.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op T⟩
      exact ((V₁.W.objects.prop ⟨op T⟩).prop_iff_of_iso hiso).mp c.fst.property
    · intro hW
      let c : CategoryTheory.Limits.CategoricalPullback (V₁.W.objects.ι.app ⟨op T⟩).toFunctor
          (zSt.app ⟨op T⟩).toFunctor :=
        ⟨⟨(zSt.app ⟨op T⟩).toFunctor.obj ⟨⟨u⟩⟩, hW⟩, ULift.up (Discrete.mk u), Iso.refl _⟩
      let w : RZ.space.obj (op T) := RZ.pointOf c
      let v : T ⟶ Z_sub := eZ.inv.app (op T) w
      refine ⟨v, ?_⟩
      have h1 : eZ.hom.app (op T) v = w := by
        change (eZ.inv ≫ eZ.hom).app (op T) w = w; rw [Iso.inv_hom_id]; rfl
      have h2 : RZ.toBase.app (op T) w = u := by
        have htb := RZ.toBase_app (op T) w
        obtain ⟨eIso⟩ := (RZ.pointOf_eq_iff).mp (SpaceRep.pointOf_objOf RZ w)
        exact htb.trans (hom_eq (yoneda.obj Z) eIso.hom.snd)
      have h3 := congrArg (fun α : yoneda.obj Z_sub ⟶ yoneda.obj Z => α.app (op T) v) heZ
      change (eZ.hom ≫ RZ.toBase).app (op T) v = v ≫ ιZ at h3
      rw [← h3]
      change RZ.toBase.app (op T) (eZ.hom.app (op T) v) = u
      rw [h1, h2]
  let k : yoneda.obj Z_sub ⟶ V₁_sub :=
    { app := fun T => TypeCat.ofHom fun v =>
        ⟨z.app T (v ≫ ιZ), (hZ_mem T.unop (v ≫ ιZ)).mp ⟨v, rfl⟩⟩
      naturality := fun {T T'} f => by
        ext v
        apply Subtype.ext
        change z.app T' ((f.unop ≫ v) ≫ ιZ) = M.left.obj.map f (z.app T (v ≫ ιZ))
        rw [Category.assoc]
        exact congrFun (congrArg (fun h : (yoneda.obj Z).obj T ⟶ M.left.obj.obj T' => (h : _ → _))
          (z.naturality f)) (v ≫ ιZ) }
  have hcomm : k ≫ ιV_sub = yoneda.map ιZ ≫ z := by ext T v; rfl
  have hpb : IsPullback k (yoneda.map ιZ) ιV_sub z := by
    refine IsPullback.of_isLimit' ⟨hcomm⟩ ?_
    have hLift : ∀ (s : Limits.PullbackCone ιV_sub z) (T : Scheme.{u}ᵒᵖ) (x : s.pt.obj T),
        ∃ v : T.unop ⟶ Z_sub, v ≫ ιZ = s.snd.app T x := fun s T x =>
      (hZ_mem T.unop (s.snd.app T x)).mpr (by
        have h := congrArg (fun α : s.pt ⟶ M.left.obj => α.app T x) s.condition
        change (s.fst.app T x).1 = z.app T (s.snd.app T x) at h
        rw [← h]; exact (s.fst.app T x).2)
    refine Limits.PullbackCone.IsLimit.mk _
      (fun s =>
        { app := fun T => TypeCat.ofHom fun x => Classical.choose (hLift s T x)
          naturality := fun {T T'} f => by
            ext x
            apply (cancel_mono ιZ).mp
            have h1 := Classical.choose_spec (hLift s T x)
            have h2 := Classical.choose_spec (hLift s T' (s.pt.map f x))
            change Classical.choose (hLift s T' (s.pt.map f x)) ≫ ιZ =
              (f.unop ≫ Classical.choose (hLift s T x)) ≫ ιZ
            rw [h2, Category.assoc, h1]
            exact ConcreteCategory.congr_hom (s.snd.naturality f) x })
      (fun s => by
        apply (cancel_mono ιV_sub).mp
        ext T x
        have h1 := Classical.choose_spec (hLift s T x)
        have hcond := congrArg (fun α : s.pt ⟶ M.left.obj => α.app T x) s.condition
        change z.app T (Classical.choose (hLift s T x) ≫ ιZ) = (s.fst.app T x).1
        rw [h1]; exact hcond.symm)
      (fun s => by
        ext T x
        exact Classical.choose_spec (hLift s T x))
      (fun s m _ hm2 => by
        ext T x
        apply (cancel_mono ιZ).mp
        have h1 := Classical.choose_spec (hLift s T x)
        have h2 := congrArg (fun α : s.pt ⟶ yoneda.obj Z => α.app T x) hm2
        exact h2.trans h1.symm)
  exact ⟨yoneda.obj Z_sub, k, yoneda.map ιZ, hpb, Spaces.IsAlgebraicSpace.yoneda_obj Z_sub⟩

/-- For an integral closed substack `V₁` of an algebraic space `M` over `Spec K`, any algebraic
space `M_V` with a universal morphism `π_V : V₁.W ⟶ M_V` (in particular, the coarse moduli space
of `V₁`) embeds as a closed subpresheaf `ιV_MV : M_V ⟶ M` that is a monomorphism of presheaves
and identifies `π_V ≫ ιV_MV` with the closed-substack inclusion `V₁.W ⟶ M`. -/
private theorem closedSubstack_ofAlgSpace_coarse_embed
    {K : Type u} [Field K]
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (V₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (M_V : AlgSpace.{u})
    (π_V : StackInGroupoids.Hom V₁.W.toStack (ofAlgSpace M_V))
    (hInit : ∀ (A : AlgSpace.{u}) (ψ : StackInGroupoids.Hom V₁.W.toStack (ofAlgSpace A)),
      ∃! f : M_V ⟶ A, Nonempty (Pseudofunctor.StrongTrans.Modification
        (π_V.vcomp (ofPresheafHom f.hom)) ψ)) :
    ∃ (ιV_MV : M_V.obj ⟶ M.left.obj),
      Mono ιV_MV ∧
      π_V.vcomp (ofPresheafHom ιV_MV) =
        (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left ∧
      (∀ (T : Scheme.{u}) (z : yoneda.obj T ⟶ M.left.obj),
        (∃ w : yoneda.obj T ⟶ M_V.obj, w ≫ ιV_MV = z) ↔
          V₁.W.objects.prop ⟨op T⟩
            (((ofPresheafHom z : StackInGroupoids.Hom (schemeStack T)
              (StackOver.ofAlgSpace M).X).app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)) := by
  classical
  let _ : V₁.W.objects.IsClosedUnderIsomorphisms := V₁.W.isClosedUnderIsomorphisms
  let _ : V₁.W.objects.IsClosedUnderMapObj := V₁.W.isClosedUnderMapObj
  let V₁_sub : SchemePresheaf.{u} := closedSubstack_subpresheaf M V₁
  let ιV_sub : V₁_sub ⟶ M.left.obj :=
    { app := fun _ => TypeCat.ofHom Subtype.val
      naturality := fun {_ _} _ => by ext x; rfl }
  have hMono_sub : Mono ιV_sub := by
    have : ∀ T : Scheme.{u}ᵒᵖ, Mono (ιV_sub.app T) := fun _ =>
      (CategoryTheory.mono_iff_injective _).mpr Subtype.val_injective
    exact NatTrans.mono_of_mono_app ιV_sub
  let V₁_sp : AlgSpace.{u} := ⟨V₁_sub, closedSubstack_subpresheaf_isAlgSpace M V₁⟩
  let incl : StackInGroupoids.Hom V₁.W.toStack (ofAlgSpace M.left) :=
    (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left
  let π_sub : StackInGroupoids.Hom V₁.W.toStack (ofAlgSpace V₁_sp) :=
    { app := fun T => Cat.Hom.ofFunctor
        { obj := fun x => ⟨⟨⟨pt M.left.obj x.obj, x.property⟩⟩⟩
          map := fun {x y} f =>
            eqToHom (congrArg (fun z : V₁_sub.obj T.as =>
              (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (V₁_sub.obj T.as))))
              (Subtype.ext (hom_eq M.left.obj f.hom)))
          map_id := fun _ => ofPresheaf_hom_eq _ _
          map_comp := fun _ _ => ofPresheaf_hom_eq _ _ }
      naturality := fun {T T'} u => Cat.Hom.isoMk
        { hom :=
            { app := fun _ => 𝟙 _
              naturality := fun _ _ _ => ofPresheaf_hom_eq _ _ }
          inv :=
            { app := fun _ => 𝟙 _
              naturality := fun _ _ _ => ofPresheaf_hom_eq _ _ }
          hom_inv_id := by ext _; exact ofPresheaf_hom_eq _ _
          inv_hom_id := by ext _; exact ofPresheaf_hom_eq _ _ }
      naturality_naturality := fun _ => by ext _; exact ofPresheaf_hom_eq _ _
      naturality_id := fun _ => by ext _; exact ofPresheaf_hom_eq _ _
      naturality_comp := fun _ _ => by ext _; exact ofPresheaf_hom_eq _ _ }
  obtain ⟨f, ⟨hf⟩⟩ := (hInit V₁_sp π_sub).exists
  let mkObj : ∀ (T : Scheme.{u}) (x : V₁_sub.obj (op T)),
      V₁.W.toStack.toSchPseudofunctor.obj (.mk (op T)) :=
    fun T x => ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := M.left.obj) (op T)).symm x.1, x.2⟩
  let g_hom : V₁_sub ⟶ M_V.obj :=
    { app := fun T => TypeCat.ofHom fun x => pt M_V.obj
        ((π_V.app (.mk T)).toFunctor.obj (mkObj T.unop x))
      naturality := fun {T T'} u => by
        ext x
        exact Discrete.eq_of_hom ((π_V.naturality u.toLoc).hom.toNatTrans.app (mkObj T.unop x)) }
  let g : V₁_sp ⟶ M_V := ⟨g_hom⟩
  have hf_eq : π_V.vcomp (ofPresheafHom f.hom) = π_sub :=
    strongTrans_eq_of_modification_ofAlgSpace (F := V₁.W.toStack.toSchPseudofunctor)
      (M := V₁_sp) ⟨hf⟩
  have hg_eq : π_sub.vcomp (ofPresheafHom g.hom) = π_V := by
    apply strongTrans_eq_of_pt
    intro T x
    have hx : mkObj T ⟨pt M.left.obj x.obj, x.property⟩ = x := by
      cases x with | mk xo xp =>
      cases xo with | up xo =>
      cases xo with | mk xo =>
      rfl
    exact congrArg (fun y => pt M_V.obj ((π_V.app ⟨op T⟩).toFunctor.obj y)) hx
  have hgf : g ≫ f = 𝟙 V₁_sp := by
    apply ObjectProperty.hom_ext
    ext T x
    exact Discrete.eq_of_hom ((hf.app (.mk T)).toNatTrans.app (mkObj T.unop x))
  have hfg : f ≫ g = 𝟙 M_V := by
    have hcomp : π_V.vcomp (ofPresheafHom (f ≫ g).hom) =
        (π_V.vcomp (ofPresheafHom f.hom)).vcomp (ofPresheafHom g.hom) := by
      apply strongTrans_eq_of_pt
      intro T x
      exact rfl
    have h1 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (π_V.vcomp (ofPresheafHom (f ≫ g).hom)) π_V) :=
      nonempty_modification_of_eq
        (hcomp.trans ((congrArg (fun k : StackInGroupoids.Hom V₁.W.toStack (ofAlgSpace V₁_sp) =>
          k.vcomp (ofPresheafHom g.hom)) hf_eq).trans hg_eq))
    have h2 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (π_V.vcomp (ofPresheafHom (𝟙 M_V.obj))) π_V) :=
      nonempty_modification_of_eq (strongTrans_eq_of_pt fun _ _ => rfl)
    exact (hInit M_V π_V).unique h1 h2
  let eV : M_V ≅ V₁_sp := ⟨f, g, hfg, hgf⟩
  let ιV_MV : M_V.obj ⟶ M.left.obj := eV.hom.hom ≫ ιV_sub
  have heV_hi : eV.hom.hom ≫ eV.inv.hom = 𝟙 M_V.obj :=
    congrArg (fun k : M_V ⟶ M_V => k.hom) eV.hom_inv_id
  have heV_ih : eV.inv.hom ≫ eV.hom.hom = 𝟙 V₁_sub :=
    congrArg (fun k : V₁_sp ⟶ V₁_sp => k.hom) eV.inv_hom_id
  have hMono_MV : Mono ιV_MV := by
    have : IsIso eV.hom.hom := ⟨eV.inv.hom, heV_hi, heV_ih⟩
    exact mono_comp _ _
  have hπV_eq : π_V.vcomp (ofPresheafHom ιV_MV) = incl := by
    apply strongTrans_eq_of_pt
    intro T x
    exact congrArg (fun k : StackInGroupoids.Hom V₁.W.toStack (ofAlgSpace V₁_sp) =>
      (pt V₁_sub ((k.app ⟨op T⟩).toFunctor.obj x)).1) hf_eq
  refine ⟨ιV_MV, hMono_MV, hπV_eq, fun T z => ?_⟩
  constructor
  · rintro ⟨w, rfl⟩
    let y : V₁_sub.obj (op T) := (w ≫ eV.hom.hom).app (op T) (𝟙 T)
    exact y.2
  · intro hW
    let w_sub : yoneda.obj T ⟶ V₁_sub :=
      { app := fun T' => TypeCat.ofHom fun u =>
          ⟨z.app T' u, by
            have h1 : z.app T' u = M.left.obj.map u.op (z.app (op T) (𝟙 T)) := by
              have hnat := ConcreteCategory.congr_hom (z.naturality u.op) (𝟙 T)
              simpa using hnat
            rw [h1]
            exact ((V₁.W.toStack.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
              ⟨((ofPresheafHom z : StackInGroupoids.Hom (schemeStack T)
                (StackOver.ofAlgSpace M).X).app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩, hW⟩).property⟩
        naturality := fun {T₁ T₂} u => by
          ext v
          apply Subtype.ext
          exact ConcreteCategory.congr_hom (z.naturality u) v }
    refine ⟨w_sub ≫ eV.inv.hom, ?_⟩
    rw [Category.assoc, show eV.inv.hom ≫ ιV_MV = ιV_sub from by
      dsimp [ιV_MV]; rw [← Category.assoc, heV_ih, Category.id_comp]]
    ext T' u; rfl

/-- Step 1 helper: any integral affine dense open `j : V ⟶ M_W'` of a substack's selected coarse
moduli space is locally of finite type over `Spec K` and has Krull dimension `W'.dimension`. -/
private theorem chart_residue_field_dense_open_data
    {K : Type u} [Field K]
    {S' : StackOver (Spec (CommRingCat.of K))}
    (W' : IntegralClosedSubstack S')
    (V : Scheme.{u}) [AlgebraicGeometry.IsIntegral V] [IsAffine V] [Nonempty V]
    (j : yoneda.obj V ⟶ (selectedCoarseDenseAffineOpen S' W').1.left.obj)
    (hj_open : (@IsOpenImmersion).presheaf j)
    (hj_dense : DenseRange (Points.map j)) :
    let sV : V ⟶ Spec (CommRingCat.of K) :=
      yoneda.preimage (j ≫ (selectedCoarseDenseAffineOpen S' W').1.hom.hom)
    LocallyOfFiniteType sV ∧ topologicalKrullDim V = W'.dimension := by
  classical
  intro sV
  let cW := selectedCoarseDenseAffineOpen S' W'
  have hsV_lft : LocallyOfFiniteType sV :=
    coarseOpenChart_locallyOfFiniteType S' W' hj_open
  refine ⟨hsV_lft, ?_⟩
  rw [← coarseDenseAffineDimension S' W']
  have hInt0 : AlgebraicGeometry.IsIntegral cW.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties S' W').2.2
  have hj0_open : (@IsOpenImmersion).presheaf cW.2.2.2.1 := cW.2.2.2.2.2.2.2.2.2.1
  have hj0_dense : DenseRange (Points.map cW.2.2.2.1) := cW.2.2.2.2.2.2.2.2.2.2
  have hpb := hj_open.rep.isPullback cW.2.2.2.1
  let W0 := hj_open.rep.pullback cW.2.2.2.1
  let p0 : W0 ⟶ cW.2.2.1 := hj_open.rep.snd cW.2.2.2.1
  let p1 : W0 ⟶ V := yoneda.preimage (hj_open.rep.fst cW.2.2.2.1)
  have hp0_open : IsOpenImmersion p0 := hj_open.property_snd cW.2.2.2.1
  have hp1_open : IsOpenImmersion p1 := by
    let eW : W0 ≅ hj0_open.rep.pullback j :=
      yoneda.preimageIso (hpb.flip.isoIsPullback _ _ (hj0_open.rep.isPullback j))
    have hc : eW.hom ≫ hj0_open.rep.snd j = p1 := by
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage, show yoneda.map eW.hom = _ from yoneda.map_preimage _]
      exact hpb.flip.isoIsPullback_hom_snd _ _ (hj0_open.rep.isPullback j)
    rw [← hc]
    have : IsOpenImmersion (hj0_open.rep.snd j) := hj0_open.property_snd j
    have : IsIso eW.hom := Iso.isIso_hom eW
    infer_instance
  have hW0_ne : Nonempty W0 := by
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W'.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    obtain ⟨ξ, hξ⟩ := integral_points_generic W'
    obtain ⟨a, ha⟩ := StackPoints.exists_rep ξ
    obtain ⟨kF, hkF, ⟨eSpec⟩⟩ := a.isSpecOfField
    let _ : Field kF := hkF.toField
    let xF : Spec (CommRingCat.of kF) := IsLocalRing.closedPoint kF
    let rF : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of kF))) W'.W.toStack :=
      (StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of kF)) W'.W.toStack).inverse.obj
        ((W'.W.toStack.toSchPseudofunctor.map eSpec.inv.op.toLoc).toFunctor.obj a.x)
    have hrF_gen : closure ({StackPoints.ofScheme rF xF} :
        Set (dmFiniteTypeProperStacks.points W'.W.toStack)) = Set.univ := by
      have hpt : StackPoints.ofScheme rF xF = ξ := by
        rw [← ha, StackPoints.mk_eq_quot_mk, StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
        have h1 : (rF.app ⟨op (Spec (CommRingCat.of kF))⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩ ≅
            (W'.W.toStack.toSchPseudofunctor.map eSpec.inv.op.toLoc).toFunctor.obj a.x :=
          (StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of kF)) W'.W.toStack).counitIso.app _
        refine Quot.sound ⟨Spec ((Spec (CommRingCat.of kF)).residueField xF),
          ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
          (Spec (CommRingCat.of kF)).fromSpecResidueField xF ≫ eSpec.inv, ⟨?_⟩⟩
        exact (Cat.Hom.toNatIso (W'.W.toStack.toSchPseudofunctor.mapId _)).app _ ≪≫
          (W'.W.toStack.toSchPseudofunctor.map
            ((Spec (CommRingCat.of kF)).fromSpecResidueField xF).op.toLoc).toFunctor.mapIso h1 ≪≫
          (Cat.Hom.toNatIso (W'.W.toStack.toSchPseudofunctor.mapComp _ _)).symm.app a.x
      rw [hpt]; exact hξ
    obtain ⟨φ₁, -, hφ₁⟩ := genericChart_coarse_factorisation W' V j hj_open hj_dense inferInstance
      kF rF hrF_gen
    obtain ⟨φ₀, -, hφ₀⟩ := genericChart_coarse_factorisation W' cW.2.2.1 cW.2.2.2.1 hj0_open
      hj0_dense hInt0 kF rF hrF_gen
    have hEq_of : ofPresheafHom (yoneda.map φ₁ ≫ j) =
        ofPresheafHom (yoneda.map φ₀ ≫ cW.2.2.2.1) :=
      (strongTrans_eq_of_modification_ofAlgSpace hφ₁).symm.trans
        (strongTrans_eq_of_modification_ofAlgSpace hφ₀)
    have hEq : yoneda.map φ₁ ≫ j = yoneda.map φ₀ ≫ cW.2.2.2.1 := by
      ext T t
      cases T with | op T =>
      exact congrArg (fun k : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of kF)))
          (ofAlgSpace cW.1.left) => pt cW.1.left.obj ((k.app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩)) hEq_of
    let uW : Spec (CommRingCat.of kF) ⟶ W0 :=
      yoneda.preimage (hpb.lift (yoneda.map φ₁) (yoneda.map φ₀) hEq)
    exact ⟨uW xF⟩
  have hs0_lft : LocallyOfFiniteType (yoneda.preimage (cW.2.2.2.1 ≫ cW.1.hom.hom)) :=
    coarseDenseAffine_locallyOfFiniteType S' W'
  have hdim_open : ∀ {Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral Y] (p : W0 ⟶ Y)
      [IsOpenImmersion p] (sY : Y ⟶ Spec (CommRingCat.of K)) (hsY : LocallyOfFiniteType sY),
      topologicalKrullDim W0 = topologicalKrullDim Y := by
    intro Y _ p _ sY hsY
    have hdom : IsDominant p := by
      refine ⟨?_⟩
      rw [denseRange_iff_closure_range]
      have hopen : IsOpen (Set.range p) := p.isOpenEmbedding.isOpen_range
      have hne : (Set.range p).Nonempty := ⟨p hW0_ne.some, ⟨hW0_ne.some, rfl⟩⟩
      have hgen : genericPoint Y ∈ Set.range p :=
        ((genericPoint_spec Y).mem_open_set_iff hopen).mpr (by simpa using hne)
      apply le_antisymm (Set.subset_univ _)
      calc Set.univ = closure ({genericPoint Y} : Set Y) := (genericPoint_spec Y).symm
        _ ⊆ closure (Set.range p) := closure_mono (Set.singleton_subset_iff.mpr hgen)
    have : AlgebraicGeometry.IsIntegral W0 := AlgebraicGeometry.isIntegral_of_isOpenImmersion p
    have hff_iso : IsIso (Scheme.Hom.functionFieldMap p) := inferInstance
    have hfin_ff : letI : Algebra Y.functionField W0.functionField :=
          (Scheme.Hom.functionFieldMap p).hom.toAlgebra
        FiniteDimensional Y.functionField W0.functionField := by
      let _ : Algebra Y.functionField W0.functionField :=
        (Scheme.Hom.functionFieldMap p).hom.toAlgebra
      exact Module.Finite.of_surjective (Algebra.linearMap Y.functionField W0.functionField)
        ((ConcreteCategory.isIso_iff_bijective (Scheme.Hom.functionFieldMap p)).mp hff_iso).2
    exact topologicalKrullDim_eq_of_dominant_finite_functionField (p ≫ sY) sY
      inferInstance hsY p hdom rfl hfin_ff
  exact (hdim_open p1 sV hsV_lft).symm.trans
    (hdim_open p0 (yoneda.preimage (cW.2.2.2.1 ≫ cW.1.hom.hom)) hs0_lft)

/-- Step 2a helper: pull back `V₁.W` along an étale chart `m0 : U0 ⟶ M` to get a reduced closed
subscheme `ιV : Z_V ↪ U0` with étale `φ_ZV : Z_V ⟶ M_V` lifting `ιV ≫ m0`. -/
private theorem chart_residue_field_pullback_V1
    {K : Type u} [Field K]
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (V₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (U0 : Scheme.{u})
    (m0 : yoneda.obj U0 ⟶ M.left.obj)
    (hm0_et : MorphismProperty.presheaf @Etale m0)
    (ιV_MV : (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).1.left.obj ⟶ M.left.obj)
    (hMono_MV : Mono ιV_MV)
    (hπV_eq : (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).2.1.left.vcomp
      (ofPresheafHom ιV_MV) = (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)
    (hMV_mem : ∀ (T : Scheme.{u}) (z : yoneda.obj T ⟶ M.left.obj),
      (∃ w : yoneda.obj T ⟶ (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).1.left.obj,
        w ≫ ιV_MV = z) ↔
      V₁.W.objects.prop ⟨op T⟩
        (((ofPresheafHom z : StackInGroupoids.Hom (schemeStack T)
          (StackOver.ofAlgSpace M).X).app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)) :
    let bV := selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁
    let m0St : StackInGroupoids.Hom (schemeStack U0) (StackOver.ofAlgSpace M).X := ofPresheafHom m0
    ∃ (Z_V : Scheme.{u}) (ιV : Z_V ⟶ U0)
      (_ : AlgebraicGeometry.IsClosedImmersion ιV)
      (_ : AlgebraicGeometry.IsReduced Z_V)
      (tZV : StackInGroupoids.Hom (schemeStack Z_V) V₁.W.toStack)
      (φ_ZV : yoneda.obj Z_V ⟶ bV.1.left.obj),
      (∀ (T : Scheme.{u}) (u : T ⟶ U0),
        (∃ v : T ⟶ Z_V, v ≫ ιV = u) ↔
          V₁.W.objects.prop ⟨op T⟩ ((m0St.app ⟨op T⟩).toFunctor.obj ⟨⟨u⟩⟩)) ∧
      tZV.vcomp (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left =
        (ofPresheafHom (yoneda.map ιV) : StackInGroupoids.Hom (schemeStack Z_V)
          (schemeStack U0)).vcomp m0St ∧
      φ_ZV ≫ ιV_MV = yoneda.map ιV ≫ m0 ∧
      tZV.vcomp bV.2.1.left = ofPresheafHom φ_ZV ∧
      MorphismProperty.presheaf @Etale φ_ZV := by
  classical
  intro bV m0St
  let M_V := bV.1.left
  let π_V := bV.2.1.left
  let _ : V₁.W.objects.IsClosedUnderIsomorphisms := V₁.W.isClosedUnderIsomorphisms
  let _ : V₁.W.objects.IsClosedUnderMapObj := V₁.W.isClosedUnderMapObj
  obtain ⟨RV, hRV⟩ := IsClosedImmersion.exists_spaceRep (X := V₁.W.toStack)
    (Y := (StackOver.ofAlgSpace M).X) (i := V₁.W.objects.ι) V₁.W.isClosedImmersion U0 m0St
  let Z_V : Scheme.{u} := hRV.rep.pullback (𝟙 (yoneda.obj U0))
  let ιV : Z_V ⟶ U0 := hRV.rep.snd (𝟙 (yoneda.obj U0))
  have hιV_ci : AlgebraicGeometry.IsClosedImmersion ιV := hRV.property_snd (𝟙 (yoneda.obj U0))
  have hιV_mono : Mono ιV := inferInstance
  have hpbV : IsPullback (hRV.rep.fst (𝟙 (yoneda.obj U0))) (yoneda.map ιV)
      RV.toBase (𝟙 (yoneda.obj U0)) := hRV.rep.isPullback (𝟙 (yoneda.obj U0))
  let eZV : yoneda.obj Z_V ≅ RV.space :=
    hpbV.isoIsPullback RV.space (yoneda.obj U0) (IsPullback.id_horiz RV.toBase)
  have heZV : eZV.hom ≫ RV.toBase = yoneda.map ιV :=
    hpbV.isoIsPullback_hom_snd RV.space (yoneda.obj U0) (IsPullback.id_horiz RV.toBase)
  have hZV_mem : ∀ (T : Scheme.{u}) (u : T ⟶ U0),
      (∃ v : T ⟶ Z_V, v ≫ ιV = u) ↔
        V₁.W.objects.prop ⟨op T⟩ ((m0St.app ⟨op T⟩).toFunctor.obj ⟨⟨u⟩⟩) := by
    intro T u
    constructor
    · rintro ⟨v, rfl⟩
      let w : RV.space.obj (op T) := eZV.hom.app (op T) v
      have hw_base : RV.toBase.app (op T) w = v ≫ ιV := by
        have h := congrArg (fun α : yoneda.obj Z_V ⟶ yoneda.obj U0 => α.app (op T) v) heZV
        simpa [w] using h
      let c := RV.objOf w
      have hc_snd : c.snd = ULift.up (Discrete.mk (v ≫ ιV)) := by
        have htb := RV.toBase_app (op T) w
        exact (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U0) (op T)).injective
          (htb.symm.trans hw_base)
      have hiso : c.fst.obj ≅ (m0St.app ⟨op T⟩).toFunctor.obj ⟨⟨v ≫ ιV⟩⟩ :=
        c.iso ≪≫ eqToIso (congrArg (m0St.app ⟨op T⟩).toFunctor.obj hc_snd)
      have _ := V₁.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op T⟩
      exact ((V₁.W.objects.prop ⟨op T⟩).prop_iff_of_iso hiso).mp c.fst.property
    · intro hW
      let c : CategoryTheory.Limits.CategoricalPullback (V₁.W.objects.ι.app ⟨op T⟩).toFunctor
          (m0St.app ⟨op T⟩).toFunctor :=
        ⟨⟨(m0St.app ⟨op T⟩).toFunctor.obj ⟨⟨u⟩⟩, hW⟩, ULift.up (Discrete.mk u), Iso.refl _⟩
      let w : RV.space.obj (op T) := RV.pointOf c
      let v : T ⟶ Z_V := eZV.inv.app (op T) w
      refine ⟨v, ?_⟩
      have h1 : eZV.hom.app (op T) v = w := by
        change (eZV.inv ≫ eZV.hom).app (op T) w = w; rw [Iso.inv_hom_id]; rfl
      have h2 : RV.toBase.app (op T) w = u := by
        have htb := RV.toBase_app (op T) w
        obtain ⟨eIso⟩ := (RV.pointOf_eq_iff).mp (SpaceRep.pointOf_objOf RV w)
        exact htb.trans (hom_eq (yoneda.obj U0) eIso.hom.snd)
      have h3 := congrArg (fun α : yoneda.obj Z_V ⟶ yoneda.obj U0 => α.app (op T) v) heZV
      change (eZV.hom ≫ RV.toBase).app (op T) v = v ≫ ιV at h3
      rw [← h3]
      change RV.toBase.app (op T) (eZV.hom.app (op T) v) = u
      rw [h1, h2]
  have hm0_repEt : IsRepresentableWith (HoldsViaSome @Etale) m0St :=
    isRepresentableEtale_of_presheaf (Y := U0) (W := M.left) m0 hm0_et
  have hZV_red : AlgebraicGeometry.IsReduced Z_V := by
    obtain ⟨bZV, -, hbZV⟩ := IntegralSubstack.fullSubstack_pullback_atlas
      (Z := StackOver.ofAlgSpace M) V₁.W.objects V₁.W.isStack m0St ιV RV eZV.symm heZV
    have hbZV_et : IsRepresentableWith (HoldsViaSome @Etale) bZV :=
      hbZV (HoldsViaSome @Etale) hm0_repEt
    obtain ⟨UV, pV, hpVE, hpVS⟩ := V₁.etaleAtlas_exists
    have : AlgebraicGeometry.IsReduced UV := V₁.etaleAtlases_reduced UV pV hpVE hpVS
    obtain ⟨RS, πS, hπSE⟩ := hpVE.2.2 Z_V bZV
    obtain ⟨RS₂, hRS₂S⟩ := hpVS.2.2 Z_V bZV
    have hS_surj : HoldsViaSome @Surjective RS.toBase :=
      (representation_invariance (P := HoldsViaSome @Surjective) (Or.inr (Or.inl rfl))
        RS₂ RS).mp hRS₂S
    have hπSS : Surjective (yoneda.preimage (πS.a ≫ RS.toBase)) :=
      (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl))
        RS.isAlgebraicSpace RS.toBase).mp hS_surj πS
    obtain ⟨RS', hRS'⟩ := hbZV_et.2.2 UV pV
    have hRS'Smooth : HoldsViaSome @Smooth RS'.toBase := by
      obtain ⟨π', hπ'⟩ := hRS'; refine ⟨π', ?_⟩; have := hπ'; infer_instance
    obtain ⟨O', hspace, -⟩ :=
      atlas_pair_common_smooth_refinement_chart_projection_swapped_representation pV bZV RS
    have hO'Smooth : HoldsViaSome @Smooth O'.toBase :=
      (representation_invariance (Or.inl rfl) RS' O').mp hRS'Smooth
    let eO : RS.space ≅ O'.space := eqToIso hspace.symm
    let π' : EtalePresentation O'.space :=
      ⟨πS.U, πS.a ≫ eO.hom, πS.isEtaleAtlas.comp_iso eO⟩
    have hπ'Smooth : Smooth (yoneda.preimage (π'.a ≫ O'.toBase)) :=
      (holdsViaSome_iff_holdsViaEvery (Or.inl rfl)
        O'.isAlgebraicSpace O'.toBase).mp hO'Smooth π'
    have : Etale (yoneda.preimage (πS.a ≫ RS.toBase)) := hπSE
    have : Surjective (yoneda.preimage (πS.a ≫ RS.toBase)) := hπSS
    have : AlgebraicGeometry.IsReduced πS.U :=
      Stacks.AlgebraicGeometry.isReduced_of_smooth (yoneda.preimage (π'.a ≫ O'.toBase))
    exact Stacks.AlgebraicGeometry.isReduced_of_flat_of_surjective
      (yoneda.preimage (πS.a ≫ RS.toBase))
  let ιVSt : StackInGroupoids.Hom (schemeStack Z_V) (schemeStack U0) :=
    ofPresheafHom (yoneda.map ιV)
  have hliftZV : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack Z_V).toSchPseudofunctor.obj T),
      V₁.W.objects.prop T (((ιVSt.vcomp m0St).app T).toFunctor.obj w) := by
    rintro ⟨⟨T⟩⟩ ⟨⟨u⟩⟩
    exact (hZV_mem T (u ≫ ιV)).mp ⟨u, rfl⟩
  let tZV : StackInGroupoids.Hom (schemeStack Z_V) V₁.W.toStack :=
    V₁.W.lift (ιVSt.vcomp m0St) hliftZV
  obtain ⟨φ_ZV, hφ_ZV⟩ := (hMV_mem Z_V (yoneda.map ιV ≫ m0)).mpr
    ((hZV_mem Z_V ιV).mp ⟨𝟙 Z_V, Category.id_comp ιV⟩)
  have htZV_πV : tZV.vcomp π_V = ofPresheafHom φ_ZV := by
    have h1 : (tZV.vcomp π_V).vcomp (ofPresheafHom ιV_MV) =
        (ofPresheafHom φ_ZV).vcomp (ofPresheafHom ιV_MV) := by
      apply strongTrans_eq_of_pt
      intro T x
      have hL : pt M.left.obj (((tZV.vcomp π_V).vcomp (ofPresheafHom ιV_MV) |>.app ⟨op T⟩).toFunctor.obj x) =
          pt M.left.obj (((tZV.vcomp (π_V.vcomp (ofPresheafHom ιV_MV))).app ⟨op T⟩).toFunctor.obj x) := rfl
      rw [hL, hπV_eq]
      have hcomp := V₁.W.lift_comp_inclusion (ιVSt.vcomp m0St) hliftZV
      have h2 := congrArg (fun k => pt M.left.obj ((k.app ⟨op T⟩).toFunctor.obj x)) hcomp
      change pt M.left.obj (((tZV.vcomp V₁.W.objects.ι).app ⟨op T⟩).toFunctor.obj x) =
        pt M.left.obj ((((ofPresheafHom φ_ZV).vcomp (ofPresheafHom ιV_MV)).app ⟨op T⟩).toFunctor.obj x)
      rw [h2]
      have h3 : pt M.left.obj (((ιVSt.vcomp m0St).app ⟨op T⟩).toFunctor.obj x) =
          (yoneda.map ιV ≫ m0).app (op T) x.down.as := rfl
      have h4 : pt M.left.obj ((((ofPresheafHom φ_ZV).vcomp (ofPresheafHom ιV_MV)).app ⟨op T⟩).toFunctor.obj x) =
          (φ_ZV ≫ ιV_MV).app (op T) x.down.as := rfl
      rw [h3, h4, hφ_ZV]
    apply strongTrans_eq_of_pt
    intro T x
    have hpt := congrArg (fun k : StackInGroupoids.Hom (schemeStack Z_V) (ofAlgSpace M.left) =>
      pt M.left.obj ((k.app ⟨op T⟩).toFunctor.obj x)) h1
    change ιV_MV.app (op T) (pt M_V.obj (((tZV.vcomp π_V).app ⟨op T⟩).toFunctor.obj x)) =
      ιV_MV.app (op T) (φ_ZV.app (op T) x.down.as) at hpt
    have hmonoT : Function.Injective (ιV_MV.app (op T)) := by
      rw [← CategoryTheory.mono_iff_injective]
      have : Mono ιV_MV := hMono_MV
      infer_instance
    exact hmonoT hpt
  have hpb_ZV_MV : IsPullback φ_ZV (yoneda.map ιV) ιV_MV m0 := by
    refine IsPullback.of_isLimit' ⟨hφ_ZV⟩ ?_
    have hLiftV : ∀ (s : Limits.PullbackCone ιV_MV m0) (T : Scheme.{u}ᵒᵖ) (x : s.pt.obj T),
        ∃ v : T.unop ⟶ Z_V, v ≫ ιV = s.snd.app T x := fun s T x =>
      (hZV_mem T.unop (s.snd.app T x)).mpr
        ((hMV_mem T.unop (yonedaEquiv.symm (s.snd.app T x) ≫ m0)).mp
          ⟨yonedaEquiv.symm (s.fst.app T x), by
            apply yonedaEquiv.injective
            rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact congrArg (fun α : s.pt ⟶ M.left.obj => α.app T x) s.condition⟩)
    refine Limits.PullbackCone.IsLimit.mk _
      (fun s =>
        { app := fun T => TypeCat.ofHom fun x => Classical.choose (hLiftV s T x)
          naturality := fun {T T'} f => by
            ext x
            apply (cancel_mono ιV).mp
            have h1 := Classical.choose_spec (hLiftV s T x)
            have h2 := Classical.choose_spec (hLiftV s T' (s.pt.map f x))
            change Classical.choose (hLiftV s T' (s.pt.map f x)) ≫ ιV =
              (f.unop ≫ Classical.choose (hLiftV s T x)) ≫ ιV
            rw [h2, Category.assoc, h1]
            exact ConcreteCategory.congr_hom (s.snd.naturality f) x })
      (fun s => by
        apply (cancel_mono ιV_MV).mp
        rw [Category.assoc, hφ_ZV]
        ext T x
        have h1 := Classical.choose_spec (hLiftV s T x)
        have hc := congrArg (fun α : s.pt ⟶ M.left.obj => α.app T x) s.condition
        change m0.app T (Classical.choose (hLiftV s T x) ≫ ιV) = ιV_MV.app T (s.fst.app T x)
        rw [h1]; exact hc.symm)
      (fun s => by
        ext T x
        exact Classical.choose_spec (hLiftV s T x))
      (fun s m _ hm2 => by
        ext T x
        apply (cancel_mono ιV).mp
        have h1 := Classical.choose_spec (hLiftV s T x)
        have h2 := congrArg (fun α : s.pt ⟶ yoneda.obj U0 => α.app T x) hm2
        exact h2.trans h1.symm)
  have hφ_ZV_et : MorphismProperty.presheaf @Etale φ_ZV := by
    refine ⟨fun {T} t => ?_, fun {T} {P} t f₁ f₂ hpb => ?_⟩
    · let P := hm0_et.rep.pullback (t ≫ ιV_MV)
      let f₁ := hm0_et.rep.fst (t ≫ ιV_MV)
      let f₂ := hm0_et.rep.snd (t ≫ ιV_MV)
      have hpb_m0 : IsPullback f₁ (yoneda.map f₂) m0 (t ≫ ιV_MV) :=
        hm0_et.rep.isPullback (t ≫ ιV_MV)
      let k : yoneda.obj P ⟶ yoneda.obj Z_V :=
        hpb_ZV_MV.lift (yoneda.map f₂ ≫ t) f₁ (by rw [Category.assoc, ← hpb_m0.w])
      have hpb_φ : IsPullback k (yoneda.map f₂) φ_ZV t :=
        IsPullback.of_right (by simpa [k] using hpb_m0) (by simp [k]) hpb_ZV_MV.flip
      exact ⟨P, f₂, k, hpb_φ⟩
    · exact hm0_et.2 (t ≫ ιV_MV) (f₁ ≫ yoneda.map ιV) f₂ (hpb.paste_horiz hpb_ZV_MV.flip)
  exact ⟨Z_V, ιV, hιV_ci, hZV_red, tZV, φ_ZV, hZV_mem,
    V₁.W.lift_comp_inclusion (ιVSt.vcomp m0St) hliftZV, hφ_ZV, htZV_πV, hφ_ZV_et⟩

/-- Step 2b helper: construct the étale residue-field homomorphism `ψ : K(B_V) →+* κ` compatible
with `m0 : U0 ⟶ M`. -/
private theorem chart_residue_field_etale_psi
    {K : Type u} [Field K]
    (S : StackOver (Spec (CommRingCat.of K)))
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom S (StackOver.ofAlgSpace M))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (D : IntegralClosedSubstack S)
    (V₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (r : StackOver.Hom (D.W.toStackOver S) (V₁.W.toStackOver (StackOver.ofAlgSpace M)))
    (hmod₁ : Nonempty (((show D.W.toStack.toSchPseudofunctor ⟶
        V₁.W.toStack.toSchPseudofunctor from r.left) ≫
        (show V₁.W.toStack.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
          (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
      (show D.W.toStack.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (D.W.inclusionOver S).left) ≫
        (show S.X.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left)))
    (hdense₁ : @Dense (dmFiniteTypeProperStacks.points V₁.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V₁.W.toStack)
      {y | ∃ a : StackFieldPoint D.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V₁.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (ηD : StackPoints S.X)
    (hηD_gen : IsGenericPoint ηD (Set.range D.W.pointsMap))
    (U0 : Scheme.{u}) (u0 : U0)
    (hDomU0 : IsDomain (U0.presheaf.stalk u0))
    (hDVR_u0 : IsDiscreteValuationRing (U0.presheaf.stalk u0))
    (m0 : yoneda.obj U0 ⟶ M.left.obj)
    (hm0_et : MorphismProperty.presheaf @Etale m0)
    (hm0u0 : StackPoints.ofScheme (U := U0) (X := (StackOver.ofAlgSpace M).X)
      (HodgeAtoms.Stack.ofPresheafHom m0) u0 = stackPointsMap π.left ηD)
    (B_V : Scheme.{u}) [AlgebraicGeometry.IsIntegral B_V]
    (jB : yoneda.obj B_V ⟶ (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).1.left.obj)
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (ιV_MV : (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).1.left.obj ⟶ M.left.obj)
    (hMono_MV : Mono ιV_MV)
    (hπV_eq : (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).2.1.left.vcomp
      (ofPresheafHom ιV_MV) = (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)
    (hMV_mem : ∀ (T : Scheme.{u}) (z : yoneda.obj T ⟶ M.left.obj),
      (∃ w : yoneda.obj T ⟶ (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).1.left.obj,
        w ≫ ιV_MV = z) ↔
      V₁.W.objects.prop ⟨op T⟩
        (((ofPresheafHom z : StackInGroupoids.Hom (schemeStack T)
          (StackOver.ofAlgSpace M).X).app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)) :
    let R := U0.presheaf.stalk u0
    let κ := IsLocalRing.ResidueField R
    ∃ ψ : B_V.functionField →+* κ,
      Etale (Spec.map (CommRingCat.ofHom ψ)) ∧
      yoneda.map (Spec.map (CommRingCat.ofHom ψ) ≫ B_V.fromSpecStalk (genericPoint B_V)) ≫
        jB ≫ ιV_MV =
        yoneda.map (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫
          U0.fromSpecStalk u0) ≫ m0 := by
  classical
  intro R κ
  have : IsDomain (U0.presheaf.stalk u0) := hDomU0
  have : IsDiscreteValuationRing (U0.presheaf.stalk u0) := hDVR_u0
  let bV := selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁
  let M_V := bV.1.left
  let π_V := bV.2.1.left
  let K₁ := B_V.functionField
  let m0St : StackInGroupoids.Hom (schemeStack U0) (StackOver.ofAlgSpace M).X := ofPresheafHom m0
  have hm0_repEt : IsRepresentableWith (HoldsViaSome @Etale) m0St :=
    isRepresentableEtale_of_presheaf (Y := U0) (W := M.left) m0 hm0_et
  obtain ⟨Z_V, ιV, hιV_ci, hZV_red, tZV, φ_ZV, hZV_mem, htZV_comp, hφ_ZV, htZV_πV, hφ_ZV_et⟩ :=
    chart_residue_field_pullback_V1 M V₁ U0 m0 hm0_et ιV_MV hMono_MV hπV_eq hMV_mem
  let ιVSt : StackInGroupoids.Hom (schemeStack Z_V) (schemeStack U0) :=
    ofPresheafHom (yoneda.map ιV)
  let _ : V₁.W.objects.IsClosedUnderIsomorphisms := V₁.W.isClosedUnderIsomorphisms
  let _ : V₁.W.objects.IsClosedUnderMapObj := V₁.W.isClosedUnderMapObj
  have hIntB : AlgebraicGeometry.IsIntegral B_V := inferInstance
  -- `stackPointsMap π.left ηD` is a generic point of `Set.range V₁.W.pointsMap` (from `hdense₁`).
  have hηV₁_data : ∃ ξV : StackPoints V₁.W.toStack,
      @closure (dmFiniteTypeProperStacks.points V₁.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V₁.W.toStack) {ξV} = Set.univ ∧
      V₁.W.pointsMap ξV = stackPointsMap π.left ηD := by
    have hηD_cl : @closure (StackPoints S.X) (dmFiniteTypeProperStacks.pointsTopology S.X) {ηD} =
        Set.range D.W.pointsMap := hηD_gen
    have hηD_mem : ηD ∈ Set.range D.W.pointsMap := by
      rw [← hηD_cl]; exact subset_closure (Set.mem_singleton ηD)
    obtain ⟨ηD', hηD'⟩ := hηD_mem
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points D.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V₁.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points S.X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points
        (ClosedSubstack.toStackOver S D.W).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology _
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points
        (ClosedSubstack.toStackOver (StackOver.ofAlgSpace M) V₁.W).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology _
    let _ : TopologicalSpace (StackPoints D.W.toStack) := dmFiniteTypeProperStacks.pointsTopology _
    let _ : TopologicalSpace (StackPoints V₁.W.toStack) := dmFiniteTypeProperStacks.pointsTopology _
    let _ : TopologicalSpace (StackPoints S.X) := dmFiniteTypeProperStacks.pointsTopology _
    let _ : TopologicalSpace (StackPoints (StackOver.ofAlgSpace M).X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    have hηD'_gen : closure ({ηD'} : Set (dmFiniteTypeProperStacks.points D.W.toStack)) =
        Set.univ := by
      have hemb := ClosedSubstack.pointsMap_embedding D.W
      ext z
      simp only [Set.mem_univ, iff_true]
      rw [hemb.closure_eq_preimage_closure_image, Set.image_singleton, hηD']
      change z ∈ D.W.pointsMap ⁻¹' (@closure (StackPoints S.X)
        (dmFiniteTypeProperStacks.pointsTopology S.X) {ηD})
      rw [hηD_cl]
      exact ⟨z, rfl⟩
    let rHom : StackInGroupoids.Hom D.W.toStack V₁.W.toStack := r.left
    let πHom : StackInGroupoids.Hom S.X (StackOver.ofAlgSpace M).X := π.left
    obtain ⟨fr, hfr_cont, hfr_mk⟩ := stackPoints_map_continuous rHom
    have hfr_eq : ∀ z, fr z = stackPointsMap rHom z := fun z => by
      refine Quot.inductionOn z ?_
      rintro ⟨T, hT, x⟩
      exact (hfr_mk ⟨T, hT, x⟩).trans (stackPointsMap_mk rHom T hT x).symm
    refine ⟨stackPointsMap rHom ηD', ?_, ?_⟩
    · have hsub : {y : dmFiniteTypeProperStacks.points V₁.W.toStack |
          ∃ a : StackFieldPoint D.W.toStack.toSchPseudofunctor,
            y = Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩} ⊆
          closure ({stackPointsMap rHom ηD'} :
            Set (dmFiniteTypeProperStacks.points V₁.W.toStack)) := by
        rintro y ⟨a, rfl⟩
        have ha_mem : (Quot.mk _ a : dmFiniteTypeProperStacks.points D.W.toStack) ∈
            closure ({ηD'} : Set (dmFiniteTypeProperStacks.points D.W.toStack)) := by
          rw [hηD'_gen]; trivial
        have hsp : ηD' ⤳ (Quot.mk _ a : dmFiniteTypeProperStacks.points D.W.toStack) :=
          specializes_iff_mem_closure.mpr ha_mem
        have hsp' : fr ηD' ⤳ fr (Quot.mk _ a) := hsp.map hfr_cont
        have hfa : fr (Quot.mk _ a) =
            (Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
              dmFiniteTypeProperStacks.points V₁.W.toStack) := hfr_mk a
        rw [hfr_eq ηD', hfa] at hsp'
        exact specializes_iff_mem_closure.mp hsp'
      apply le_antisymm (Set.subset_univ _)
      calc Set.univ = closure {y : dmFiniteTypeProperStacks.points V₁.W.toStack |
              ∃ a : StackFieldPoint D.W.toStack.toSchPseudofunctor,
                y = Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩} :=
            hdense₁.closure_eq.symm
        _ ⊆ closure (closure ({stackPointsMap rHom ηD'} :
            Set (dmFiniteTypeProperStacks.points V₁.W.toStack))) := closure_mono hsub
        _ = closure ({stackPointsMap rHom ηD'} :
            Set (dmFiniteTypeProperStacks.points V₁.W.toStack)) := closure_closure
    · obtain ⟨μ₁⟩ := hmod₁
      obtain ⟨a, ha⟩ := StackPoints.exists_rep ηD'
      rw [← hηD', ← ha]
      have hmkA : StackPoints.mk a = (Quot.mk _ a : StackPoints D.W.toStack) :=
        StackPoints.mk_eq_quot_mk a
      rw [hmkA]
      have h1 : stackPointsMap rHom (Quot.mk _ a : StackPoints D.W.toStack) =
          (Quot.mk _ ⟨a.S, a.isSpecOfField, (rHom.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
            StackPoints V₁.W.toStack) :=
        stackPointsMap_mk rHom a.S a.isSpecOfField a.x
      have h2 : D.W.pointsMap (Quot.mk _ a : StackPoints D.W.toStack) =
          (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩ : StackPoints S.X) := rfl
      have h3 : stackPointsMap πHom (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩ : StackPoints S.X) =
          (Quot.mk _ ⟨a.S, a.isSpecOfField, (πHom.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩ :
            StackPoints (StackOver.ofAlgSpace M).X) :=
        stackPointsMap_mk πHom a.S a.isSpecOfField a.x.obj
      change V₁.W.pointsMap (stackPointsMap rHom (Quot.mk _ a : StackPoints D.W.toStack)) =
        stackPointsMap πHom (D.W.pointsMap (Quot.mk _ a : StackPoints D.W.toStack))
      rw [h1, h2, h3]
      refine Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso ((StackOver.ofAlgSpace M).X.toSchPseudofunctor.mapId _)).app _ ≪≫
        (@asIso _ _ _ _ ((μ₁.hom.as.app ⟨op a.S⟩).toNatTrans.app a.x)
          ((StackOver.ofAlgSpace M).X.isGroupoid a.S |>.all_isIso _)) ≪≫
        (Cat.Hom.toNatIso ((StackOver.ofAlgSpace M).X.toSchPseudofunctor.mapId _)).symm.app _
  obtain ⟨ξV, hξV_gen, hξV_pt⟩ := hηV₁_data
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M).toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M).X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V₁.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  have hηV₁_gen : IsGenericPoint (stackPointsMap π.left ηD) (Set.range V₁.W.pointsMap) := by
    have hcont : Continuous V₁.W.pointsMap := (ClosedSubstack.pointsMap_embedding V₁.W).continuous
    have hclosed : IsClosed (Set.range V₁.W.pointsMap) := ClosedSubstack.pointsMap_isClosed_range V₁.W
    rw [← hξV_pt]
    show closure ({V₁.W.pointsMap ξV} :
      Set (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M).X)) = Set.range V₁.W.pointsMap
    apply le_antisymm
    · exact closure_minimal (Set.singleton_subset_iff.mpr ⟨_, rfl⟩) hclosed
    · rintro _ ⟨z, rfl⟩
      have hpre : IsClosed (V₁.W.pointsMap ⁻¹'
          closure ({V₁.W.pointsMap ξV} :
            Set (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M).X))) :=
        isClosed_closure.preimage hcont
      have hsub : closure ({ξV} : Set (dmFiniteTypeProperStacks.points V₁.W.toStack)) ⊆
          V₁.W.pointsMap ⁻¹' closure ({V₁.W.pointsMap ξV} :
            Set (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M).X)) :=
        closure_minimal (Set.singleton_subset_iff.mpr
          (Set.mem_preimage.mpr (subset_closure (Set.mem_singleton _)))) hpre
      exact hsub (by rw [hξV_gen]; trivial)
  -- Lift `u0 : U0` to `u0' : Z_V` and prove `ker (ιV.stalkMap u0') = maximalIdeal R`.
  obtain ⟨u0', hu0'⟩ : ∃ u0' : Z_V, ιV u0' = u0 := by
    obtain ⟨bV', hbV'⟩ := StackPoints.exists_rep ξV
    let aU : StackFieldPoint (StackOver.ofAlgSpace M).X.toSchPseudofunctor :=
      ⟨Spec (U0.residueField u0), ⟨U0.residueField u0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (m0St.app ⟨op (Spec (U0.residueField u0))⟩).toFunctor.obj
          ⟨⟨U0.fromSpecResidueField u0⟩⟩⟩
    let bU : StackFieldPoint (StackOver.ofAlgSpace M).X.toSchPseudofunctor :=
      ⟨bV'.S, bV'.isSpecOfField, ((V₁.W.objects.ι.app ⟨op bV'.S⟩).toFunctor.obj bV'.x)⟩
    have hmk_eq : StackPoints.mk aU = StackPoints.mk bU := by
      have h1 : StackPoints.mk aU = StackPoints.ofScheme m0St u0 := by
        rw [StackPoints.mk_eq_quot_mk, StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
        refine Quot.sound ⟨Spec (U0.residueField u0),
          ⟨U0.residueField u0, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        have hcid : ((schemeStack U0).toSchPseudofunctor.map
            (U0.fromSpecResidueField u0).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U0 ⟶ U0)) from ⟨⟨𝟙 U0⟩⟩) =
            ⟨⟨U0.fromSpecResidueField u0⟩⟩ := by
          change (⟨⟨U0.fromSpecResidueField u0 ≫ 𝟙 U0⟩⟩ :
            ULift.{u + 1} (Discrete (Spec (U0.residueField u0) ⟶ U0))) = _
          rw [Category.comp_id]
        exact (Cat.Hom.toNatIso ((StackOver.ofAlgSpace M).X.toSchPseudofunctor.mapId _)).app _ ≪≫
          eqToIso (congrArg (m0St.app ⟨op (Spec (U0.residueField u0))⟩).toFunctor.obj hcid.symm) ≪≫
          (Cat.Hom.toNatIso (m0St.naturality (U0.fromSpecResidueField u0).op.toLoc)).app _ ≪≫
          (Cat.Hom.toNatIso ((StackOver.ofAlgSpace M).X.toSchPseudofunctor.mapId _)).symm.app _
      have h2 : StackPoints.mk bU = V₁.W.pointsMap ξV := by
        rw [← hbV', StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk]; rfl
      rw [h1, h2, hξV_pt, hm0u0]
    obtain ⟨L, hL, iL, jL, ⟨eL⟩⟩ := StackPoints.rel_iff.mp
      (StackPoints.eqvGen_rel_iff.mp (StackPoints.mk_eq_mk.mp hmk_eq))
    have hW_b : V₁.W.objects.prop ⟨op L⟩
        (((StackOver.ofAlgSpace M).X.toSchPseudofunctor.map jL.op.toLoc).toFunctor.obj bU.x) :=
      ((V₁.W.toStack.toSchPseudofunctor.map jL.op.toLoc).toFunctor.obj bV'.x).property
    have hW_a : V₁.W.objects.prop ⟨op L⟩
        (((StackOver.ofAlgSpace M).X.toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj aU.x) := by
      have _ := V₁.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op L⟩
      exact ((V₁.W.objects.prop ⟨op L⟩).prop_iff_of_iso eL.symm).mp hW_b
    have hnat_iL : ((StackOver.ofAlgSpace M).X.toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj aU.x ≅
        (m0St.app ⟨op L⟩).toFunctor.obj ⟨⟨iL ≫ U0.fromSpecResidueField u0⟩⟩ :=
      ((Cat.Hom.toNatIso (m0St.naturality iL.op.toLoc)).symm.app
        (show ULift.{u + 1} (Discrete (Spec (U0.residueField u0) ⟶ U0)) from
          ⟨⟨U0.fromSpecResidueField u0⟩⟩))
    have hW_m0 : V₁.W.objects.prop ⟨op L⟩
        ((m0St.app ⟨op L⟩).toFunctor.obj ⟨⟨iL ≫ U0.fromSpecResidueField u0⟩⟩) := by
      have _ := V₁.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op L⟩
      exact ((V₁.W.objects.prop ⟨op L⟩).prop_iff_of_iso hnat_iL).mp hW_a
    obtain ⟨vL, hvL⟩ := (hZV_mem L (iL ≫ U0.fromSpecResidueField u0)).mpr hW_m0
    obtain ⟨kL, hkL, ⟨eSpecL⟩⟩ := hL
    let _ : Field kL := hkL.toField
    let ℓ : L := eSpecL.inv (IsLocalRing.closedPoint kL)
    refine ⟨vL ℓ, ?_⟩
    have h1 := congrArg (fun f : L ⟶ U0 => f ℓ) hvL
    change ιV (vL ℓ) = (U0.fromSpecResidueField u0) (iL ℓ) at h1
    rw [h1]
    exact Scheme.fromSpecResidueField_apply u0 (iL ℓ)
  have hKer_ιV : RingHom.ker (ιV.stalkMap u0').hom = IsLocalRing.maximalIdeal (U0.presheaf.stalk (ιV u0')) := by
    obtain ⟨hDom_ιV, hDVR_ιV⟩ : ∃ (_ : IsDomain (U0.presheaf.stalk (ιV u0'))),
        IsDiscreteValuationRing (U0.presheaf.stalk (ιV u0')) := by
      generalize ιV u0' = u at hu0'; subst hu0'; exact ⟨hDomU0, hDVR_u0⟩
    have : IsDomain (U0.presheaf.stalk (ιV u0')) := hDom_ιV
    have : IsDiscreteValuationRing (U0.presheaf.stalk (ιV u0')) := hDVR_ιV
    have : IsReduced (Z_V.presheaf.stalk u0') := inferInstance
    have hsurj : Function.Surjective (ιV.stalkMap u0').hom := ιV.stalkMap_surjective u0'
    have hneTop : RingHom.ker (ιV.stalkMap u0').hom ≠ ⊤ := by
      intro htop
      have h1 : (1 : U0.presheaf.stalk (ιV u0')) ∈ RingHom.ker (ιV.stalkMap u0').hom :=
        htop ▸ Submodule.mem_top
      rw [RingHom.mem_ker, map_one] at h1; exact one_ne_zero h1
    have hrad : (RingHom.ker (ιV.stalkMap u0').hom).IsRadical := by
      intro a ⟨n, hn⟩
      rw [RingHom.mem_ker, map_pow] at hn
      rw [RingHom.mem_ker]
      exact IsReduced.eq_zero _ ⟨n, hn⟩
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (U0.presheaf.stalk (ιV u0'))
    by_cases hbot : RingHom.ker (ιV.stalkMap u0').hom = ⊥
    · exfalso
      have hinj : Function.Injective (ιV.stalkMap u0').hom :=
        (RingHom.injective_iff_ker_eq_bot _).mpr hbot
      let eSt : U0.presheaf.stalk (ιV u0') ≃+* Z_V.presheaf.stalk u0' :=
        RingEquiv.ofBijective (ιV.stalkMap u0').hom ⟨hinj, hsurj⟩
      have : IsDomain (Z_V.presheaf.stalk u0') :=
        Function.Injective.isDomain eSt.symm.toRingHom eSt.symm.injective
      let ξ : Spec (Z_V.presheaf.stalk u0') := genericPoint (Spec (Z_V.presheaf.stalk u0'))
      have hξ_bot : ξ.asIdeal = ⊥ := by
        have hsp : ξ ⤳ (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Z_V.presheaf.stalk u0')) :=
          (genericPoint_spec (Spec (Z_V.presheaf.stalk u0'))).specializes (Set.mem_univ _)
        exact le_bot_iff.mp ((PrimeSpectrum.le_iff_specializes _ _).mpr hsp)
      let z1 : Z_V := Z_V.fromSpecStalk u0' ξ
      let u1 : U0 := ιV z1
      have hu1_eq : u1 = U0.fromSpecStalk (ιV u0') ((Spec.map (ιV.stalkMap u0')) ξ) := by
        have h := congrArg (fun f : Spec (Z_V.presheaf.stalk u0') ⟶ U0 => f ξ)
          (Scheme.SpecMap_stalkMap_fromSpecStalk (f := ιV) (x := u0'))
        exact h.symm
      have hηU_bot : ((Spec.map (ιV.stalkMap u0')) ξ).asIdeal = ⊥ := by
        rw [Spec.map_apply]
        change Ideal.comap (ιV.stalkMap u0').hom ξ.asIdeal = ⊥
        rw [hξ_bot]; ext a; rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.mem_bot]
        exact map_eq_zero_iff _ hinj
      have hcohu1_0 : @Order.coheight U0 (specializationPreorder U0) u1 = 0 := by
        let q0U : PrimeSpectrum (U0.presheaf.stalk (ιV u0')) := (Spec.map (ιV.stalkMap u0')) ξ
        have : q0U.asIdeal.IsPrime := q0U.isPrime
        have : IsIso ((U0.fromSpecStalk (ιV u0')).stalkMap q0U) :=
          AlgebraicGeometry.Scheme.isIso_stalkMap_fromSpecStalk U0 (ιV u0') q0U
        let e1 : U0.presheaf.stalk (U0.fromSpecStalk (ιV u0') q0U) ≃+*
            Localization.AtPrime q0U.asIdeal :=
          (asIso ((U0.fromSpecStalk (ιV u0')).stalkMap q0U) ≪≫
            Spec.stalkIso (U0.presheaf.stalk (ιV u0')) q0U).commRingCatIsoToRingEquiv
        have hfieldLoc : IsField (Localization.AtPrime q0U.asIdeal) := by
          refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
          induction a using Localization.induction_on with
          | H r =>
            have hr0 : r.1 ≠ 0 := fun h0 => ha (by rw [h0, Localization.mk_zero])
            have hrMem : r.1 ∈ q0U.asIdeal.primeCompl := fun h => hr0 (Ideal.mem_bot.mp (hηU_bot ▸ h))
            refine ⟨Localization.mk r.2.1 ⟨r.1, hrMem⟩, ?_⟩
            rw [Localization.mk_mul, mul_comm r.1 r.2.1]
            exact Localization.mk_self ⟨r.2.1 * r.1, mul_mem r.2.2 hrMem⟩
        have hfieldSt : IsField (U0.presheaf.stalk u1) := by
          rw [hu1_eq]
          refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
          obtain ⟨b, hb⟩ := hfieldLoc.mul_inv_cancel
            (fun h => ha (e1.injective (h.trans (map_zero e1).symm)))
          exact ⟨e1.symm b, e1.injective (by rw [map_mul, e1.apply_symm_apply, hb, map_one])⟩
        have hdim0 : ringKrullDim (U0.presheaf.stalk u1) = 0 :=
          ringKrullDim_eq_zero_of_isField hfieldSt
        have h2 := AlgebraicGeometry.ringKrullDim_stalk_eq_coheight (X := U0) u1
        rw [hdim0] at h2
        exact WithBot.coe_eq_coe.mp (show ((Order.coheight u1 : ℕ∞) : WithBot ℕ∞) =
          ((0 : ℕ∞) : WithBot ℕ∞) by rw [← h2]; rfl)
      have hu1_spec : u1 ⤳ ιV u0' := by
        rw [hu1_eq]; exact Stacks.Chow.specializes_fromSpecStalk (ιV u0') _
      let _ : TopologicalSpace (StackPoints (StackOver.ofAlgSpace M).X) :=
        dmFiniteTypeProperStacks.pointsTopology _
      have hcont : Continuous (StackPoints.ofScheme m0St) := by
        rw [continuous_def]
        intro U hU
        exact (StackPoints.isOpen_iff_ofScheme.mp hU) U0 m0St
      let πHom' : StackInGroupoids.Hom S.X (StackOver.ofAlgSpace M).X := π.left
      have hm0u0' : StackPoints.ofScheme m0St u0 = stackPointsMap πHom' ηD := hm0u0
      have hsp1 : StackPoints.ofScheme m0St u1 ⤳ stackPointsMap πHom' ηD := by
        have h1 : StackPoints.ofScheme m0St (ιV u0') = stackPointsMap πHom' ηD := by
          rw [hu0']; exact hm0u0'
        rw [← h1]
        exact hu1_spec.map hcont
      have hu1_in_V1 : StackPoints.ofScheme m0St u1 ∈ Set.range V₁.W.pointsMap := by
        refine ⟨StackPoints.ofScheme tZV z1, ?_⟩
        rw [ClosedSubstack.pointsMap_ofScheme (StackOver.ofAlgSpace M) V₁.W Z_V tZV z1]
        have hcomp : tZV.vcomp (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left =
            ιVSt.vcomp m0St := htZV_comp
        rw [hcomp]
        exact StackPoints.ofScheme_precomp m0St ιV z1
      have hsp2 : stackPointsMap πHom' ηD ⤳ StackPoints.ofScheme m0St u1 :=
        hηV₁_gen.specializes hu1_in_V1
      have hpt_eq : StackPoints.ofScheme m0St u1 = stackPointsMap πHom' ηD :=
        rationalCycleBasisT0 (StackOver.ofAlgSpace M) hM _ _
          (inseparable_iff_closure_eq.mp (inseparable_iff_specializes_and.mpr ⟨hsp1, hsp2⟩))
      have hcoh_u0 : @Order.coheight U0 (specializationPreorder U0) u0 = 1 := by
        have hdim1 : ringKrullDim (U0.presheaf.stalk u0) = 1 :=
          IsDiscreteValuationRing.ringKrullDim_eq_one R
        have h2 := AlgebraicGeometry.ringKrullDim_stalk_eq_coheight (X := U0) u0
        rw [hdim1] at h2
        exact WithBot.coe_eq_coe.mp (show ((Order.coheight u0 : ℕ∞) : WithBot ℕ∞) =
          ((1 : ℕ∞) : WithBot ℕ∞) by rw [← h2]; rfl)
      have hcohu1_1 : @Order.coheight U0 (specializationPreorder U0) u1 = 1 := by
        have h1 := etaleChart_coheight (StackOver.ofAlgSpace M) hM m0St hm0_repEt u1
        have h2 := etaleChart_coheight (StackOver.ofAlgSpace M) hM m0St hm0_repEt u0
        rw [h1, hpt_eq, ← hm0u0', ← h2, hcoh_u0]
      rw [hcohu1_0] at hcohu1_1; norm_num at hcohu1_1
    · obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hbot hϖ
      have hn0 : n ≠ 0 := by
        rintro rfl; rw [pow_zero, Ideal.span_singleton_one] at hn; exact hneTop hn
      have hϖ_mem : ϖ ∈ RingHom.ker (ιV.stalkMap u0').hom :=
        hrad ⟨n, by rw [hn]; exact Ideal.subset_span rfl⟩
      have hle : IsLocalRing.maximalIdeal (U0.presheaf.stalk (ιV u0')) ≤
          RingHom.ker (ιV.stalkMap u0').hom := by
        rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem]; exact hϖ_mem
      exact ((IsLocalRing.maximalIdeal.isMaximal _).eq_of_le hneTop hle).symm
  -- Build the étale open restriction `f_UB : U_V ⟶ B_V` and lift `u0'` via `genericChart_coarse_factorisation`.
  let U_V : Scheme.{u} := hjB_open.rep.pullback φ_ZV
  let ι_UV : U_V ⟶ Z_V := hjB_open.rep.snd φ_ZV
  let f_UB : U_V ⟶ B_V := yoneda.preimage (hjB_open.rep.fst φ_ZV)
  have hι_UV_open : IsOpenImmersion ι_UV := hjB_open.property_snd φ_ZV
  have hpb_UV : IsPullback (yoneda.map f_UB) (yoneda.map ι_UV) jB φ_ZV := by
    have h := hjB_open.rep.isPullback φ_ZV
    rwa [← yoneda.map_preimage (hjB_open.rep.fst φ_ZV)] at h
  have hf_UB_et : Etale f_UB := hφ_ZV_et.2 jB (yoneda.map ι_UV) f_UB hpb_UV.flip
  let rZV : StackInGroupoids.Hom (schemeStack (Spec (Z_V.residueField u0'))) V₁.W.toStack :=
    (HodgeAtoms.schemeStackMap (Z_V.fromSpecResidueField u0')).vcomp tZV
  let xZ : Spec (Z_V.residueField u0') := IsLocalRing.closedPoint (Z_V.residueField u0')
  have hrZV_gen : @closure (dmFiniteTypeProperStacks.points V₁.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V₁.W.toStack)
      {StackPoints.ofScheme rZV xZ} = Set.univ := by
    have hpt : StackPoints.ofScheme rZV xZ = ξV := by
      apply ClosedSubstack.pointsMap_injective V₁.W
      rw [hξV_pt, ← hm0u0, ← hu0']
      have h1 : StackPoints.ofScheme rZV xZ = StackPoints.ofScheme tZV u0' := by
        have hdef : rZV = (Pseudofunctor.ofPresheafMap (yoneda.map (Z_V.fromSpecResidueField u0'))).vcomp tZV := by
          dsimp [rZV]; rw [HodgeAtoms.schemeStackMap_def]; rfl
        rw [hdef, StackPoints.ofScheme_precomp]
        exact congrArg (StackPoints.ofScheme tZV) (Scheme.fromSpecResidueField_apply u0' xZ)
      rw [h1, ClosedSubstack.pointsMap_ofScheme (StackOver.ofAlgSpace M) V₁.W Z_V tZV u0']
      have hcomp : tZV.vcomp (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left =
          ιVSt.vcomp m0St := htZV_comp
      rw [hcomp]
      exact StackPoints.ofScheme_precomp m0St ιV u0'
    rw [hpt]; exact hξV_gen
  obtain ⟨φ_B, hφ_B_pt, hφ_B_mod⟩ :=
    genericChart_coarse_factorisation V₁ B_V jB hjB_open hjB_dense hIntB
      (Z_V.residueField u0') rZV hrZV_gen
  have hφ_B_eq : yoneda.map φ_B ≫ jB = yoneda.map (Z_V.fromSpecResidueField u0') ≫ φ_ZV := by
    have h1 := strongTrans_eq_of_modification_ofAlgSpace hφ_B_mod
    have h2 : rZV.vcomp π_V = ofPresheafHom (yoneda.map (Z_V.fromSpecResidueField u0') ≫ φ_ZV) := by
      apply strongTrans_eq_of_pt
      intro T x
      have hdef : rZV = (Pseudofunctor.ofPresheafMap (yoneda.map (Z_V.fromSpecResidueField u0'))).vcomp tZV := by
        dsimp [rZV]; rw [HodgeAtoms.schemeStackMap_def]; rfl
      have hA : pt M_V.obj (((rZV.vcomp π_V).app ⟨op T⟩).toFunctor.obj x) =
          pt M_V.obj (((tZV.vcomp π_V).app ⟨op T⟩).toFunctor.obj
            ⟨⟨x.down.as ≫ Z_V.fromSpecResidueField u0'⟩⟩) := by
        rw [hdef]; rfl
      change pt M_V.obj (((rZV.vcomp π_V).app ⟨op T⟩).toFunctor.obj x) = _
      rw [hA, htZV_πV]
      rfl
    have h3 : ofPresheafHom (yoneda.map φ_B ≫ jB) =
        ofPresheafHom (yoneda.map (Z_V.fromSpecResidueField u0') ≫ φ_ZV) := h1.symm.trans h2
    ext T t
    cases T with | op T =>
    exact congrArg (fun k : StackInGroupoids.Hom (schemeStack (Spec (Z_V.residueField u0')))
        (ofAlgSpace M_V) => pt M_V.obj ((k.app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩)) h3
  let u_lift : Spec (Z_V.residueField u0') ⟶ U_V :=
    yoneda.preimage (hpb_UV.lift (yoneda.map φ_B) (yoneda.map (Z_V.fromSpecResidueField u0')) hφ_B_eq)
  have hu_lift_ι : u_lift ≫ ι_UV = Z_V.fromSpecResidueField u0' := by
    apply yoneda.map_injective
    rw [Functor.map_comp, yoneda.map_preimage, hpb_UV.lift_snd]
  have hu_lift_f : u_lift ≫ f_UB = φ_B := by
    apply yoneda.map_injective
    rw [Functor.map_comp, yoneda.map_preimage, hpb_UV.lift_fst]
  let u0'' : U_V := u_lift xZ
  have hu0''_ι : ι_UV u0'' = u0' := by
    change (u_lift ≫ ι_UV) xZ = u0'
    rw [hu_lift_ι]
    exact Scheme.fromSpecResidueField_apply u0' xZ
  have hu0''_f : f_UB u0'' = genericPoint B_V := by
    change (u_lift ≫ f_UB) xZ = genericPoint B_V
    rw [hu_lift_f, hφ_B_pt]
  -- Assemble the étale ring hom `ψ : K₁ →+* κ`.
  have hιV_res_iso : IsIso (ιV.residueFieldMap u0') := by
    rw [ConcreteCategory.isIso_iff_bijective]
    have hsurj : Function.Surjective (ιV.residueFieldMap u0').hom := by
      intro y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, rfl⟩ := ιV.stalkMap_surjective u0' b
      refine ⟨IsLocalRing.residue _ a, ?_⟩
      exact IsLocalRing.ResidueField.map_residue (ιV.stalkMap u0').hom a
    exact ⟨RingHom.injective (ιV.residueFieldMap u0').hom, hsurj⟩
  have hιUV_res_iso : IsIso (ι_UV.residueFieldMap u0'') := by
    have : IsIso (ι_UV.stalkMap u0'') := inferInstance
    rw [ConcreteCategory.isIso_iff_bijective]
    have hsurj : Function.Surjective (ι_UV.residueFieldMap u0'').hom := by
      intro y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective (ι_UV.stalkMap u0'')).mp this).2 b
      refine ⟨IsLocalRing.residue _ a, ?_⟩
      exact IsLocalRing.ResidueField.map_residue (ι_UV.stalkMap u0'').hom a
    exact ⟨RingHom.injective (ι_UV.residueFieldMap u0'').hom, hsurj⟩
  have hBV_res_iso : IsIso (B_V.residue (genericPoint B_V)) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨RingHom.injective (B_V.residue (genericPoint B_V)).hom, Ideal.Quotient.mk_surjective⟩
  let e_U0_res : U0.residueField (ιV u0') ≅ U0.residueField u0 := U0.residueFieldCongr hu0'
  let e_ZV_res : Z_V.residueField (ι_UV u0'') ≅ Z_V.residueField u0' := Z_V.residueFieldCongr hu0''_ι
  let e_BV_res : B_V.residueField (genericPoint B_V) ≅ B_V.residueField (f_UB u0'') :=
    B_V.residueFieldCongr hu0''_f.symm
  let ψHom : K₁ ⟶ U0.residueField u0 :=
    B_V.residue (genericPoint B_V) ≫
      e_BV_res.hom ≫
      f_UB.residueFieldMap u0'' ≫
      (asIso (ι_UV.residueFieldMap u0'')).inv ≫
      e_ZV_res.hom ≫
      (asIso (ιV.residueFieldMap u0')).inv ≫
      e_U0_res.hom
  let ψ : K₁ →+* κ := ψHom.hom
  let _ : Algebra K₁ κ := ψ.toAlgebra
  have hψ_et : Etale (Spec.map (CommRingCat.ofHom ψ)) := by
    change Etale (Spec.map ψHom)
    dsimp [ψHom]
    simp only [Spec.map_comp]
    have h1 : Etale (Spec.map (f_UB.residueFieldMap u0'')) :=
      Stacks.AlgebraicGeometry.etale_specMap_residueFieldMap f_UB u0''
    infer_instance
  have hψ_compat :
      yoneda.map (Spec.map (CommRingCat.ofHom ψ) ≫ B_V.fromSpecStalk (genericPoint B_V)) ≫
        jB ≫ ιV_MV =
      yoneda.map (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫
        U0.fromSpecStalk u0) ≫ m0 := by
    have hspec_eq : Spec.map (CommRingCat.ofHom ψ) ≫ B_V.fromSpecStalk (genericPoint B_V) =
        Spec.map e_U0_res.hom ≫ Spec.map (asIso (ιV.residueFieldMap u0')).inv ≫
          Spec.map e_ZV_res.hom ≫ Spec.map (asIso (ι_UV.residueFieldMap u0'')).inv ≫
          U_V.fromSpecResidueField u0'' ≫ f_UB := by
      change Spec.map ψHom ≫ B_V.fromSpecStalk (genericPoint B_V) = _
      dsimp [ψHom]
      simp only [Spec.map_comp, Category.assoc]
      have hBV : Spec.map (B_V.residue (genericPoint B_V)) ≫ B_V.fromSpecStalk (genericPoint B_V) =
          B_V.fromSpecResidueField (genericPoint B_V) := rfl
      rw [hBV]
      have hcongrB : Spec.map e_BV_res.hom ≫ B_V.fromSpecResidueField (genericPoint B_V) =
          B_V.fromSpecResidueField (f_UB u0'') :=
        Scheme.residueFieldCongr_fromSpecResidueField hu0''_f.symm
      rw [hcongrB, f_UB.SpecMap_residueFieldMap_fromSpecResidueField u0'']
    have hspec_U0 : Spec.map e_U0_res.hom ≫ Spec.map (asIso (ιV.residueFieldMap u0')).inv ≫
          Spec.map e_ZV_res.hom ≫ Spec.map (asIso (ι_UV.residueFieldMap u0'')).inv ≫
          U_V.fromSpecResidueField u0'' ≫ ι_UV ≫ ιV =
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ U0.fromSpecStalk u0 := by
      have hstep1 : Spec.map (asIso (ι_UV.residueFieldMap u0'')).inv ≫
            U_V.fromSpecResidueField u0'' ≫ ι_UV =
          Z_V.fromSpecResidueField (ι_UV u0'') := by
        rw [← ι_UV.SpecMap_residueFieldMap_fromSpecResidueField u0'', ← Category.assoc,
          ← Spec.map_comp,
          show ι_UV.residueFieldMap u0'' ≫ (asIso (ι_UV.residueFieldMap u0'')).inv = 𝟙 _ from
            IsIso.hom_inv_id _,
          Spec.map_id, Category.id_comp]
      have hstep2 : Spec.map e_ZV_res.hom ≫ Z_V.fromSpecResidueField (ι_UV u0'') =
          Z_V.fromSpecResidueField u0' :=
        Scheme.residueFieldCongr_fromSpecResidueField hu0''_ι
      have hstep3 : Spec.map (asIso (ιV.residueFieldMap u0')).inv ≫
            Z_V.fromSpecResidueField u0' ≫ ιV =
          U0.fromSpecResidueField (ιV u0') := by
        rw [← ιV.SpecMap_residueFieldMap_fromSpecResidueField u0', ← Category.assoc,
          ← Spec.map_comp,
          show ιV.residueFieldMap u0' ≫ (asIso (ιV.residueFieldMap u0')).inv = 𝟙 _ from
            IsIso.hom_inv_id _,
          Spec.map_id, Category.id_comp]
      have hstep4 : Spec.map e_U0_res.hom ≫ U0.fromSpecResidueField (ιV u0') =
          U0.fromSpecResidueField u0 :=
        Scheme.residueFieldCongr_fromSpecResidueField hu0'
      change Spec.map e_U0_res.hom ≫ Spec.map (asIso (ιV.residueFieldMap u0')).inv ≫
          Spec.map e_ZV_res.hom ≫ Spec.map (asIso (ι_UV.residueFieldMap u0'')).inv ≫
          U_V.fromSpecResidueField u0'' ≫ ι_UV ≫ ιV =
        U0.fromSpecResidueField u0
      calc Spec.map e_U0_res.hom ≫ Spec.map (asIso (ιV.residueFieldMap u0')).inv ≫
            Spec.map e_ZV_res.hom ≫ Spec.map (asIso (ι_UV.residueFieldMap u0'')).inv ≫
            U_V.fromSpecResidueField u0'' ≫ ι_UV ≫ ιV
          = Spec.map e_U0_res.hom ≫ Spec.map (asIso (ιV.residueFieldMap u0')).inv ≫
              Spec.map e_ZV_res.hom ≫
              (Spec.map (asIso (ι_UV.residueFieldMap u0'')).inv ≫
                U_V.fromSpecResidueField u0'' ≫ ι_UV) ≫ ιV := by
            simp only [Category.assoc]
        _ = Spec.map e_U0_res.hom ≫ Spec.map (asIso (ιV.residueFieldMap u0')).inv ≫
              (Spec.map e_ZV_res.hom ≫ Z_V.fromSpecResidueField (ι_UV u0'')) ≫ ιV := by
            rw [hstep1]; simp only [Category.assoc]
        _ = Spec.map e_U0_res.hom ≫
              (Spec.map (asIso (ιV.residueFieldMap u0')).inv ≫
                Z_V.fromSpecResidueField u0' ≫ ιV) := by
            rw [hstep2]
        _ = Spec.map e_U0_res.hom ≫ U0.fromSpecResidueField (ιV u0') := by rw [hstep3]
        _ = U0.fromSpecResidueField u0 := hstep4
    let u_chain : Spec (CommRingCat.of κ) ⟶ U_V :=
      Spec.map e_U0_res.hom ≫ Spec.map (asIso (ιV.residueFieldMap u0')).inv ≫
        Spec.map e_ZV_res.hom ≫ Spec.map (asIso (ι_UV.residueFieldMap u0'')).inv ≫
        U_V.fromSpecResidueField u0''
    have hspec_eq' : Spec.map (CommRingCat.ofHom ψ) ≫ B_V.fromSpecStalk (genericPoint B_V) =
        u_chain ≫ f_UB := by
      dsimp only [u_chain]
      simp only [Category.assoc]
      exact hspec_eq
    have hspec_U0' : u_chain ≫ ι_UV ≫ ιV =
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ U0.fromSpecStalk u0 := by
      dsimp only [u_chain]
      simp only [Category.assoc]
      exact hspec_U0
    calc yoneda.map (Spec.map (CommRingCat.ofHom ψ) ≫ B_V.fromSpecStalk (genericPoint B_V)) ≫
            jB ≫ ιV_MV
        = yoneda.map (u_chain ≫ f_UB) ≫ jB ≫ ιV_MV := by rw [hspec_eq']
      _ = yoneda.map u_chain ≫ (yoneda.map f_UB ≫ jB) ≫ ιV_MV := by
          rw [Functor.map_comp, Category.assoc, Category.assoc]
      _ = yoneda.map u_chain ≫ yoneda.map ι_UV ≫ (φ_ZV ≫ ιV_MV) := by
          rw [hpb_UV.w, Category.assoc]
      _ = yoneda.map (u_chain ≫ ι_UV ≫ ιV) ≫ m0 := by
          rw [hφ_ZV]; simp only [Functor.map_comp, Category.assoc]
      _ = yoneda.map (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫
            U0.fromSpecStalk u0) ≫ m0 := by
          rw [hspec_U0']
  exact ⟨ψ, hψ_et, hψ_compat⟩

/-- Step 3 helper: uniqueness of `K₁`-algebra homomorphisms `K₂ →ₐ[K₁] AlgebraicClosure κ` from
the geometric-point bijection of the coarse moduli space. -/
private theorem chart_residue_field_subsingleton_algHom
    {K : Type u} [Field K]
    (S : StackOver (Spec (CommRingCat.of K)))
    (hS : IsDeligneMumford S.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack S)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom S (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack S hS.1 hS.2.1 hS.2.2 M.left π.left)
    (D : IntegralClosedSubstack S)
    (V₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (r : StackOver.Hom (D.W.toStackOver S) (V₁.W.toStackOver (StackOver.ofAlgSpace M)))
    (hmod₁ : Nonempty (((show D.W.toStack.toSchPseudofunctor ⟶
        V₁.W.toStack.toSchPseudofunctor from r.left) ≫
        (show V₁.W.toStack.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
          (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
      (show D.W.toStack.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (D.W.inclusionOver S).left) ≫
        (show S.X.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left)))
    (A_D B_V : Scheme.{u}) (g_DV : A_D ⟶ B_V)
    [AlgebraicGeometry.IsIntegral A_D] [AlgebraicGeometry.IsIntegral B_V]
    [IsDominant g_DV] [IsAffine A_D] [Nonempty A_D]
    (f_DV : (selectedCoarseDenseAffineOpen S D).1 ⟶
      (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).1)
    (jA : yoneda.obj A_D ⟶ (selectedCoarseDenseAffineOpen S D).1.left.obj)
    (jB : yoneda.obj B_V ⟶ (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).1.left.obj)
    (hjA_open : (@IsOpenImmersion).presheaf jA)
    (hg_compat : yoneda.map g_DV ≫ jB = jA ≫ f_DV.left.hom)
    (hf_mod : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen S D).2.1.left.vcomp (ofPresheafHom f_DV.left.hom))
      (r.left.vcomp (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).2.1.left)))
    (ιV_MV : (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).1.left.obj ⟶ M.left.obj)
    (hπV_eq : (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁).2.1.left.vcomp
      (ofPresheafHom ιV_MV) = (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)
    (κ : Type u) [Field κ] (ψ : B_V.functionField →+* κ) :
    letI : Algebra B_V.functionField A_D.functionField :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
    letI : Algebra B_V.functionField κ := ψ.toAlgebra
    Subsingleton (A_D.functionField →ₐ[B_V.functionField] AlgebraicClosure κ) := by
  classical
  let aD := selectedCoarseDenseAffineOpen S D
  let bV := selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁
  let M_D := aD.1.left
  let π_D := aD.2.1.left
  let M_V := bV.1.left
  let π_V := bV.2.1.left
  let K₁ := B_V.functionField
  let K₂ := A_D.functionField
  let _ : Algebra K₁ K₂ := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
  let _ : Algebra K₁ κ := ψ.toAlgebra
  refine ⟨fun σ₁ σ₂ => ?_⟩
  let Ω := AlgebraicClosure κ
  let g₁ : Spec (CommRingCat.of Ω) ⟶ A_D :=
    Spec.map (CommRingCat.ofHom σ₁.toRingHom) ≫ A_D.fromSpecStalk (genericPoint A_D)
  let g₂ : Spec (CommRingCat.of Ω) ⟶ A_D :=
    Spec.map (CommRingCat.ofHom σ₂.toRingHom) ≫ A_D.fromSpecStalk (genericPoint A_D)
  have hg_eq_BV : g₁ ≫ g_DV = g₂ ≫ g_DV := by
    have hcomp : ∀ σ : K₂ →ₐ[K₁] Ω,
        (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ A_D.fromSpecStalk (genericPoint A_D)) ≫ g_DV =
        Spec.map (CommRingCat.ofHom (algebraMap K₁ Ω)) ≫ B_V.fromSpecStalk (genericPoint B_V) := by
      intro σ
      rw [Category.assoc, ← Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk g_DV,
        ← Category.assoc, ← Spec.map_comp]
      congr 2
      ext x
      exact σ.commutes x
    exact (hcomp σ₁).trans (hcomp σ₂).symm
  let x₁ : M_D.obj.obj (op (Spec (CommRingCat.of Ω))) := jA.app (op (Spec (CommRingCat.of Ω))) g₁
  let x₂ : M_D.obj.obj (op (Spec (CommRingCat.of Ω))) := jA.app (op (Spec (CommRingCat.of Ω))) g₂
  have hfx_eq : f_DV.left.hom.app (op (Spec (CommRingCat.of Ω))) x₁ =
      f_DV.left.hom.app (op (Spec (CommRingCat.of Ω))) x₂ := by
    have h1 := congrArg (fun k : yoneda.obj A_D ⟶ M_V.obj =>
      k.app (op (Spec (CommRingCat.of Ω))) g₁) hg_compat
    have h2 := congrArg (fun k : yoneda.obj A_D ⟶ M_V.obj =>
      k.app (op (Spec (CommRingCat.of Ω))) g₂) hg_compat
    change jB.app (op (Spec (CommRingCat.of Ω))) (g₁ ≫ g_DV) =
      f_DV.left.hom.app (op (Spec (CommRingCat.of Ω))) x₁ at h1
    change jB.app (op (Spec (CommRingCat.of Ω))) (g₂ ≫ g_DV) =
      f_DV.left.hom.app (op (Spec (CommRingCat.of Ω))) x₂ at h2
    rw [← h1, ← h2, hg_eq_BV]
  obtain ⟨y₁, hy₁⟩ := aD.2.2.2.2.2.2.2.1.2.exists_obj Ω x₁
  obtain ⟨y₂, hy₂⟩ := aD.2.2.2.2.2.2.2.1.2.exists_obj Ω x₂
  have hf_eq : π_D.vcomp (ofPresheafHom f_DV.left.hom) = r.left.vcomp π_V :=
    strongTrans_eq_of_modification_ofAlgSpace hf_mod
  have hV_eq : pt M_V.obj ((π_V.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
        ((r.left.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj y₁)) =
      pt M_V.obj ((π_V.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
        ((r.left.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj y₂)) := by
    have heval : ∀ y : D.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of Ω))⟩,
        pt M_V.obj ((π_V.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
          ((r.left.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj y)) =
        f_DV.left.hom.app (op (Spec (CommRingCat.of Ω)))
          (pt M_D.obj ((π_D.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj y)) := fun y =>
      (congrArg (fun k : StackInGroupoids.Hom D.W.toStack (ofAlgSpace M_V) =>
        pt M_V.obj ((k.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj y)) hf_eq).symm
    rw [heval y₁, heval y₂, hy₁, hy₂, hfx_eq]
  have hM_eq : pt M.left.obj ((π.left.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj y₁.obj) =
      pt M.left.obj ((π.left.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj y₂.obj) := by
    obtain ⟨μ₁⟩ := hmod₁
    have hcomm : ∀ y : D.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of Ω))⟩,
        pt M.left.obj ((π.left.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj y.obj) =
        ιV_MV.app (op (Spec (CommRingCat.of Ω)))
          (pt M_V.obj ((π_V.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
            ((r.left.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj y))) := by
      intro y
      have h1 := (hom_eq M.left.obj ((μ₁.hom.as.app ⟨op (Spec (CommRingCat.of Ω))⟩).toNatTrans.app y)).symm
      have h2 := congrArg (fun k : StackInGroupoids.Hom V₁.W.toStack (ofAlgSpace M.left) =>
        pt M.left.obj ((k.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
          ((r.left.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj y))) hπV_eq
      exact h1.trans h2.symm
    rw [hcomm y₁, hcomm y₂, hV_eq]
  obtain ⟨eS⟩ := hCoarse.2.nonempty_iso_obj Ω hM_eq
  let hy_iso : y₁ ≅ y₂ :=
    ((D.W.objects.prop ⟨op (Spec (CommRingCat.of Ω))⟩).fullyFaithfulι).preimageIso eS
  have hx12 : x₁ = x₂ := by
    rw [← hy₁, ← hy₂]
    exact hom_eq M_D.obj ((π_D.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map hy_iso.hom)
  have hg12 : g₁ = g₂ := by
    have hmonoJ : Mono jA := MorphismProperty.presheaf_mono_of_le
      IsOpenImmersion.le_monomorphisms hjA_open
    have hinjJ : Function.Injective (jA.app (op (Spec (CommRingCat.of Ω)))) := by
      rw [← CategoryTheory.mono_iff_injective]
      infer_instance
    exact hinjJ hx12
  have happ := fromSpecStalk_appTop_ext hg12
  have hcommEq : CommRingCat.ofHom σ₁.toRingHom = CommRingCat.ofHom σ₂.toRingHom := by
    have h1 := congrArg (fun f : Γ(Spec (CommRingCat.of K₂), ⊤) ⟶ Γ(Spec (CommRingCat.of Ω), ⊤) =>
      (Scheme.ΓSpecIso (CommRingCat.of K₂)).inv ≫ f ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom) happ
    have hnat : ∀ (f : CommRingCat.of K₂ ⟶ CommRingCat.of Ω),
        (Scheme.ΓSpecIso (CommRingCat.of K₂)).inv ≫ (Spec.map f).appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom = f := fun f => by
      rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    rw [hnat, hnat] at h1
    exact h1
  ext a
  exact congrArg (fun f : CommRingCat.of K₂ ⟶ CommRingCat.of Ω => f.hom a) hcommEq

/-- Tensor-product residue field data at the divisor `D` over `V₁`: unpacks `HasCoarseDegree D V₁ r d`
into integral affine dense opens `A_D ⟶ M_D`, `B_V ⟶ M_V`, `g_DV : A_D ⟶ B_V`, embeds `M_V ↪ M`
as a monomorphism, produces the étale residue-field map `ψ : K(B_V) →+* κ` (where `κ` is the
residue field of the DVR `𝒪_{U0, u0}`) compatible with `m0 : U0 ⟶ M`, and proves via
`isField_tensorProduct_of_etale_subsingleton_algHom` that `κ ⊗_{K(B_V)} K(A_D)` is a field of
dimension `d` over `κ`. -/
@[blueprint "HodgeAtoms.Stack.chart_residue_field_tensor"]
theorem chart_residue_field_tensor
    {K : Type u} [Field K]
    (S : StackOver (Spec (CommRingCat.of K)))
    (hS : IsDeligneMumford S.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack S)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom S (StackOver.ofAlgSpace M))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack S hS.1 hS.2.1 hS.2.2 M.left π.left)
    (D : IntegralClosedSubstack S)
    (V₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (r : StackOver.Hom (D.W.toStackOver S) (V₁.W.toStackOver (StackOver.ofAlgSpace M)))
    (d : ℕ)
    (hmod₁ : Nonempty (((show D.W.toStack.toSchPseudofunctor ⟶
        V₁.W.toStack.toSchPseudofunctor from r.left) ≫
        (show V₁.W.toStack.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
          (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
      (show D.W.toStack.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (D.W.inclusionOver S).left) ≫
        (show S.X.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left)))
    (hdense₁ : @Dense (dmFiniteTypeProperStacks.points V₁.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V₁.W.toStack)
      {y | ∃ a : StackFieldPoint D.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V₁.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (hdimV₁ : V₁.dimension = D.dimension)
    (hd₁ : HasCoarseDegree D V₁ r d)
    (ηD : StackPoints S.X)
    (hηD_gen : IsGenericPoint ηD (Set.range D.W.pointsMap))
    {U0 : Scheme.{u}} (u0 : U0)
    (hDomU0 : IsDomain (U0.presheaf.stalk u0))
    (hDVR_u0 : IsDiscreteValuationRing (U0.presheaf.stalk u0))
    (m0 : yoneda.obj U0 ⟶ M.left.obj)
    (hm0_et : MorphismProperty.presheaf @Etale m0)
    (hm0u0 : StackPoints.ofScheme (U := U0) (X := (StackOver.ofAlgSpace M).X)
      (HodgeAtoms.Stack.ofPresheafHom m0) u0 =
        stackPointsMap π.left ηD) :
    let aD := selectedCoarseDenseAffineOpen S D
    let bV := selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁
    let R := U0.presheaf.stalk u0
    let κ := IsLocalRing.ResidueField R
    ∃ (A_D B_V : Scheme.{u}) (g_DV : A_D ⟶ B_V)
      (_ : AlgebraicGeometry.IsIntegral A_D) (_ : AlgebraicGeometry.IsIntegral B_V)
      (_ : IsDominant g_DV)
      (_ : IsAffine A_D) (_ : Nonempty A_D) (_ : IsAffine B_V) (_ : Nonempty B_V)
      (f_DV : aD.1 ⟶ bV.1)
      (jA : yoneda.obj A_D ⟶ aD.1.left.obj) (jB : yoneda.obj B_V ⟶ bV.1.left.obj)
      (ιV_MV : bV.1.left.obj ⟶ M.left.obj)
      (ψ : B_V.functionField →+* κ),
      Mono ιV_MV ∧
      bV.2.1.left.vcomp (ofPresheafHom ιV_MV) =
        (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (aD.2.1.left.vcomp (ofPresheafHom f_DV.left.hom)) (r.left.vcomp bV.2.1.left)) ∧
      (@IsOpenImmersion).presheaf jA ∧ DenseRange (Points.map jA) ∧
      (@IsOpenImmersion).presheaf jB ∧ DenseRange (Points.map jB) ∧
      yoneda.map g_DV ≫ jB = jA ≫ f_DV.left.hom ∧
      yoneda.map (Spec.map (CommRingCat.ofHom ψ) ≫ B_V.fromSpecStalk (genericPoint B_V)) ≫
        jB ≫ ιV_MV =
        yoneda.map (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫
          U0.fromSpecStalk u0) ≫ m0 ∧
      (letI : Algebra B_V.functionField A_D.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
      letI : Algebra B_V.functionField κ := ψ.toAlgebra
      IsField (TensorProduct B_V.functionField κ A_D.functionField) ∧
        Module.finrank κ (TensorProduct B_V.functionField κ A_D.functionField) = d) := by
  classical
  let aD := selectedCoarseDenseAffineOpen S D
  let bV := selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₁
  let R := U0.presheaf.stalk u0
  let κ := IsLocalRing.ResidueField R
  obtain ⟨ιV_MV, hMono_MV, hπV_eq, hMV_mem⟩ :=
    closedSubstack_ofAlgSpace_coarse_embed M V₁ bV.1.left bV.2.1.left bV.2.2.2.2.2.2.2.1.1
  obtain ⟨A_D, B_V, g_DV, hIntA, hIntB, hDom_g, f_DV, jA, jB,
    -, hf_mod, hAffA, hNeA, hAffB, hNeB, hjA_open, hjA_dense, hjB_open, hjB_dense,
    hg_compat, hfin_d⟩ := hd₁
  have : AlgebraicGeometry.IsIntegral A_D := hIntA
  have : AlgebraicGeometry.IsIntegral B_V := hIntB
  have : IsDominant g_DV := hDom_g
  have : IsAffine A_D := hAffA
  have : Nonempty A_D := hNeA
  have : IsAffine B_V := hAffB
  have : Nonempty B_V := hNeB
  let K₁ := B_V.functionField
  let K₂ := A_D.functionField
  let _ : Algebra K₁ K₂ := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g_DV).hom.toAlgebra
  have hFin_K1K2 : Module.Finite K₁ K₂ := by
    let sA : A_D ⟶ Spec (CommRingCat.of K) := yoneda.preimage (jA ≫ aD.1.hom.hom)
    let sB : B_V ⟶ Spec (CommRingCat.of K) := yoneda.preimage (jB ≫ bV.1.hom.hom)
    have hg_over : g_DV ≫ sB = sA := by
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage]
      calc yoneda.map g_DV ≫ jB ≫ bV.1.hom.hom
          = (yoneda.map g_DV ≫ jB) ≫ bV.1.hom.hom := (Category.assoc _ _ _).symm
        _ = (jA ≫ f_DV.left.hom) ≫ bV.1.hom.hom := by rw [hg_compat]
        _ = jA ≫ (f_DV.left.hom ≫ bV.1.hom.hom) := Category.assoc _ _ _
        _ = jA ≫ aD.1.hom.hom :=
            congrArg (jA ≫ ·) (congrArg (fun k : aD.1.left ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)) => k.hom) f_DV.w)
    obtain ⟨hsA_lft, hdim_A⟩ := chart_residue_field_dense_open_data D A_D jA hjA_open hjA_dense
    obtain ⟨hsB_lft, hdim_B⟩ := chart_residue_field_dense_open_data V₁ B_V jB hjB_open hjB_dense
    exact dominantEqualDimensionFinite A_D B_V sA sB g_DV hg_over
      (hdim_A.trans (hdimV₁.symm.trans hdim_B.symm))
  obtain ⟨ψ, hψ_et, hψ_compat⟩ := chart_residue_field_etale_psi S M π hM D V₁ r hmod₁ hdense₁
    ηD hηD_gen U0 u0 hDomU0 hDVR_u0 m0 hm0_et hm0u0 B_V jB hjB_open hjB_dense ιV_MV hMono_MV
    hπV_eq hMV_mem
  let _ : Algebra K₁ κ := ψ.toAlgebra
  have hSub : Subsingleton (K₂ →ₐ[K₁] AlgebraicClosure κ) :=
    chart_residue_field_subsingleton_algHom S hS M π hCoarse D V₁ r hmod₁ A_D B_V g_DV f_DV
      jA jB hjA_open hg_compat hf_mod ιV_MV hπV_eq κ ψ
  have hTensor := isField_tensorProduct_of_etale_subsingleton_algHom K₁ K₂ κ hψ_et hSub
  rw [hfin_d] at hTensor
  exact ⟨A_D, B_V, g_DV, hIntA, hIntB, hDom_g, hAffA, hNeA, hAffB, hNeB, f_DV, jA, jB, ιV_MV, ψ,
    hMono_MV, hπV_eq, hf_mod, hjA_open, hjA_dense, hjB_open, hjB_dense, hg_compat, hψ_compat,
    hTensor⟩

end HodgeAtoms.Stack
