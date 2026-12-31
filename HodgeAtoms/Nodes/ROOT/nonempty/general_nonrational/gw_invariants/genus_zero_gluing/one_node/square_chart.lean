module

public meta import HodgeAtoms.Blueprint.Attr
import StacksFrontier.CategoryTheory.Limits.FilteredColimitCatTwoFibreProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.normalization_triangle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.normalization_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_cartesian_hom_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_square_paste_exact
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.VanishingFromSectionsFormula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_cartesian_of_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cech_tuples
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
/-- The functions of the source of `f` as a module on the target, and the map to them. -/
local notation "fun(" f "," hS "," hX ")" =>
  (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj (𝟙_ (SheafOfModules.{1}
    (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _)))))
local notation "res(" f "," hS "," hX ")" =>
  Sheaf.moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism f hS hX)


/-- ULift of a discrete category is discrete. -/
theorem glued_isDiscrete_ulift_discrete (α : Type) : CategoryTheory.IsDiscrete (ULift.{1} (Discrete α)) :=
  ⟨fun X Y => ⟨fun f g => by obtain ⟨hf⟩ := f; obtain ⟨hg⟩ := g; rfl⟩,
    by
      intro X Y f
      obtain ⟨x⟩ := X
      obtain ⟨y⟩ := Y
      obtain ⟨hf⟩ := f
      congr 1
      exact Discrete.ext hf⟩

/-- A point of a scheme fibre of the comparison functor to a two-fibre product is determined
by any isomorphism to a fixed fibre point: fully faithfulness. -/
theorem gluedLift_point_unique {S : Scheme.{0}} {X U : StackInGroupoids.{0}} {V VX : Scheme.{0}}
    {v : StackInGroupoids.Hom (schemeStack V) U} {i : VX ⟶ V}
    {q : StackInGroupoids.Hom (schemeStack VX) X} {x : StackInGroupoids.Hom X U}
    {cell : @Iso ((schemeStack VX).toSchPseudofunctor ⟶ U.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (q.vcomp x) ((schemeStackMap i).vcomp v)}
    (hF : ((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i) cell).app
      ⟨op S⟩).toFunctor.IsEquivalence)
    {P : CategoricalPullback (x.app ⟨op S⟩).toFunctor (v.app ⟨op S⟩).toFunctor}
    {l₁ l₂ : (schemeStack VX).toSchPseudofunctor.obj ⟨op S⟩}
    (σ₁ : ((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i) cell).app
      ⟨op S⟩).toFunctor.obj l₁ ≅ P)
    (σ₂ : ((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i) cell).app
      ⟨op S⟩).toFunctor.obj l₂ ≅ P) :
    l₁ = l₂ := by
  haveI := hF
  obtain ⟨m, -⟩ := (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
    ((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i) cell).app
      ⟨op S⟩).toFunctor).homEquiv.surjective (σ₁ ≪≫ σ₂.symm).hom
  haveI : CategoryTheory.IsDiscrete ((schemeStack VX).toSchPseudofunctor.obj ⟨op S⟩) :=
    glued_isDiscrete_ulift_discrete _
  exact IsDiscrete.eq_of_hom m

/-- The first component of an isomorphism to a fixed fibre point is unique. -/
theorem gluedLift_fst_unique {S : Scheme.{0}} {X U : StackInGroupoids.{0}} {V VX : Scheme.{0}}
    {v : StackInGroupoids.Hom (schemeStack V) U} {i : VX ⟶ V}
    {q : StackInGroupoids.Hom (schemeStack VX) X} {x : StackInGroupoids.Hom X U}
    {cell : @Iso ((schemeStack VX).toSchPseudofunctor ⟶ U.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (q.vcomp x) ((schemeStackMap i).vcomp v)}
    (hF : ((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i) cell).app
      ⟨op S⟩).toFunctor.IsEquivalence)
    {P : CategoricalPullback (x.app ⟨op S⟩).toFunctor (v.app ⟨op S⟩).toFunctor}
    {l : (schemeStack VX).toSchPseudofunctor.obj ⟨op S⟩}
    (σ σ' : ((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i) cell).app
      ⟨op S⟩).toFunctor.obj l ≅ P) :
    asIso σ.hom.fst = asIso σ'.hom.fst := by
  haveI := hF
  haveI : CategoryTheory.IsDiscrete ((schemeStack V).toSchPseudofunctor.obj ⟨op S⟩) :=
    glued_isDiscrete_ulift_discrete _
  haveI : CategoryTheory.IsDiscrete ((schemeStack VX).toSchPseudofunctor.obj ⟨op S⟩) :=
    glued_isDiscrete_ulift_discrete _
  set βiso := asIso σ.hom.fst ≪≫ (asIso σ'.hom.fst).symm with hβdef
  have hsnd : σ.hom.snd = σ'.hom.snd := by
    obtain ⟨h1⟩ := σ.hom.snd
    obtain ⟨h2⟩ := σ'.hom.snd
    rfl
  have h1 : (x.app ⟨op S⟩).toFunctor.map σ.hom.fst =
      (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i) cell).app ⟨op S⟩).toFunctor.obj l).iso.hom ≫ (v.app ⟨op S⟩).toFunctor.map σ.hom.snd ≫ P.iso.inv := by
    rw [← CategoryTheory.Category.assoc, Iso.eq_comp_inv]
    exact σ.hom.w
  have h1' : (x.app ⟨op S⟩).toFunctor.map σ'.hom.fst =
      (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i) cell).app ⟨op S⟩).toFunctor.obj l).iso.hom ≫ (v.app ⟨op S⟩).toFunctor.map σ'.hom.snd ≫ P.iso.inv := by
    rw [← CategoryTheory.Category.assoc, Iso.eq_comp_inv]
    exact σ'.hom.w
  have h1'inv : (x.app ⟨op S⟩).toFunctor.map σ'.inv.fst =
      P.iso.hom ≫ (v.app ⟨op S⟩).toFunctor.map σ'.inv.snd ≫ (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i) cell).app ⟨op S⟩).toFunctor.obj l).iso.inv := by
    simpa using congrArg Inv.inv h1'
  have hβx : (x.app ⟨op S⟩).toFunctor.map βiso.hom = 𝟙 _ := by
    calc (x.app ⟨op S⟩).toFunctor.map βiso.hom
        = (x.app ⟨op S⟩).toFunctor.map σ.hom.fst ≫
            (x.app ⟨op S⟩).toFunctor.map σ'.inv.fst := by
          simp [hβdef, CategoryTheory.Functor.map_comp]
      _ = ((((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i) cell).app ⟨op S⟩).toFunctor.obj l).iso.hom ≫ (v.app ⟨op S⟩).toFunctor.map σ.hom.snd ≫ P.iso.inv) ≫
            (P.iso.hom ≫ (v.app ⟨op S⟩).toFunctor.map σ'.inv.snd ≫
              (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i) cell).app ⟨op S⟩).toFunctor.obj l).iso.inv) := by
          rw [h1, h1'inv]
      _ = 𝟙 _ := by
          rw [hsnd]
          simp [CategoryTheory.Category.assoc]
  have hw : (x.app ⟨op S⟩).toFunctor.map βiso.hom ≫ (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i) cell).app ⟨op S⟩).toFunctor.obj l).iso.hom =
      (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i) cell).app ⟨op S⟩).toFunctor.obj l).iso.hom ≫ (v.app ⟨op S⟩).toFunctor.map (𝟙 _) := by
    simp [hβx]
  obtain ⟨m, hm⟩ := (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
    ((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i) cell).app ⟨op S⟩).toFunctor).homEquiv.surjective (⟨βiso.hom, 𝟙 _, hw⟩ : (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i) cell).app ⟨op S⟩).toFunctor.obj l) ⟶ (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i) cell).app ⟨op S⟩).toFunctor.obj l))
  have hm1 : m = 𝟙 l := by
    obtain ⟨⟨h1⟩⟩ := m
    rfl
  have hβhom : βiso.hom = 𝟙 _ := by
    have h := congrArg CategoricalPullback.Hom.fst hm
    rw [hm1] at h
    simpa using h.symm
  have hβiso : βiso = Iso.refl _ := Iso.ext hβhom
  have hσ : asIso σ.hom.fst = βiso ≪≫ asIso σ'.hom.fst := by
    simp [hβdef]
  rw [hβiso] at hσ
  simpa using hσ

universe u

/-- Transport along a proof that an object equals itself is the identity morphism. -/
theorem glued_eqToHom_self {C : Type u} [CategoryTheory.Category C] {A : C} {h : A = A} :
    eqToHom h = 𝟙 A := by
  rw [congrArg eqToHom (Subsingleton.elim h (Eq.refl A))]
  exact eqToHom_refl A _

section GluedLeg

variable {U X : StackInGroupoids.{0}} {V VX : Scheme.{0}}
  {v : StackInGroupoids.Hom (schemeStack V) U} {i : VX ⟶ V}
  {q : StackInGroupoids.Hom (schemeStack VX) X} {x : StackInGroupoids.Hom X U}
  {hU : IsDeligneMumford U} {hX : IsDeligneMumford X}

/-- The chart of `X` obtained by pulling an étale chart `W` of `U`, identified with a scheme
`T` over `V`, back along the leg `VX → V`: its underlying scheme is `T ×_V VX`. -/
noncomputable def gluedChartObj (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (cart : IsTwoCartesian q (schemeStackMap i) x v)
    (W : AlgebraicSpaceEtaleObject U.toSchPseudofunctor) {T : Scheme.{0}}
    (eT : W.V ≅ AlgSpace.ofScheme.obj T) (t : T ⟶ V)
    (θ : @Iso ((ofAlgSpace (AlgSpace.ofScheme.obj T)).toSchPseudofunctor ⟶
        U.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap t).vcomp v)
      ((Pseudofunctor.ofPresheafMap eT.inv.hom).vcomp W.v)) :
    AlgebraicSpaceEtaleObject X.toSchPseudofunctor where
  V := AlgSpace.ofScheme.obj (Limits.pullback t i)
  v := (schemeStackMap (Limits.pullback.snd t i)).vcomp q
  isEtale := by
    obtain ⟨sq₁, hapex, hfst, hsnd⟩ := cart
    have hβ : HEq sq₁.comm (TwoCartesianSquareAt.mk sq₁ hapex hfst hsnd).comm := by
      rcases sq₁ with ⟨hB, hD, hH, P, k, l, comm0, heq0⟩
      change P = (schemeStack VX).toSchPseudofunctor at hapex
      subst P
      change HEq k q at hfst
      change HEq l (schemeStackMap i) at hsnd
      cases eq_of_heq hfst
      cases eq_of_heq hsnd
      rw [TwoCartesianSquareAt.comm_mk_self]
    let sq₂ : TwoCartesianSquare (schemeStackMap i) (schemeStackMap t) :=
      { isGroupoidValued_source := fun _ => inferInstance
        isGroupoidValued_target := fun _ => inferInstance
        isGroupoidValued_base := fun _ => inferInstance
        apex := (schemeStack (Limits.pullback t i)).toSchPseudofunctor
        fst := schemeStackMap (Limits.pullback.snd t i)
        snd := schemeStackMap (Limits.pullback.fst t i)
        comm := eqToIso (by
          show (schemeStackMap (Limits.pullback.snd t i)).vcomp (schemeStackMap i) =
            (schemeStackMap (Limits.pullback.fst t i)).vcomp (schemeStackMap t)
          rw [← Stack.schemeStackMap_comp_eq, ← Stack.schemeStackMap_comp_eq,
            Limits.pullback.condition])
        isEquivalence := by
          intro b
          haveI : IsDiscrete ((schemeStack (Limits.pullback t i)).toSchPseudofunctor.obj ⟨b⟩) :=
            glued_isDiscrete_ulift_discrete _
          haveI : IsDiscrete ((schemeStack VX).toSchPseudofunctor.obj ⟨b⟩) :=
            glued_isDiscrete_ulift_discrete _
          haveI : IsDiscrete ((schemeStack T).toSchPseudofunctor.obj ⟨b⟩) :=
            glued_isDiscrete_ulift_discrete _
          haveI : IsDiscrete ((schemeStack V).toSchPseudofunctor.obj ⟨b⟩) :=
            glued_isDiscrete_ulift_discrete _
          haveI : IsDiscrete (CategoricalPullback ((schemeStackMap i).app ⟨b⟩).toFunctor
              ((schemeStackMap t).app ⟨b⟩).toFunctor) :=
            ⟨fun X Y => ⟨fun f g => by
              obtain ⟨f₁, f₂, -⟩ := f
              obtain ⟨g₁, g₂, -⟩ := g
              obtain ⟨hf⟩ := f₁
              obtain ⟨hg⟩ := g₁
              obtain ⟨hf2⟩ := f₂
              obtain ⟨hg2⟩ := g₂
              rfl⟩,
              fun {X Y} f => by
                obtain ⟨f₁, f₂, -⟩ := f
                have e₁ := IsDiscrete.eq_of_hom f₁
                have e₂ := IsDiscrete.eq_of_hom f₂
                obtain ⟨a₁, b₁, c₁⟩ := X
                obtain ⟨a₂, b₂, c₂⟩ := Y
                cases e₁
                cases e₂
                congr
                apply Iso.ext
                obtain ⟨hf⟩ := c₁.hom
                obtain ⟨hg⟩ := c₂.hom
                rfl⟩
          rw [HodgeAtoms.Stack.isEquivalence_iff_discrete_bijective]
          constructor
          · rintro ⟨⟨h₁⟩⟩ ⟨⟨h₂⟩⟩ h
            have e₁ : h₁ ≫ Limits.pullback.snd t i = h₂ ≫ Limits.pullback.snd t i :=
              congrArg (fun Y : CategoricalPullback
                ((schemeStackMap i).app ⟨b⟩).toFunctor
                ((schemeStackMap t).app ⟨b⟩).toFunctor => Y.fst.down.as) h
            have e₂ : h₁ ≫ Limits.pullback.fst t i = h₂ ≫ Limits.pullback.fst t i :=
              congrArg (fun Y : CategoricalPullback
                ((schemeStackMap i).app ⟨b⟩).toFunctor
                ((schemeStackMap t).app ⟨b⟩).toFunctor => Y.snd.down.as) h
            have : h₁ = h₂ := Limits.pullback.hom_ext e₂ e₁
            simp [this]
          · rintro ⟨⟨⟨f⟩⟩, ⟨⟨g⟩⟩, e⟩
            have heq : f ≫ i = g ≫ t := by
              have h := congrArg (fun z => z.down.as) (IsDiscrete.eq_of_hom e.hom)
              have h2 : pt (yoneda.obj V)
                  (((schemeStackMap i).app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk f))) =
                pt (yoneda.obj V)
                  (((schemeStackMap t).app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk g))) := h
              simp only [HodgeAtoms.pt_schemeStackMap_apply] at h2
              exact h2
            refine ⟨⟨⟨Limits.pullback.lift g f heq.symm⟩⟩, ?_⟩
            change (⟨ULift.up (Discrete.mk (Limits.pullback.lift g f heq.symm ≫
                Limits.pullback.snd t i)),
              ULift.up (Discrete.mk (Limits.pullback.lift g f heq.symm ≫
                Limits.pullback.fst t i)), _⟩ :
              CategoricalPullback ((schemeStackMap i).app ⟨b⟩).toFunctor
                ((schemeStackMap t).app ⟨b⟩).toFunctor) =
              ⟨ULift.up (Discrete.mk f), ULift.up (Discrete.mk g), e⟩
            apply IsDiscrete.eq_of_hom
            exact ⟨⟨Limits.pullback.lift_snd g f heq.symm⟩, ⟨Limits.pullback.lift_fst g f heq.symm⟩,
              Subsingleton.elim _ _⟩ }
    obtain ⟨sq, hsqapex, hsqfst, hsqsnd, _⟩ :=
      twoCartesianSquare_paste_exact sq₁ hapex hfst hsnd sq₂ rfl HEq.rfl HEq.rfl
        (TwoCartesianSquareAt.mk sq₁ hapex hfst hsnd).comm hβ sq₂.comm HEq.rfl
    have hcart : IsTwoCartesian ((schemeStackMap (Limits.pullback.snd t i)).vcomp q)
        (schemeStackMap (Limits.pullback.fst t i)) x ((schemeStackMap t).vcomp v) :=
      ⟨sq, hsqapex, hsqfst, hsqsnd⟩
    apply isRepresentableWith_fst_of_isTwoCartesian hcart
    apply isRepresentableWith_of_iso θ.symm
    have heq : StackInGroupoids.Hom.IsFiberwiseEquiv
        (show StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj T)) (ofAlgSpace W.V) from
          Pseudofunctor.ofPresheafMap eT.inv.hom) := by
      rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
      intro b
      haveI : IsDiscrete ((ofAlgSpace (AlgSpace.ofScheme.obj T)).toSchPseudofunctor.obj
          ⟨op b⟩) :=
        glued_isDiscrete_ulift_discrete _
      haveI : IsDiscrete ((ofAlgSpace W.V).toSchPseudofunctor.obj ⟨op b⟩) :=
        glued_isDiscrete_ulift_discrete _
      rw [HodgeAtoms.Stack.isEquivalence_iff_discrete_bijective]
      constructor
      · rintro ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ hxy
        have hxy' : AlgSpace.ofScheme.map x ≫ eT.inv =
            AlgSpace.ofScheme.map y ≫ eT.inv := by
          have h := congrArg (fun z => z.down.as) hxy
          have h2 := congrArg yonedaEquiv.symm h
          change yonedaEquiv.symm (((AlgSpace.ofScheme.map x).hom ≫ eT.inv.hom).app
              (op b) (𝟙 b)) =
            yonedaEquiv.symm (((AlgSpace.ofScheme.map y).hom ≫ eT.inv.hom).app
              (op b) (𝟙 b)) at h2
          have hx2 : yonedaEquiv.symm (((AlgSpace.ofScheme.map x).hom ≫ eT.inv.hom).app
              (op b) (𝟙 b)) = (AlgSpace.ofScheme.map x).hom ≫ eT.inv.hom :=
            (congrArg yonedaEquiv.symm (yonedaEquiv_apply _).symm).trans
              (Equiv.symm_apply_apply _ _)
          have hy2 : yonedaEquiv.symm (((AlgSpace.ofScheme.map y).hom ≫ eT.inv.hom).app
              (op b) (𝟙 b)) = (AlgSpace.ofScheme.map y).hom ≫ eT.inv.hom :=
            (congrArg yonedaEquiv.symm (yonedaEquiv_apply _).symm).trans
              (Equiv.symm_apply_apply _ _)
          ext S f
          exact congrFun (congrArg (fun η => η.app S)
            (hx2.symm.trans (h2.trans hy2))) f
        have hmap : AlgSpace.ofScheme.map x = AlgSpace.ofScheme.map y :=
          (CategoryTheory.cancel_mono eT.inv).mp hxy'
        have : x = y := by
          have := congrArg (fun φ => yoneda.preimage φ.hom) hmap
          simpa using this
        rw [this]
      · rintro ⟨⟨y⟩⟩
        have hhom : eT.hom.hom ≫ eT.inv.hom = 𝟙 _ :=
          congrArg (fun φ => φ.hom) eT.hom_inv_id
        have hEq : (((show StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj T))
              (ofAlgSpace W.V) from
            Pseudofunctor.ofPresheafMap eT.inv.hom)).app ⟨op b⟩).toFunctor.obj
            (ULift.up (Discrete.mk (yoneda.preimage (yonedaEquiv.symm y ≫ eT.hom.hom)))) =
            ULift.up (Discrete.mk y) := by
          apply ULift.ext_iff.mpr
          apply Discrete.ext
          apply EquivLike.injective yonedaEquiv.symm
          change yonedaEquiv.symm (((AlgSpace.ofScheme.map (yoneda.preimage
              (yonedaEquiv.symm y ≫ eT.hom.hom))).hom ≫ eT.inv.hom).app (op b) (𝟙 b)) =
            yonedaEquiv.symm y
          simp only [← yonedaEquiv_apply, Equiv.symm_apply_apply]
          simp [yoneda.map_preimage, CategoryTheory.Category.assoc, hhom]
        refine ⟨ULift.up (Discrete.mk (yoneda.preimage
            (yonedaEquiv.symm y ≫ eT.hom.hom))), ?_⟩
        exact hEq
    exact IsRepresentableWith.precomp_fiberwiseEquiv _ heq W.v W.isEtale

/-- The first half of the 2-cell of the universal section pair. -/
noncomputable def gluedUniversalPoint_iso_left
    (W : AlgebraicSpaceEtaleObject U.toSchPseudofunctor) {T : Scheme.{0}}
    (eT : W.V ≅ AlgSpace.ofScheme.obj T) (t : T ⟶ V)
    (θ : @Iso ((ofAlgSpace (AlgSpace.ofScheme.obj T)).toSchPseudofunctor ⟶
        U.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap t).vcomp v)
      ((Pseudofunctor.ofPresheafMap eT.inv.hom).vcomp W.v)) :
    @Iso ((schemeStack (Limits.pullback t i)).toSchPseudofunctor ⟶
        U.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      ((Pseudofunctor.ofPresheafMap
        ((AlgSpace.ofScheme.map (Limits.pullback.fst t i) ≫ eT.inv).hom)).vcomp W.v)
      ((schemeStackMap (Limits.pullback.fst t i)).vcomp ((schemeStackMap t).vcomp v)) :=
  have hmap : Pseudofunctor.ofPresheafMap
        (AlgSpace.ofScheme.map (Limits.pullback.fst t i)).hom =
      schemeStackMap (Limits.pullback.fst t i) := by
    rw [HodgeAtoms.schemeStackMap_def]
    congr 1
  (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
    (Pseudofunctor.ofPresheafMapComp (AlgSpace.ofScheme.map (Limits.pullback.fst t i)).hom
      eT.inv.hom) W.v).trans
    ((@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
      (congrArg (fun α => ((α.vcomp
        (Pseudofunctor.ofPresheafMap eT.inv.hom)).vcomp W.v)) hmap)).trans
      ((Pseudofunctor.StrongTrans.associator _ _ _).trans
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ θ.symm)))

/-- The commutativity cell of the two-Cartesian square for which the lift to the
two-fibre product is an equivalence on every test scheme. -/
noncomputable def gluedCartCell (cart : IsTwoCartesian q (schemeStackMap i) x v) :
    @Iso ((schemeStack VX).toSchPseudofunctor ⟶ U.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (q.vcomp x) ((schemeStackMap i).vcomp v) :=
  Classical.choose cart.exists_lift_isEquivalence

/-- The lift to the two-fibre product for `gluedCartCell` is an equivalence on every
test scheme. -/
theorem gluedCartCell_equiv (cart : IsTwoCartesian q (schemeStackMap i) x v)
    (b : Scheme.{0}ᵒᵖ) :
    ((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
      (gluedCartCell cart)).app ⟨b⟩).toFunctor.IsEquivalence :=
  Classical.choose_spec cart.exists_lift_isEquivalence b

/-- Paste an equality of two composites of maps of stacks with a 2-cell. -/
noncomputable def gluedPasteCell {F A B C D E : SchPseudofunctor.{0}} (p₁ : F ⟶ A) (t₁ : A ⟶ C)
    (p₂ : F ⟶ B) (t₂ : B ⟶ C) (v : C ⟶ E) (e : p₁ ≫ t₁ = p₂ ≫ t₂) (q : B ⟶ D) (x : D ⟶ E)
    (c : t₂ ≫ v ≅ q ≫ x) : p₁ ≫ (t₁ ≫ v) ≅ (p₂ ≫ q) ≫ x :=
  (Bicategory.associator p₁ t₁ v).symm ≪≫ eqToIso (congrArg (· ≫ v) e) ≪≫
    Bicategory.associator p₂ t₂ v ≪≫ Bicategory.whiskerLeftIso p₂ c ≪≫
      (Bicategory.associator p₂ q x).symm

/-- The components of the pasted 2-cell. -/
theorem gluedPasteCell_app {F A B C D E : SchPseudofunctor.{0}} (p₁ : F ⟶ A) (t₁ : A ⟶ C)
    (p₂ : F ⟶ B) (t₂ : B ⟶ C) (v : C ⟶ E) (e : p₁ ≫ t₁ = p₂ ≫ t₂) (q : B ⟶ D) (x : D ⟶ E)
    (c : t₂ ≫ v ≅ q ≫ x) (R : LocallyDiscrete Scheme.{0}ᵒᵖ) (y : F.obj R) :
    ((gluedPasteCell p₁ t₁ p₂ t₂ v e q x c).hom.as.app R).toNatTrans.app y =
      eqToHom (congrArg (fun f : F ⟶ E => (f.app R).toFunctor.obj y) (congrArg (· ≫ v) e)) ≫
        (c.hom.as.app R).toNatTrans.app ((p₂.app R).toFunctor.obj y) := by
  have c1 : ((Bicategory.associator p₁ t₁ v).symm.hom.as.app R).toNatTrans.app y = 𝟙 _ := rfl
  have c2 : ((eqToIso (congrArg (· ≫ v) e)).hom.as.app R).toNatTrans.app y =
      eqToHom (congrArg (fun f : F ⟶ E => (f.app R).toFunctor.obj y) (congrArg (· ≫ v) e)) := by
    generalize congrArg (· ≫ v) e = e'
    revert e'
    generalize (p₁ ≫ t₁) ≫ v = f
    generalize (p₂ ≫ t₂) ≫ v = g
    rintro rfl
    rfl
  have c3 : ((Bicategory.associator p₂ t₂ v).hom.as.app R).toNatTrans.app y = 𝟙 _ := rfl
  have c4 : ((Bicategory.whiskerLeftIso p₂ c).hom.as.app R).toNatTrans.app y =
      (c.hom.as.app R).toNatTrans.app ((p₂.app R).toFunctor.obj y) := rfl
  have c5 : ((Bicategory.associator p₂ q x).symm.hom.as.app R).toNatTrans.app y = 𝟙 _ := rfl
  change ((Bicategory.associator p₁ t₁ v).symm.hom.as.app R).toNatTrans.app y ≫
    ((eqToIso (congrArg (· ≫ v) e)).hom.as.app R).toNatTrans.app y ≫
    ((Bicategory.associator p₂ t₂ v).hom.as.app R).toNatTrans.app y ≫
    ((Bicategory.whiskerLeftIso p₂ c).hom.as.app R).toNatTrans.app y ≫
    ((Bicategory.associator p₂ q x).symm.hom.as.app R).toNatTrans.app y = _
  rw [c1, c2, c3, c4, c5]
  refine (Category.id_comp _).trans (congrArg (_ ≫ ·) ?_)
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The square of the pulled-back scheme, as maps of stacks. -/
theorem gluedSquare {T : Scheme.{0}} (t : T ⟶ V) :
    (schemeStackMap (Limits.pullback.fst t i)).vcomp (schemeStackMap t) =
      (schemeStackMap (Limits.pullback.snd t i)).vcomp (schemeStackMap i) := by
  rw [← Stack.schemeStackMap_comp_eq, ← Stack.schemeStackMap_comp_eq, Limits.pullback.condition]

/-- The second half of the 2-cell of the universal section pair. -/
noncomputable def gluedUniversalPoint_iso_right {T : Scheme.{0}}
    (cart : IsTwoCartesian q (schemeStackMap i) x v) (t : T ⟶ V) :
    @Iso ((schemeStack (Limits.pullback t i)).toSchPseudofunctor ⟶
        U.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap (Limits.pullback.fst t i)).vcomp ((schemeStackMap t).vcomp v))
      (((schemeStackMap (Limits.pullback.snd t i)).vcomp q).vcomp x) :=
  gluedPasteCell (schemeStackMap (Limits.pullback.fst t i)) (schemeStackMap t)
    (schemeStackMap (Limits.pullback.snd t i)) (schemeStackMap i) v (gluedSquare t) q x
    (gluedCartCell cart).symm

/-- The 2-cell of the universal section pair, before packaging it as a point. -/
noncomputable def gluedUniversalPoint_iso (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (cart : IsTwoCartesian q (schemeStackMap i) x v)
    (W : AlgebraicSpaceEtaleObject U.toSchPseudofunctor) {T : Scheme.{0}}
    (eT : W.V ≅ AlgSpace.ofScheme.obj T) (t : T ⟶ V)
    (θ : @Iso ((ofAlgSpace (AlgSpace.ofScheme.obj T)).toSchPseudofunctor ⟶
        U.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap t).vcomp v)
      ((Pseudofunctor.ofPresheafMap eT.inv.hom).vcomp W.v)) :
    @Iso ((schemeStack (Limits.pullback t i)).toSchPseudofunctor ⟶
        U.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      ((Pseudofunctor.ofPresheafMap
        ((AlgSpace.ofScheme.map (Limits.pullback.fst t i) ≫ eT.inv).hom)).vcomp W.v)
      (((schemeStackMap (Limits.pullback.snd t i)).vcomp q).vcomp x) :=
  (gluedUniversalPoint_iso_left W eT t θ).trans (gluedUniversalPoint_iso_right cart t)

/-- The universal section pair at the chart pulled back from `W`. -/
noncomputable def gluedUniversalPoint (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (cart : IsTwoCartesian q (schemeStackMap i) x v)
    (W : AlgebraicSpaceEtaleObject U.toSchPseudofunctor) {T : Scheme.{0}}
    (eT : W.V ≅ AlgSpace.ofScheme.obj T) (t : T ⟶ V)
    (θ : @Iso ((ofAlgSpace (AlgSpace.ofScheme.obj T)).toSchPseudofunctor ⟶
        U.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap t).vcomp v)
      ((Pseudofunctor.ofPresheafMap eT.inv.hom).vcomp W.v)) :
    (sectionPairPresheaf x W hU hX).obj
      (op (gluedChartObj hv cart W eT t θ)) :=
  ⟨AlgSpace.ofScheme.map (Limits.pullback.fst t i) ≫ eT.inv,
    gluedUniversalPoint_iso hv cart W eT t θ⟩

/-- The scheme under the pulled-back chart is `T ×_V VX`, and the first part of the universal section pair is
the first projection. -/
theorem gluedChart_exists_iso (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (cart : IsTwoCartesian q (schemeStackMap i) x v)
    (W : AlgebraicSpaceEtaleObject U.toSchPseudofunctor) {T : Scheme.{0}}
    (eT : W.V ≅ AlgSpace.ofScheme.obj T) (t : T ⟶ V)
    (θ : @Iso ((ofAlgSpace (AlgSpace.ofScheme.obj T)).toSchPseudofunctor ⟶
        U.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap t).vcomp v)
      ((Pseudofunctor.ofPresheafMap eT.inv.hom).vcomp W.v)) :
    ∃ e : (gluedChartObj hv cart W eT t θ).V.obj ≅ yoneda.obj (Limits.pullback t i),
      e.inv ≫ (gluedUniversalPoint (hU := hU) (hX := hX) hv cart W eT t θ).1.hom =
        yoneda.map (Limits.pullback.fst t i) ≫ eT.inv.hom :=
  ⟨Iso.refl _, Category.id_comp _⟩

/-- The first half of the universal section pair 2-cell, componentwise at a point of
the pulled-back scheme. -/
theorem gluedUniversalPoint_iso_left_app
    (W : AlgebraicSpaceEtaleObject U.toSchPseudofunctor) {T : Scheme.{0}}
    (eT : W.V ≅ AlgSpace.ofScheme.obj T) (t : T ⟶ V)
    (θ : @Iso ((ofAlgSpace (AlgSpace.ofScheme.obj T)).toSchPseudofunctor ⟶
        U.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap t).vcomp v)
      ((Pseudofunctor.ofPresheafMap eT.inv.hom).vcomp W.v))
    (B : Scheme.{0}ᵒᵖ) (qw0 : B.unop ⟶ Limits.pullback t i) :
    ((gluedUniversalPoint_iso_left W eT t θ).hom.as.app ⟨B⟩).toNatTrans.app
        (ULift.up (Discrete.mk qw0)) =
      (W.v.app ⟨B⟩).toFunctor.map
          (((Pseudofunctor.ofPresheafMapComp
            (AlgSpace.ofScheme.map (Limits.pullback.fst t i)).hom eT.inv.hom).hom.as.app
              ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk qw0))) ≫
        (θ.inv.as.app ⟨B⟩).toNatTrans.app
          (((schemeStackMap (Limits.pullback.fst t i)).app ⟨B⟩).toFunctor.obj
            (ULift.up (Discrete.mk qw0))) := by
  have c1 : ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
        (Pseudofunctor.ofPresheafMapComp
          (AlgSpace.ofScheme.map (Limits.pullback.fst t i)).hom eT.inv.hom)
        W.v).hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk qw0)) =
      (W.v.app ⟨B⟩).toFunctor.map
        (((Pseudofunctor.ofPresheafMapComp
          (AlgSpace.ofScheme.map (Limits.pullback.fst t i)).hom eT.inv.hom).hom.as.app
            ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk qw0))) := rfl
  have c3 : ((Pseudofunctor.StrongTrans.associator (schemeStackMap (Limits.pullback.fst t i))
        (Pseudofunctor.ofPresheafMap eT.inv.hom) W.v).hom.as.app ⟨B⟩).toNatTrans.app
        (ULift.up (Discrete.mk qw0)) = 𝟙 _ := rfl
  have c4 : ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
        (schemeStackMap (Limits.pullback.fst t i)) θ.symm).hom.as.app
        ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk qw0)) =
      (θ.inv.as.app ⟨B⟩).toNatTrans.app
        (((schemeStackMap (Limits.pullback.fst t i)).app ⟨B⟩).toFunctor.obj
          (ULift.up (Discrete.mk qw0))) := rfl
  simp only [gluedUniversalPoint_iso_left, Iso.trans_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
    CategoryTheory.Category.assoc, c1, c3, c4, CategoryTheory.eqToIso.hom,
    Pseudofunctor.StrongTrans.eqToHom_as_app, eqToHom_app, CategoryTheory.Cat.eqToHom_app,
    eqToHom_refl, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
  erw [CategoryTheory.Category.id_comp]

/-- The second half of the universal section pair 2-cell, componentwise at a point of
the pulled-back scheme. -/
theorem gluedUniversalPoint_iso_right_app
    (cart : IsTwoCartesian q (schemeStackMap i) x v) {T : Scheme.{0}} (t : T ⟶ V)
    (B : Scheme.{0}ᵒᵖ) (qw0 : B.unop ⟶ Limits.pullback t i) :
    ((gluedUniversalPoint_iso_right cart t).hom.as.app ⟨B⟩).toNatTrans.app
        (ULift.up (Discrete.mk qw0)) =
      eqToHom (congrArg (fun F => F.toFunctor.obj (ULift.up (Discrete.mk qw0)))
          (congrArg (fun α => α.app ⟨B⟩)
            (show ((schemeStackMap (Limits.pullback.fst t i)).vcomp (schemeStackMap t)).vcomp v =
              ((schemeStackMap (Limits.pullback.snd t i)).vcomp (schemeStackMap i)).vcomp v from
              by rw [← Stack.schemeStackMap_comp_eq, ← Stack.schemeStackMap_comp_eq,
                Limits.pullback.condition]))) ≫
        ((gluedCartCell cart).inv.as.app ⟨B⟩).toNatTrans.app
          (((schemeStackMap (Limits.pullback.snd t i)).app ⟨B⟩).toFunctor.obj
            (ULift.up (Discrete.mk qw0))) := by
  exact gluedPasteCell_app (schemeStackMap (Limits.pullback.fst t i)) (schemeStackMap t)
    (schemeStackMap (Limits.pullback.snd t i)) (schemeStackMap i) v (gluedSquare t) q x
    (gluedCartCell cart).symm ⟨B⟩ (ULift.up (Discrete.mk qw0))

/-- Restriction of the universal section pair along maps to the pulled-back chart is bijective:
the pulled-back chart represents section pairs. -/
theorem gluedChart_bijective (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (cart : IsTwoCartesian q (schemeStackMap i) x v)
    (W : AlgebraicSpaceEtaleObject U.toSchPseudofunctor) {T : Scheme.{0}}
    (eT : W.V ≅ AlgSpace.ofScheme.obj T) (t : T ⟶ V)
    (θ : @Iso ((ofAlgSpace (AlgSpace.ofScheme.obj T)).toSchPseudofunctor ⟶
        U.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap t).vcomp v)
      ((Pseudofunctor.ofPresheafMap eT.inv.hom).vcomp W.v))
    (A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    Function.Bijective (fun a : A ⟶ gluedChartObj hv cart W eT t θ =>
      (sectionPairPresheaf x W hU hX).map a.op
        (gluedUniversalPoint hv cart W eT t θ)) := by
  apply sectionPair_cartesian_of_pointwise x hU hX W
    (gluedChartObj hv cart W eT t θ) (gluedUniversalPoint hv cart W eT t θ)
  intro A τ B y
  obtain ⟨τ1, τ2⟩ := τ
  let b := B.unop
  let xl := (A.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk y))
  let τ1y := τ1.hom.app B y
  let bT : b ⟶ T := yoneda.preimage (yonedaEquiv.symm
    (show (yoneda.obj T).obj B from eT.hom.hom.app B τ1y))
  let vsnd : (schemeStack V).toSchPseudofunctor.obj ⟨B⟩ := ULift.up (Discrete.mk (bT ≫ t))
  have hbt : eT.inv.hom.app B bT = τ1y := by
    have hη : yoneda.map bT = yonedaEquiv.symm
        (show (yoneda.obj T).obj B from eT.hom.hom.app B τ1y) :=
      yoneda.map_preimage _
    have h3 : (bT : (yoneda.obj T).obj B) = eT.hom.hom.app B τ1y := by
      have h4 := congrArg (fun η : yoneda.obj b ⟶ yoneda.obj T => η.app B (𝟙 b)) hη
      simp [yonedaEquiv] at h4
      exact h4
    rw [show eT.inv.hom.app B bT = eT.inv.hom.app B (eT.hom.hom.app B τ1y) from
      congrArg (eT.inv.hom.app B) h3]
    have hhom : eT.hom.hom ≫ eT.inv.hom = 𝟙 W.V.obj :=
      congrArg (fun φ : W.V ⟶ W.V => φ.hom) eT.hom_inv_id
    have h2 := congrArg (fun η : W.V.obj ⟶ W.V.obj => η.app B τ1y) hhom
    exact h2
  let τ2iso := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp τ2 ⟨B⟩)).app
    (ULift.up (Discrete.mk y))
  let θiso := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨B⟩)).app
    (ULift.up (Discrete.mk bT))
  let Piso : (x.app ⟨B⟩).toFunctor.obj xl ≅ (v.app ⟨B⟩).toFunctor.obj vsnd :=
    τ2iso.symm.trans ((eqToIso (congrArg
      (fun m : W.V.obj.obj B => (W.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m)))
      hbt.symm)).trans θiso.symm)
  let P : CategoricalPullback (x.app ⟨B⟩).toFunctor (v.app ⟨B⟩).toFunctor :=
    ⟨xl, vsnd, Piso⟩
  haveI hF := gluedCartCell_equiv cart B
  obtain ⟨l, ⟨σ⟩⟩ := (inferInstance : ((TauCeti.Stack.twoFiberProduct.lift x v q
    (schemeStackMap i) (gluedCartCell cart)).app ⟨B⟩).toFunctor.EssSurj).mem_essImage P
  let aVX : b ⟶ VX := l.down.as
  have hagree : aVX ≫ i = bT ≫ t := by
    haveI : CategoryTheory.IsDiscrete ((schemeStack V).toSchPseudofunctor.obj ⟨B⟩) :=
      glued_isDiscrete_ulift_discrete _
    have h := congrArg (fun z => z.down.as) (IsDiscrete.eq_of_hom σ.hom.snd)
    exact h
  let qmap : b ⟶ Limits.pullback t i := Limits.pullback.lift bT aVX hagree.symm
  let qw : (gluedChartObj hv cart W eT t θ).V.obj.obj B := qmap
  let α : xl ≅ ((gluedChartObj hv cart W eT t θ).v.app ⟨B⟩).toFunctor.obj
      (ULift.up (Discrete.mk qw)) :=
    (asIso σ.hom.fst).symm.trans (eqToIso (congrArg
      (fun m : b ⟶ VX => (q.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m)))
      (Limits.pullback.lift_snd bT aVX hagree.symm).symm))
  refine ⟨⟨qw, α⟩, ⟨?_, ?_⟩, ?_⟩
  · show eT.inv.hom.app B (qmap ≫ Limits.pullback.fst t i) = τ1y
    rw [Limits.pullback.lift_fst]
    exact hbt
  · have hw' : (x.app ⟨B⟩).toFunctor.map σ.hom.fst =
        (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
          (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj l).iso.hom ≫
          (v.app ⟨B⟩).toFunctor.map σ.hom.snd ≫ Piso.inv := by
      rw [← CategoryTheory.Category.assoc, Iso.eq_comp_inv]
      exact σ.hom.w
    have hs2 : ((gluedUniversalPoint (hU := hU) (hX := hX) hv cart W eT t θ).snd.hom.as.app ⟨B⟩).toNatTrans.app
          (ULift.up (Discrete.mk qw)) =
        (W.v.app ⟨B⟩).toFunctor.map
            (((Pseudofunctor.ofPresheafMapComp
              (AlgSpace.ofScheme.map (Limits.pullback.fst t i)).hom eT.inv.hom).hom.as.app
                ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk qw))) ≫
          (θ.inv.as.app ⟨B⟩).toNatTrans.app
            (((schemeStackMap (Limits.pullback.fst t i)).app ⟨B⟩).toFunctor.obj
              (ULift.up (Discrete.mk qw))) ≫
          eqToHom (congrArg (fun F => F.toFunctor.obj (ULift.up (Discrete.mk qw)))
            (congrArg (fun α => α.app ⟨B⟩)
              (show ((schemeStackMap (Limits.pullback.fst t i)).vcomp (schemeStackMap t)).vcomp v =
                ((schemeStackMap (Limits.pullback.snd t i)).vcomp (schemeStackMap i)).vcomp v from
                by rw [← Stack.schemeStackMap_comp_eq, ← Stack.schemeStackMap_comp_eq,
                  Limits.pullback.condition]))) ≫
          ((gluedCartCell cart).inv.as.app ⟨B⟩).toNatTrans.app
            (((schemeStackMap (Limits.pullback.snd t i)).app ⟨B⟩).toFunctor.obj
              (ULift.up (Discrete.mk qw))) := by
      show ((gluedUniversalPoint_iso hv cart W eT t θ).hom.as.app ⟨B⟩).toNatTrans.app
            (ULift.up (Discrete.mk qw)) =
          (W.v.app ⟨B⟩).toFunctor.map
              (((Pseudofunctor.ofPresheafMapComp
                (AlgSpace.ofScheme.map (Limits.pullback.fst t i)).hom eT.inv.hom).hom.as.app
                  ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk qw))) ≫
            (θ.inv.as.app ⟨B⟩).toNatTrans.app
              (((schemeStackMap (Limits.pullback.fst t i)).app ⟨B⟩).toFunctor.obj
                (ULift.up (Discrete.mk qw))) ≫
            eqToHom (congrArg (fun F => F.toFunctor.obj (ULift.up (Discrete.mk qw)))
              (congrArg (fun α => α.app ⟨B⟩)
                (show ((schemeStackMap (Limits.pullback.fst t i)).vcomp (schemeStackMap t)).vcomp v =
                  ((schemeStackMap (Limits.pullback.snd t i)).vcomp (schemeStackMap i)).vcomp v from
                  by rw [← Stack.schemeStackMap_comp_eq, ← Stack.schemeStackMap_comp_eq,
                    Limits.pullback.condition]))) ≫
            ((gluedCartCell cart).inv.as.app ⟨B⟩).toNatTrans.app
              (((schemeStackMap (Limits.pullback.snd t i)).app ⟨B⟩).toFunctor.obj
                (ULift.up (Discrete.mk qw)))
      rw [gluedUniversalPoint_iso, Iso.trans_hom,
        Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
        gluedUniversalPoint_iso_left_app W eT t θ B qmap,
        gluedUniversalPoint_iso_right_app cart t B qmap]
      simp only [CategoryTheory.Category.assoc]
      rfl
    have hcellnat : (((gluedCartCell cart).inv.as.app ⟨B⟩).toNatTrans.app
            (((schemeStackMap (Limits.pullback.snd t i)).app ⟨B⟩).toFunctor.obj
              (ULift.up (Discrete.mk qw))) ≫
          eqToHom (congrArg (fun m : b ⟶ VX => (x.app ⟨B⟩).toFunctor.obj
              ((q.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m))))
            (Limits.pullback.lift_snd bT aVX hagree.symm))) ≫
          (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
            (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj l).iso.hom =
        eqToHom (congrArg (fun m : b ⟶ VX => (v.app ⟨B⟩).toFunctor.obj
            (((schemeStackMap i).app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m))))
          (Limits.pullback.lift_snd bT aVX hagree.symm)) := by
      have hnat := ((gluedCartCell cart).inv.as.app ⟨B⟩).toNatTrans.naturality
        (eqToHom (show ((schemeStackMap (Limits.pullback.snd t i)).app ⟨B⟩).toFunctor.obj
              (ULift.up (Discrete.mk qw)) = ULift.up (Discrete.mk aVX) from
            congrArg (fun m : b ⟶ VX => ULift.up (Discrete.mk m))
              (Limits.pullback.lift_snd bT aVX hagree.symm)))
      have hcancel : ((gluedCartCell cart).inv.as.app ⟨B⟩).toNatTrans.app
            (ULift.up (Discrete.mk aVX)) ≫
            (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
              (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj l).iso.hom = 𝟙 _ := by
        have h := congrArg (fun m => (m.as.app ⟨B⟩).toNatTrans.app l)
          (gluedCartCell cart).inv_hom_id
        exact h
      calc (((gluedCartCell cart).inv.as.app ⟨B⟩).toNatTrans.app
              (((schemeStackMap (Limits.pullback.snd t i)).app ⟨B⟩).toFunctor.obj
                (ULift.up (Discrete.mk qw))) ≫
            eqToHom (congrArg (fun m : b ⟶ VX => (x.app ⟨B⟩).toFunctor.obj
                ((q.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m))))
              (Limits.pullback.lift_snd bT aVX hagree.symm))) ≫
            (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
              (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj l).iso.hom
        _ = ((gluedCartCell cart).inv.as.app ⟨B⟩).toNatTrans.app
                (((schemeStackMap (Limits.pullback.snd t i)).app ⟨B⟩).toFunctor.obj
                  (ULift.up (Discrete.mk qw))) ≫
              eqToHom (congrArg (fun m : b ⟶ VX => (x.app ⟨B⟩).toFunctor.obj
                  ((q.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m))))
                (Limits.pullback.lift_snd bT aVX hagree.symm)) ≫
              (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
                (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj l).iso.hom :=
            CategoryTheory.Category.assoc _ _ _
        _ = ((gluedCartCell cart).inv.as.app ⟨B⟩).toNatTrans.app
                (((schemeStackMap (Limits.pullback.snd t i)).app ⟨B⟩).toFunctor.obj
                  (ULift.up (Discrete.mk qw))) ≫
              ((q.vcomp x).app ⟨B⟩).toFunctor.map
                (eqToHom (congrArg (fun m : b ⟶ VX => ULift.up (Discrete.mk m))
                  (Limits.pullback.lift_snd bT aVX hagree.symm))) ≫
              (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
                (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj l).iso.hom :=
            congrArg (fun φ => ((gluedCartCell cart).inv.as.app ⟨B⟩).toNatTrans.app
                (((schemeStackMap (Limits.pullback.snd t i)).app ⟨B⟩).toFunctor.obj
                  (ULift.up (Discrete.mk qw))) ≫ φ ≫
              (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
                (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj l).iso.hom)
              (eqToHom_map ((q.vcomp x).app ⟨B⟩).toFunctor
                (congrArg (fun m : b ⟶ VX => ULift.up (Discrete.mk m))
                  (Limits.pullback.lift_snd bT aVX hagree.symm))).symm
        _ = (((schemeStackMap i).vcomp v).app ⟨B⟩).toFunctor.map
                (eqToHom (congrArg (fun m : b ⟶ VX => ULift.up (Discrete.mk m))
                  (Limits.pullback.lift_snd bT aVX hagree.symm))) ≫
              ((gluedCartCell cart).inv.as.app ⟨B⟩).toNatTrans.app
                (ULift.up (Discrete.mk aVX)) ≫
              (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
                (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj l).iso.hom := by
            rw [← CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc, ← hnat]
        _ = (((schemeStackMap i).vcomp v).app ⟨B⟩).toFunctor.map
                (eqToHom (congrArg (fun m : b ⟶ VX => ULift.up (Discrete.mk m))
                  (Limits.pullback.lift_snd bT aVX hagree.symm))) := by
            rw [hcancel, CategoryTheory.Category.comp_id]
        _ = eqToHom (congrArg (fun m : b ⟶ VX => (v.app ⟨B⟩).toFunctor.obj
              (((schemeStackMap i).app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m))))
            (Limits.pullback.lift_snd bT aVX hagree.symm)) :=
            eqToHom_map _ _
    have hθnat : ((θ.inv.as.app ⟨B⟩).toNatTrans.app
            (((schemeStackMap (Limits.pullback.fst t i)).app ⟨B⟩).toFunctor.obj
              (ULift.up (Discrete.mk qw))) ≫
          eqToHom ((congrArg (fun α => (α.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk qw)))
            (show ((schemeStackMap (Limits.pullback.fst t i)).vcomp (schemeStackMap t)).vcomp v =
              ((schemeStackMap (Limits.pullback.snd t i)).vcomp (schemeStackMap i)).vcomp v from
              by rw [← Stack.schemeStackMap_comp_eq, ← Stack.schemeStackMap_comp_eq,
                Limits.pullback.condition])).trans
            ((congrArg (fun m : b ⟶ VX => (v.app ⟨B⟩).toFunctor.obj
                (((schemeStackMap i).app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m))))
              (Limits.pullback.lift_snd bT aVX hagree.symm)).trans
            (congrArg (fun m : b ⟶ V => (v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m)))
              hagree)))) ≫
          (θ.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk bT)) =
        eqToHom (congrArg (fun m : b ⟶ T => (W.v.app ⟨B⟩).toFunctor.obj
            (ULift.up (Discrete.mk (eT.inv.hom.app B m))))
          (Limits.pullback.lift_fst bT aVX hagree.symm)) := by
      have hnatθ := (θ.inv.as.app ⟨B⟩).toNatTrans.naturality
        (eqToHom (show ((schemeStackMap (Limits.pullback.fst t i)).app ⟨B⟩).toFunctor.obj
              (ULift.up (Discrete.mk qw)) = ULift.up (Discrete.mk bT) from
            congrArg (fun m : b ⟶ T => ULift.up (Discrete.mk m))
              (Limits.pullback.lift_fst bT aVX hagree.symm)))
      have hcancelθ : (θ.inv.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk bT)) ≫
            (θ.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk bT)) = 𝟙 _ :=
        congrArg (fun m => (m.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk bT)))
          θ.inv_hom_id
      calc ((θ.inv.as.app ⟨B⟩).toNatTrans.app
              (((schemeStackMap (Limits.pullback.fst t i)).app ⟨B⟩).toFunctor.obj
                (ULift.up (Discrete.mk qw))) ≫
            eqToHom ((congrArg (fun α => (α.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk qw)))
              (show ((schemeStackMap (Limits.pullback.fst t i)).vcomp (schemeStackMap t)).vcomp v =
                ((schemeStackMap (Limits.pullback.snd t i)).vcomp (schemeStackMap i)).vcomp v from
                by rw [← Stack.schemeStackMap_comp_eq, ← Stack.schemeStackMap_comp_eq,
                  Limits.pullback.condition])).trans
              ((congrArg (fun m : b ⟶ VX => (v.app ⟨B⟩).toFunctor.obj
                  (((schemeStackMap i).app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m))))
                (Limits.pullback.lift_snd bT aVX hagree.symm)).trans
              (congrArg (fun m : b ⟶ V => (v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m)))
                hagree)))) ≫
            (θ.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk bT))
        _ = (θ.inv.as.app ⟨B⟩).toNatTrans.app
              (((schemeStackMap (Limits.pullback.fst t i)).app ⟨B⟩).toFunctor.obj
                (ULift.up (Discrete.mk qw))) ≫
            eqToHom ((congrArg (fun α => (α.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk qw)))
              (show ((schemeStackMap (Limits.pullback.fst t i)).vcomp (schemeStackMap t)).vcomp v =
                ((schemeStackMap (Limits.pullback.snd t i)).vcomp (schemeStackMap i)).vcomp v from
                by rw [← Stack.schemeStackMap_comp_eq, ← Stack.schemeStackMap_comp_eq,
                  Limits.pullback.condition])).trans
              ((congrArg (fun m : b ⟶ VX => (v.app ⟨B⟩).toFunctor.obj
                  (((schemeStackMap i).app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m))))
                (Limits.pullback.lift_snd bT aVX hagree.symm)).trans
              (congrArg (fun m : b ⟶ V => (v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m)))
                hagree))) ≫
            (θ.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk bT)) :=
            CategoryTheory.Category.assoc _ _ _
        _ = (θ.inv.as.app ⟨B⟩).toNatTrans.app
                (((schemeStackMap (Limits.pullback.fst t i)).app ⟨B⟩).toFunctor.obj
                  (ULift.up (Discrete.mk qw))) ≫
              (((schemeStackMap t).vcomp v).app ⟨B⟩).toFunctor.map
                (eqToHom (congrArg (fun m : b ⟶ T => ULift.up (Discrete.mk m))
                  (Limits.pullback.lift_fst bT aVX hagree.symm))) ≫
              (θ.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk bT)) :=
            congrArg (fun φ => (θ.inv.as.app ⟨B⟩).toNatTrans.app
                (((schemeStackMap (Limits.pullback.fst t i)).app ⟨B⟩).toFunctor.obj
                  (ULift.up (Discrete.mk qw))) ≫ φ ≫
              (θ.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk bT)))
              (eqToHom_map (((schemeStackMap t).vcomp v).app ⟨B⟩).toFunctor
                (congrArg (fun m : b ⟶ T => ULift.up (Discrete.mk m))
                  (Limits.pullback.lift_fst bT aVX hagree.symm))).symm
        _ = (((Pseudofunctor.ofPresheafMap eT.inv.hom).vcomp W.v).app ⟨B⟩).toFunctor.map
                (eqToHom (congrArg (fun m : b ⟶ T => ULift.up (Discrete.mk m))
                  (Limits.pullback.lift_fst bT aVX hagree.symm))) ≫
              (θ.inv.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk bT)) ≫
              (θ.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk bT)) := by
            rw [← CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc, ← hnatθ]
        _ = (((Pseudofunctor.ofPresheafMap eT.inv.hom).vcomp W.v).app ⟨B⟩).toFunctor.map
                (eqToHom (congrArg (fun m : b ⟶ T => ULift.up (Discrete.mk m))
                  (Limits.pullback.lift_fst bT aVX hagree.symm))) := by
            rw [hcancelθ, CategoryTheory.Category.comp_id]
        _ = eqToHom (congrArg (fun m : b ⟶ T => (W.v.app ⟨B⟩).toFunctor.obj
              (ULift.up (Discrete.mk (eT.inv.hom.app B m))))
            (Limits.pullback.lift_fst bT aVX hagree.symm)) :=
            eqToHom_map _ _
    have hσsnd : (v.app ⟨B⟩).toFunctor.map σ.hom.snd =
        eqToHom (congrArg (fun m : b ⟶ V => (v.app ⟨B⟩).toFunctor.obj
          (ULift.up (Discrete.mk m))) hagree) := by
      haveI : CategoryTheory.IsDiscrete ((schemeStack V).toSchPseudofunctor.obj ⟨B⟩) :=
        glued_isDiscrete_ulift_discrete _
      have h1 : σ.hom.snd = eqToHom (IsDiscrete.eq_of_hom σ.hom.snd) :=
        Subsingleton.elim _ _
      rw [h1, eqToHom_map]
    have hαinv : (x.app ⟨B⟩).toFunctor.map α.inv =
        eqToHom (congrArg (fun m : b ⟶ VX => (x.app ⟨B⟩).toFunctor.obj
            ((q.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m))))
          (Limits.pullback.lift_snd bT aVX hagree.symm)) ≫
          ((((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
            (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj l).iso.hom ≫
            (v.app ⟨B⟩).toFunctor.map σ.hom.snd ≫ Piso.inv) := by
      have hinv : α.inv = eqToHom (congrArg (fun m : b ⟶ VX => (q.app ⟨B⟩).toFunctor.obj
            (ULift.up (Discrete.mk m))) (Limits.pullback.lift_snd bT aVX hagree.symm)) ≫
          σ.hom.fst := by simp [α]
      rw [hinv, CategoryTheory.Functor.map_comp, eqToHom_map, hw']
    have hPiso : Piso.inv =
        (θ.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk bT)) ≫
          eqToHom (congrArg (fun m : W.V.obj.obj B => (W.v.app ⟨B⟩).toFunctor.obj
            (ULift.up (Discrete.mk m))) hbt) ≫
          (τ2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk y)) := by
      simp [Piso, τ2iso, θiso]
    symm
    calc ((gluedUniversalPoint (hU := hU) (hX := hX) hv cart W eT t θ).snd.hom.as.app ⟨B⟩).toNatTrans.app
            (ULift.up (Discrete.mk qw)) ≫ (x.app ⟨B⟩).toFunctor.map α.inv
        _ = ((W.v.app ⟨B⟩).toFunctor.map
              (((Pseudofunctor.ofPresheafMapComp
                (AlgSpace.ofScheme.map (Limits.pullback.fst t i)).hom eT.inv.hom).hom.as.app
                  ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk qw))) ≫
            (θ.inv.as.app ⟨B⟩).toNatTrans.app
              (((schemeStackMap (Limits.pullback.fst t i)).app ⟨B⟩).toFunctor.obj
                (ULift.up (Discrete.mk qw))) ≫
            eqToHom (congrArg (fun α => (α.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk qw)))
              (show ((schemeStackMap (Limits.pullback.fst t i)).vcomp (schemeStackMap t)).vcomp v =
                ((schemeStackMap (Limits.pullback.snd t i)).vcomp (schemeStackMap i)).vcomp v from
                by rw [← Stack.schemeStackMap_comp_eq, ← Stack.schemeStackMap_comp_eq,
                  Limits.pullback.condition])) ≫
            ((gluedCartCell cart).inv.as.app ⟨B⟩).toNatTrans.app
              (((schemeStackMap (Limits.pullback.snd t i)).app ⟨B⟩).toFunctor.obj
                (ULift.up (Discrete.mk qw)))) ≫ (x.app ⟨B⟩).toFunctor.map α.inv := by
          rw [hs2]
        _ = (W.v.app ⟨B⟩).toFunctor.map
              (((Pseudofunctor.ofPresheafMapComp
                (AlgSpace.ofScheme.map (Limits.pullback.fst t i)).hom eT.inv.hom).hom.as.app
                  ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk qw))) ≫
            (θ.inv.as.app ⟨B⟩).toNatTrans.app
              (((schemeStackMap (Limits.pullback.fst t i)).app ⟨B⟩).toFunctor.obj
                (ULift.up (Discrete.mk qw))) ≫
            eqToHom (congrArg (fun α => (α.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk qw)))
              (show ((schemeStackMap (Limits.pullback.fst t i)).vcomp (schemeStackMap t)).vcomp v =
                ((schemeStackMap (Limits.pullback.snd t i)).vcomp (schemeStackMap i)).vcomp v from
                by rw [← Stack.schemeStackMap_comp_eq, ← Stack.schemeStackMap_comp_eq,
                  Limits.pullback.condition])) ≫
            ((gluedCartCell cart).inv.as.app ⟨B⟩).toNatTrans.app
              (((schemeStackMap (Limits.pullback.snd t i)).app ⟨B⟩).toFunctor.obj
                (ULift.up (Discrete.mk qw))) ≫
            eqToHom (congrArg (fun m : b ⟶ VX => (x.app ⟨B⟩).toFunctor.obj
                ((q.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m))))
              (Limits.pullback.lift_snd bT aVX hagree.symm)) ≫
            (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
              (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj l).iso.hom ≫
            (v.app ⟨B⟩).toFunctor.map σ.hom.snd ≫
            (θ.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk bT)) ≫
            eqToHom (congrArg (fun m : W.V.obj.obj B => (W.v.app ⟨B⟩).toFunctor.obj
              (ULift.up (Discrete.mk m))) hbt) ≫
            (τ2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk y)) := by
          simp only [← CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp,
            CategoryTheory.Category.comp_id, hαinv, hPiso]
        _ = (W.v.app ⟨B⟩).toFunctor.map
              (((Pseudofunctor.ofPresheafMapComp
                (AlgSpace.ofScheme.map (Limits.pullback.fst t i)).hom eT.inv.hom).hom.as.app
                  ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk qw))) ≫
            (θ.inv.as.app ⟨B⟩).toNatTrans.app
              (((schemeStackMap (Limits.pullback.fst t i)).app ⟨B⟩).toFunctor.obj
                (ULift.up (Discrete.mk qw))) ≫
            eqToHom ((congrArg (fun α => (α.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk qw)))
              (show ((schemeStackMap (Limits.pullback.fst t i)).vcomp (schemeStackMap t)).vcomp v =
                ((schemeStackMap (Limits.pullback.snd t i)).vcomp (schemeStackMap i)).vcomp v from
                by rw [← Stack.schemeStackMap_comp_eq, ← Stack.schemeStackMap_comp_eq,
                  Limits.pullback.condition])).trans
              ((congrArg (fun m : b ⟶ VX => (v.app ⟨B⟩).toFunctor.obj
                  (((schemeStackMap i).app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m))))
                (Limits.pullback.lift_snd bT aVX hagree.symm)).trans
              (congrArg (fun m : b ⟶ V => (v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m)))
                hagree))) ≫
            (θ.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk bT)) ≫
            eqToHom (congrArg (fun m : W.V.obj.obj B => (W.v.app ⟨B⟩).toFunctor.obj
              (ULift.up (Discrete.mk m))) hbt) ≫
            (τ2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk y)) := by
          simp only [← CategoryTheory.Category.assoc, hcellnat, hσsnd, eqToHom_trans]
        _ = eqToHom (congrArg (fun m : W.V.obj.obj B => (W.v.app ⟨B⟩).toFunctor.obj
              (ULift.up (Discrete.mk m)))
            (show eT.inv.hom.app B (qmap ≫ Limits.pullback.fst t i) = τ1y from by
              rw [Limits.pullback.lift_fst]; exact hbt)) ≫
            (τ2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk y)) := by
          have hcomp : (W.v.app ⟨B⟩).toFunctor.map
                (((Pseudofunctor.ofPresheafMapComp
                  (AlgSpace.ofScheme.map (Limits.pullback.fst t i)).hom eT.inv.hom).hom.as.app
                    ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk qw))) = 𝟙 _ := by
            rw [show ((Pseudofunctor.ofPresheafMapComp
                  (AlgSpace.ofScheme.map (Limits.pullback.fst t i)).hom eT.inv.hom).hom.as.app
                    ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk qw)) = 𝟙 _ from
                Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
          simp only [← CategoryTheory.Category.assoc, hθnat, eqToHom_trans, hcomp,
            CategoryTheory.Category.id_comp]
        _ = (W.v.app ⟨B⟩).toFunctor.map
            (eqToHom (congrArg (fun t : W.V.obj.obj B =>
              (ULift.up (Discrete.mk t) : (ofAlgSpace W.V).toSchPseudofunctor.obj ⟨B⟩))
              (show eT.inv.hom.app B (qmap ≫ Limits.pullback.fst t i) = τ1y from by
                rw [Limits.pullback.lift_fst]; exact hbt))) ≫
            (τ2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk y)) := by
          simp only [eqToHom_map]
  · rintro ⟨q', α'⟩ ⟨h1', h2'⟩
    have h1'' : eT.inv.hom.app B (q' ≫ Limits.pullback.fst t i) = τ1y := h1'
    have hfsteq : q' ≫ Limits.pullback.fst t i = bT := by
      have hid : eT.inv.hom ≫ eT.hom.hom = 𝟙 (AlgSpace.ofScheme.obj T).obj :=
        congrArg (fun φ : AlgSpace.ofScheme.obj T ⟶ AlgSpace.ofScheme.obj T => φ.hom) eT.inv_hom_id
      have e1 : eT.hom.hom.app B (eT.inv.hom.app B (q' ≫ Limits.pullback.fst t i)) =
          q' ≫ Limits.pullback.fst t i :=
        congrArg (fun η => η.app B (q' ≫ Limits.pullback.fst t i)) hid
      have e2 : eT.hom.hom.app B (eT.inv.hom.app B bT) = bT :=
        congrArg (fun η => η.app B bT) hid
      exact e1.symm.trans ((congrArg (eT.hom.hom.app B) (h1''.trans hbt.symm)).trans e2)
    have hagree' : (q' ≫ Limits.pullback.snd t i) ≫ i = bT ≫ t := by
      rw [CategoryTheory.Category.assoc, ← Limits.pullback.condition,
        ← CategoryTheory.Category.assoc, hfsteq]
    let l' : (schemeStack VX).toSchPseudofunctor.obj ⟨B⟩ :=
      ULift.up (Discrete.mk (q' ≫ Limits.pullback.snd t i))
    let snd' : ((schemeStackMap i).app ⟨B⟩).toFunctor.obj l' ⟶ vsnd :=
      eqToHom (congrArg (fun m : b ⟶ V => ULift.up (Discrete.mk m)) hagree')
    let snd'inv : vsnd ⟶ ((schemeStackMap i).app ⟨B⟩).toFunctor.obj l' :=
      eqToHom (congrArg (fun m : b ⟶ V => ULift.up (Discrete.mk m)) hagree'.symm)
    have snd'def : snd' = eqToHom (congrArg (fun m : b ⟶ V =>
        ULift.up (Discrete.mk m)) hagree') := rfl
    have snd'invdef : snd'inv = eqToHom (congrArg (fun m : b ⟶ V =>
        ULift.up (Discrete.mk m)) hagree'.symm) := rfl
    have hs2' : ((gluedUniversalPoint (hU := hU) (hX := hX) hv cart W eT t θ).snd.hom.as.app ⟨B⟩).toNatTrans.app
          (ULift.up (Discrete.mk q')) =
        (W.v.app ⟨B⟩).toFunctor.map
            (((Pseudofunctor.ofPresheafMapComp
              (AlgSpace.ofScheme.map (Limits.pullback.fst t i)).hom eT.inv.hom).hom.as.app
                ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk q'))) ≫
          (θ.inv.as.app ⟨B⟩).toNatTrans.app
            (((schemeStackMap (Limits.pullback.fst t i)).app ⟨B⟩).toFunctor.obj
              (ULift.up (Discrete.mk q'))) ≫
          eqToHom (congrArg (fun F => F.toFunctor.obj (ULift.up (Discrete.mk q')))
            (congrArg (fun α => α.app ⟨B⟩)
              (show ((schemeStackMap (Limits.pullback.fst t i)).vcomp (schemeStackMap t)).vcomp v =
                ((schemeStackMap (Limits.pullback.snd t i)).vcomp (schemeStackMap i)).vcomp v from
                by rw [← Stack.schemeStackMap_comp_eq, ← Stack.schemeStackMap_comp_eq,
                  Limits.pullback.condition]))) ≫
          ((gluedCartCell cart).inv.as.app ⟨B⟩).toNatTrans.app
            (((schemeStackMap (Limits.pullback.snd t i)).app ⟨B⟩).toFunctor.obj
              (ULift.up (Discrete.mk q'))) := by
      show ((gluedUniversalPoint_iso hv cart W eT t θ).hom.as.app ⟨B⟩).toNatTrans.app
            (ULift.up (Discrete.mk q')) =
          (W.v.app ⟨B⟩).toFunctor.map
              (((Pseudofunctor.ofPresheafMapComp
                (AlgSpace.ofScheme.map (Limits.pullback.fst t i)).hom eT.inv.hom).hom.as.app
                  ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk q'))) ≫
            (θ.inv.as.app ⟨B⟩).toNatTrans.app
              (((schemeStackMap (Limits.pullback.fst t i)).app ⟨B⟩).toFunctor.obj
                (ULift.up (Discrete.mk q'))) ≫
            eqToHom (congrArg (fun F => F.toFunctor.obj (ULift.up (Discrete.mk q')))
              (congrArg (fun α => α.app ⟨B⟩)
                (show ((schemeStackMap (Limits.pullback.fst t i)).vcomp (schemeStackMap t)).vcomp v =
                  ((schemeStackMap (Limits.pullback.snd t i)).vcomp (schemeStackMap i)).vcomp v from
                  by rw [← Stack.schemeStackMap_comp_eq, ← Stack.schemeStackMap_comp_eq,
                    Limits.pullback.condition]))) ≫
            ((gluedCartCell cart).inv.as.app ⟨B⟩).toNatTrans.app
              (((schemeStackMap (Limits.pullback.snd t i)).app ⟨B⟩).toFunctor.obj
                (ULift.up (Discrete.mk q')))
      rw [gluedUniversalPoint_iso, Iso.trans_hom,
        Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
        gluedUniversalPoint_iso_left_app W eT t θ B q',
        gluedUniversalPoint_iso_right_app cart t B q']
      simp only [CategoryTheory.Category.assoc]
    have hcomp' : (W.v.app ⟨B⟩).toFunctor.map
          (((Pseudofunctor.ofPresheafMapComp
            (AlgSpace.ofScheme.map (Limits.pullback.fst t i)).hom eT.inv.hom).hom.as.app
              ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk q'))) = 𝟙 _ := by
      rw [show ((Pseudofunctor.ofPresheafMapComp
            (AlgSpace.ofScheme.map (Limits.pullback.fst t i)).hom eT.inv.hom).hom.as.app
              ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk q')) = 𝟙 _ from
          Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
    have hL : (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
          (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj l').iso.hom =
        ((gluedCartCell cart).hom.as.app ⟨B⟩).toNatTrans.app l' := rfl
    have hcell : ((gluedCartCell cart).inv.as.app ⟨B⟩).toNatTrans.app l' ≫
          ((gluedCartCell cart).hom.as.app ⟨B⟩).toNatTrans.app l' = 𝟙 _ :=
      congrArg (fun m => (m.as.app ⟨B⟩).toNatTrans.app l') (gluedCartCell cart).inv_hom_id
    have hτP : (τ2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫ Piso.hom =
        eqToHom (congrArg (fun m : W.V.obj.obj B =>
            (W.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m))) hbt.symm) ≫
          (θ.inv.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk bT)) := by
      have hτ2 : (τ2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
            (τ2.inv.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk y)) = 𝟙 _ :=
        congrArg (fun m => (m.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk y)))
          τ2.hom_inv_id
      simp [Piso, τ2iso, θiso, ← CategoryTheory.Category.assoc, hτ2]
    have hθnat' : (θ.inv.as.app ⟨B⟩).toNatTrans.app
            (((schemeStackMap (Limits.pullback.fst t i)).app ⟨B⟩).toFunctor.obj
              (ULift.up (Discrete.mk q'))) ≫
          eqToHom (congrArg (fun m : b ⟶ T =>
              (v.app ⟨B⟩).toFunctor.obj
                (((schemeStackMap t).app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m))))
            hfsteq) =
        eqToHom (congrArg (fun m : b ⟶ T => (W.v.app ⟨B⟩).toFunctor.obj
            (ULift.up (Discrete.mk (eT.inv.hom.app B m)))) hfsteq) ≫
          (θ.inv.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk bT)) := by
      have hnatθ := (θ.inv.as.app ⟨B⟩).toNatTrans.naturality
        (eqToHom (show ((schemeStackMap (Limits.pullback.fst t i)).app ⟨B⟩).toFunctor.obj
              (ULift.up (Discrete.mk q')) = ULift.up (Discrete.mk bT) from
            congrArg (fun m : b ⟶ T => ULift.up (Discrete.mk m)) hfsteq))
      simpa only [eqToHom_map] using hnatθ.symm
    let Siso := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (gluedUniversalPoint (hU := hU) (hX := hX) hv cart W eT t θ).2 ⟨B⟩)).app
        (ULift.up (Discrete.mk q'))
    have hSiso : Siso.hom =
        ((gluedUniversalPoint (hU := hU) (hX := hX) hv cart W eT t θ).snd.hom.as.app ⟨B⟩).toNatTrans.app
          (ULift.up (Discrete.mk q')) := by simp [Siso]
    have hcellnat' : ((gluedCartCell cart).inv.as.app ⟨B⟩).toNatTrans.app l' ≫
          ((gluedCartCell cart).hom.as.app ⟨B⟩).toNatTrans.app l' ≫
          (v.app ⟨B⟩).toFunctor.map (eqToHom (congrArg (fun m : b ⟶ V =>
            ULift.up (Discrete.mk m)) hagree')) =
        (v.app ⟨B⟩).toFunctor.map (eqToHom (congrArg (fun m : b ⟶ V =>
            ULift.up (Discrete.mk m)) hagree')) := by
      rw [← CategoryTheory.Category.assoc, hcell, CategoryTheory.Category.id_comp]
    have hw' : (x.app ⟨B⟩).toFunctor.map α'.inv ≫ Piso.hom =
        (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
          (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj l').iso.hom ≫
          (v.app ⟨B⟩).toFunctor.map snd' := by
      apply (CategoryTheory.cancel_epi Siso.hom).mp
      rw [hSiso]
      calc ((gluedUniversalPoint (hU := hU) (hX := hX) hv cart W eT t θ).snd.hom.as.app ⟨B⟩).toNatTrans.app
              (ULift.up (Discrete.mk q')) ≫
            ((x.app ⟨B⟩).toFunctor.map α'.inv ≫ Piso.hom)
          _ = ((W.v.app ⟨B⟩).toFunctor.map
                (eqToHom (congrArg
                  (fun t : W.V.obj.obj B =>
                    (ULift.up (Discrete.mk t) :
                      (ofAlgSpace W.V).toSchPseudofunctor.obj ⟨B⟩)) h1')) ≫
              (τ2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk y))) ≫ Piso.hom := by
            rw [← CategoryTheory.Category.assoc]
            exact congrArg (· ≫ Piso.hom) h2'.symm
          _ = eqToHom (congrArg (fun m : W.V.obj.obj B =>
                (W.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m)))
              (h1''.trans hbt.symm)) ≫
            (θ.inv.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk bT)) := by
            rw [CategoryTheory.Category.assoc, hτP, ← CategoryTheory.Category.assoc,
              eqToHom_map, eqToHom_trans]
          _ = ((gluedUniversalPoint (hU := hU) (hX := hX) hv cart W eT t θ).snd.hom.as.app ⟨B⟩).toNatTrans.app
              (ULift.up (Discrete.mk q')) ≫
            ((((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
                (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj l').iso.hom ≫
              (v.app ⟨B⟩).toFunctor.map snd') := by
            symm
            calc ((gluedUniversalPoint (hU := hU) (hX := hX) hv cart W eT t θ).snd.hom.as.app ⟨B⟩).toNatTrans.app
                    (ULift.up (Discrete.mk q')) ≫
                  ((((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
                      (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj l').iso.hom ≫
                    (v.app ⟨B⟩).toFunctor.map snd')
              _ = (W.v.app ⟨B⟩).toFunctor.map
                      (((Pseudofunctor.ofPresheafMapComp
                        (AlgSpace.ofScheme.map (Limits.pullback.fst t i)).hom eT.inv.hom).hom.as.app
                          ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk q'))) ≫
                    (θ.inv.as.app ⟨B⟩).toNatTrans.app
                      (((schemeStackMap (Limits.pullback.fst t i)).app ⟨B⟩).toFunctor.obj
                        (ULift.up (Discrete.mk q'))) ≫
                    eqToHom (congrArg (fun F => F.toFunctor.obj (ULift.up (Discrete.mk q')))
                      (congrArg (fun α => α.app ⟨B⟩)
                        (show ((schemeStackMap (Limits.pullback.fst t i)).vcomp (schemeStackMap t)).vcomp v =
                          ((schemeStackMap (Limits.pullback.snd t i)).vcomp (schemeStackMap i)).vcomp v from
                          by rw [← Stack.schemeStackMap_comp_eq, ← Stack.schemeStackMap_comp_eq,
                            Limits.pullback.condition]))) ≫
                    (((gluedCartCell cart).inv.as.app ⟨B⟩).toNatTrans.app l' ≫
                      ((gluedCartCell cart).hom.as.app ⟨B⟩).toNatTrans.app l' ≫
                      (v.app ⟨B⟩).toFunctor.map (eqToHom (congrArg (fun m : b ⟶ V =>
                        ULift.up (Discrete.mk m)) hagree'))) := by
                  rw [hs2', hL, snd'def]
                  simp only [CategoryTheory.Category.assoc]
                  rfl
              _ = (W.v.app ⟨B⟩).toFunctor.map
                      (((Pseudofunctor.ofPresheafMapComp
                        (AlgSpace.ofScheme.map (Limits.pullback.fst t i)).hom eT.inv.hom).hom.as.app
                          ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk q'))) ≫
                    (θ.inv.as.app ⟨B⟩).toNatTrans.app
                      (((schemeStackMap (Limits.pullback.fst t i)).app ⟨B⟩).toFunctor.obj
                        (ULift.up (Discrete.mk q'))) ≫
                    eqToHom (congrArg (fun F => F.toFunctor.obj (ULift.up (Discrete.mk q')))
                      (congrArg (fun α => α.app ⟨B⟩)
                        (show ((schemeStackMap (Limits.pullback.fst t i)).vcomp (schemeStackMap t)).vcomp v =
                          ((schemeStackMap (Limits.pullback.snd t i)).vcomp (schemeStackMap i)).vcomp v from
                          by rw [← Stack.schemeStackMap_comp_eq, ← Stack.schemeStackMap_comp_eq,
                            Limits.pullback.condition]))) ≫
                    (v.app ⟨B⟩).toFunctor.map (eqToHom (congrArg (fun m : b ⟶ V =>
                        ULift.up (Discrete.mk m)) hagree')) := by
                  rw [hcellnat']
              _ = (θ.inv.as.app ⟨B⟩).toNatTrans.app
                      (((schemeStackMap (Limits.pullback.fst t i)).app ⟨B⟩).toFunctor.obj
                        (ULift.up (Discrete.mk q'))) ≫
                    (eqToHom (congrArg (fun F => F.toFunctor.obj (ULift.up (Discrete.mk q')))
                      (congrArg (fun α => α.app ⟨B⟩)
                        (show ((schemeStackMap (Limits.pullback.fst t i)).vcomp (schemeStackMap t)).vcomp v =
                          ((schemeStackMap (Limits.pullback.snd t i)).vcomp (schemeStackMap i)).vcomp v from
                          by rw [← Stack.schemeStackMap_comp_eq, ← Stack.schemeStackMap_comp_eq,
                            Limits.pullback.condition]))) ≫
                    (v.app ⟨B⟩).toFunctor.map (eqToHom (congrArg (fun m : b ⟶ V =>
                        ULift.up (Discrete.mk m)) hagree'))) := by
                  rw [hcomp', CategoryTheory.Category.id_comp]
              _ = (θ.inv.as.app ⟨B⟩).toNatTrans.app
                      (((schemeStackMap (Limits.pullback.fst t i)).app ⟨B⟩).toFunctor.obj
                        (ULift.up (Discrete.mk q'))) ≫
                    eqToHom (congrArg (fun m : b ⟶ T =>
                        (v.app ⟨B⟩).toFunctor.obj
                          (((schemeStackMap t).app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m))))
                      hfsteq) := by
                  rw [eqToHom_map, eqToHom_trans]
              _ = eqToHom (congrArg (fun m : W.V.obj.obj B =>
                      (W.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m)))
                    (h1''.trans hbt.symm)) ≫
                  (θ.inv.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk bT)) :=
                hθnat'
    have hwinv : (x.app ⟨B⟩).toFunctor.map α'.hom ≫
          (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
            (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj l').iso.hom =
        Piso.hom ≫ (v.app ⟨B⟩).toFunctor.map snd'inv := by
      have hsndcomp : snd' ≫ snd'inv = 𝟙 _ := by
        rw [snd'def, snd'invdef]
        rw [eqToHom_trans]
        exact glued_eqToHom_self
      calc (x.app ⟨B⟩).toFunctor.map α'.hom ≫
            (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
              (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj l').iso.hom
          _ = ((x.app ⟨B⟩).toFunctor.map α'.hom ≫
              (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
                (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj l').iso.hom) ≫
              ((v.app ⟨B⟩).toFunctor.map snd' ≫ (v.app ⟨B⟩).toFunctor.map snd'inv) := by
            rw [← CategoryTheory.Functor.map_comp, hsndcomp]
            exact (congrArg (CategoryTheory.CategoryStruct.comp _)
              (CategoryTheory.Functor.map_id (v.app ⟨B⟩).toFunctor
                (X := ((schemeStackMap i).app ⟨B⟩).toFunctor.obj l'))).trans
              (CategoryTheory.Category.comp_id _) |>.symm
          _ = (((x.app ⟨B⟩).toFunctor.map α'.hom ≫
              (((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
                (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj l').iso.hom) ≫
              (v.app ⟨B⟩).toFunctor.map snd') ≫ (v.app ⟨B⟩).toFunctor.map snd'inv :=
            (CategoryTheory.Category.assoc _ _ _).symm
          _ = ((x.app ⟨B⟩).toFunctor.map α'.hom ≫
              ((((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
                  (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj l').iso.hom ≫
                (v.app ⟨B⟩).toFunctor.map snd')) ≫ (v.app ⟨B⟩).toFunctor.map snd'inv := by
            exact congrArg (· ≫ (v.app ⟨B⟩).toFunctor.map snd'inv)
              (CategoryTheory.Category.assoc _ _ _)
          _ = ((x.app ⟨B⟩).toFunctor.map α'.hom ≫
              ((x.app ⟨B⟩).toFunctor.map α'.inv ≫ Piso.hom)) ≫
              (v.app ⟨B⟩).toFunctor.map snd'inv := by
            rw [← hw']
          _ = (((x.app ⟨B⟩).toFunctor.map α'.hom ≫ (x.app ⟨B⟩).toFunctor.map α'.inv) ≫
              Piso.hom) ≫ (v.app ⟨B⟩).toFunctor.map snd'inv := by
            rw [← CategoryTheory.Category.assoc]
          _ = Piso.hom ≫ (v.app ⟨B⟩).toFunctor.map snd'inv := by
            rw [← CategoryTheory.Functor.map_comp, α'.hom_inv_id,
              CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]
    let σ' : ((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
          (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj l' ≅ P :=
      { hom := ⟨α'.inv, snd', hw'⟩
        inv := ⟨α'.hom, snd'inv, hwinv⟩
        hom_inv_id := by
          apply CategoryTheory.Limits.CategoricalPullback.Hom.ext
          · exact α'.inv_hom_id
          · simp [snd'def, snd'invdef]
        inv_hom_id := by
          apply CategoryTheory.Limits.CategoricalPullback.Hom.ext
          · exact α'.hom_inv_id
          · simp [snd'def, snd'invdef] }
    have hl : l' = l := gluedLift_point_unique hF σ' σ
    have hsndeq : q' ≫ Limits.pullback.snd t i = aVX :=
      congrArg (fun z => z.down.as) hl
    have hq'eq : q' = qw := by
      apply Limits.pullback.hom_ext
      · show q' ≫ Limits.pullback.fst t i = qw ≫ Limits.pullback.fst t i
        rw [hfsteq]
        exact (Limits.pullback.lift_fst bT aVX hagree.symm).symm
      · show q' ≫ Limits.pullback.snd t i = qw ≫ Limits.pullback.snd t i
        rw [hsndeq]
        exact (Limits.pullback.lift_snd bT aVX hagree.symm).symm
    obtain rfl := hq'eq
    let σ'tr : ((TauCeti.Stack.twoFiberProduct.lift x v q (schemeStackMap i)
          (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj l ≅ P :=
      (eqToIso (congrArg (fun z => ((TauCeti.Stack.twoFiberProduct.lift x v q
          (schemeStackMap i) (gluedCartCell cart)).app ⟨B⟩).toFunctor.obj z) hl.symm)).trans σ'
    have hfsthom : eqToHom (congrArg (fun m : b ⟶ VX =>
            (q.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m)))
          (congrArg (fun z => z.down.as) hl.symm)) ≫ α'.inv = σ.hom.fst := by
      have h2 : σ'tr.hom.fst = σ.hom.fst :=
        congrArg Iso.hom (gluedLift_fst_unique hF σ'tr σ)
      simp only [σ'tr, Iso.trans_hom] at h2
      rw [CategoryTheory.Limits.CategoricalPullback.comp_fst, CategoryTheory.eqToIso.hom,
        Stacks.CategoryTheory.Cat.categoricalPullback_eqToHom_fst] at h2
      exact h2
    have hαinv : α.inv = α'.inv := by
      show eqToHom (congrArg (fun m : b ⟶ VX =>
              (q.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m)))
            (Limits.pullback.lift_snd bT aVX hagree.symm)) ≫ σ.hom.fst = α'.inv
      calc eqToHom (congrArg (fun m : b ⟶ VX =>
                (q.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m)))
              (Limits.pullback.lift_snd bT aVX hagree.symm)) ≫ σ.hom.fst
        _ = eqToHom (congrArg (fun m : b ⟶ VX =>
                (q.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m)))
              (Limits.pullback.lift_snd bT aVX hagree.symm)) ≫
              (eqToHom (congrArg (fun m : b ⟶ VX =>
                (q.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m)))
                (congrArg (fun z => z.down.as) hl.symm)) ≫ α'.inv) :=
            congrArg _ hfsthom.symm
        _ = (eqToHom (congrArg (fun m : b ⟶ VX =>
                (q.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m)))
              (Limits.pullback.lift_snd bT aVX hagree.symm)) ≫
              eqToHom (congrArg (fun m : b ⟶ VX =>
                (q.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m)))
                (congrArg (fun z => z.down.as) hl.symm))) ≫ α'.inv :=
            (CategoryTheory.Category.assoc _ _ _).symm
        _ = eqToHom ((congrArg (fun m : b ⟶ VX =>
                (q.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m)))
              (Limits.pullback.lift_snd bT aVX hagree.symm)).trans
              (congrArg (fun m : b ⟶ VX =>
                (q.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk m)))
                (congrArg (fun z => z.down.as) hl.symm))) ≫ α'.inv :=
            by rw [eqToHom_trans]
        _ = 𝟙 _ ≫ α'.inv :=
            congrArg (· ≫ α'.inv) (glued_eqToHom_self (A := (q.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk (qw ≫ Limits.pullback.snd t i)))))
        _ = α'.inv := CategoryTheory.Category.id_comp _
    have hα : α' = α := by
      have h : α'.symm = α.symm := Iso.ext hαinv.symm
      exact Iso.ext (by simpa using congrArg Iso.inv h)
    rw [hα]

end GluedLeg

end HodgeAtoms
