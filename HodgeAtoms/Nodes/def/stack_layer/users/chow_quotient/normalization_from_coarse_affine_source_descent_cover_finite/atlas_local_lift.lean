module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation_iso_over_point
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover_factor_iso
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism `t : h_T ⟶ W` lifts, étale locally on `T`, through a representable étale surjective
`p : h_U ⟶ W`: every point of `T` lies in the image of an étale morphism `v : V ⟶ T` from an
affine scheme with a morphism `u : V ⟶ U` and a 2-isomorphism `t ∘ v ≅ p ∘ u` (Stacks Project,
Tag 04XB, for an étale atlas). -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift"]
theorem exists_affine_etale_lift_through_atlas {W : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) W) (e : T) :
    ∃ (V : Scheme.{u}) (v : V ⟶ T) (u : V ⟶ U), IsAffine V ∧ Etale v ∧ e ∈ Set.range v ∧
      Nonempty ((show (schemeStack V).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
          (HodgeAtoms.schemeStackMap v).vcomp t) ≅
        (show (schemeStack V).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
          (HodgeAtoms.schemeStackMap u).vcomp p)) := by
  obtain ⟨R₁, π₁, hπ₁⟩ := hpEt.2.2 T t
  obtain ⟨R₂, π₂, hπ₂⟩ := hpSurj.2.2 T t
  have hRS : HoldsViaSome @Surjective R₁.toBase :=
    (representation_invariance (P := HoldsViaSome @Surjective) (Or.inr (Or.inl rfl)) R₂ R₁).mp ⟨π₂, hπ₂⟩
  have h₁E : Etale (yoneda.preimage (π₁.a ≫ R₁.toBase)) := hπ₁
  have h₁S : Surjective (yoneda.preimage (π₁.a ≫ R₁.toBase)) :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl))
      R₁.isAlgebraicSpace R₁.toBase).mp hRS π₁
  obtain ⟨xπ, hxπ⟩ := h₁S.surj e
  obtain ⟨R₀, ι, hιOI, hxrange, -⟩ :=
    AlgebraicGeometry.Scheme.exists_affine_mem_range_and_range_subset
      (X := π₁.U) (x := xπ) (U := ⊤) (by simp)
  obtain ⟨yV, hyV⟩ := hxrange
  haveI : IsOpenImmersion ι := hιOI
  haveI : Etale (yoneda.preimage (π₁.a ≫ R₁.toBase)) := h₁E
  obtain ⟨r, _, ⟨iso_diag⟩⟩ :=
    diagonal_chart_cover_factor_iso R₁ (yoneda.map ι ≫ π₁.a)
  have hv : yoneda.preimage ((yoneda.map ι ≫ π₁.a) ≫ R₁.toBase) =
      ι ≫ yoneda.preimage (π₁.a ≫ R₁.toBase) := by
    simp [CategoryTheory.Category.assoc]
  rw [hv] at iso_diag
  have hsu : HodgeAtoms.schemeStackMap
        (yoneda.preimage (homOfStrongTrans (X := yoneda.obj (Spec R₀))
          (Y := yoneda.obj U) r)) =
      Pseudofunctor.ofPresheafMap (homOfStrongTrans (X := yoneda.obj (Spec R₀))
        (Y := yoneda.obj U) r) := by
    show Pseudofunctor.ofPresheafMap
        (yoneda.map (yoneda.preimage (homOfStrongTrans (X := yoneda.obj (Spec R₀))
          (Y := yoneda.obj U) r))) = _
    rw [yoneda.map_preimage]
  have hiso_u : ((HodgeAtoms.schemeStackMap
        (yoneda.preimage (homOfStrongTrans (X := yoneda.obj (Spec R₀))
          (Y := yoneda.obj U) r)) :
        (schemeStack (Spec R₀)).toSchPseudofunctor ⟶
          (schemeStack U).toSchPseudofunctor) ≫ p) ≅ (r ≫ p) := by
    rw [hsu]
    exact @Bicategory.whiskerRightIso _ _
      (schemeStack (Spec R₀)).toSchPseudofunctor (schemeStack U).toSchPseudofunctor
      W.toSchPseudofunctor
      ((Pseudofunctor.ofPresheafMap (homOfStrongTrans (X := yoneda.obj (Spec R₀))
          (Y := yoneda.obj U) r) :
        (schemeStack (Spec R₀)).toSchPseudofunctor ⟶
          (schemeStack U).toSchPseudofunctor)) r
      (mapNatTransHomOfStrongTransIso (X := yoneda.obj (Spec R₀))
        (Y := yoneda.obj U) r)
      (p : (schemeStack U).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
  have he_range : e ∈ Set.range
      (ι ≫ yoneda.preimage (π₁.a ≫ R₁.toBase)) := by
    refine ⟨yV, ?_⟩
    change yoneda.preimage (π₁.a ≫ R₁.toBase) (ι yV) = e
    rw [hyV]
    exact hxπ
  exact ⟨Spec R₀, ι ≫ yoneda.preimage (π₁.a ≫ R₁.toBase),
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj (Spec R₀))
      (Y := yoneda.obj U) r),
    inferInstance, inferInstance, he_range, ⟨iso_diag.trans hiso_u.symm⟩⟩

end HodgeAtoms.Stack
