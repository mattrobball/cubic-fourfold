module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.generic_orbit_point_exhaustion

/-!
# Composites of chosen overlap points

Step 2 of assessment #719 for `generic_orbit`: base changes of two chosen
points of the overlap `U ×_X U` along field homomorphisms into a common
overfield have matching middle projections when the translations of the
source index agree, so as triples in the chart fibre-product presheaf they
compose to a point with the two outer projections.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Composites of chosen overlap points over a common field: given field-valued
points of the overlap realising each index, base changes of two of them with
matching middle projection (the translations of the source index agree by
hypothesis) compose, as triples in the fibre-product presheaf, to a point with
the outer projections. -/
@[blueprint "HodgeAtoms.Stack.genericOrbit_composite_point"]
theorem genericOrbit_composite_point {B : Scheme.{u}} (X : StackOver B)
    (hX : IntegralSubstack.IntegralClosedSubstack X)
    (_hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T),
      hX.W.objects.prop T x)
    {U : Scheme.{u}} [IsAffine U] [IsIntegral U] [Nonempty U]
    (t : StackInGroupoids.Hom (schemeStack U) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) :
    let Uobj : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj U, t, ht⟩
    let hW : IsAlgebraicSpace (chartFibrePresheaf Uobj Uobj) :=
      chartFibrePresheaf_isAlgebraicSpace X.X hX.isDeligneMumford Uobj Uobj
    let hv : IsRepresentableWith (HoldsViaSome @Etale)
        (show (ofAlgSpace ⟨chartFibrePresheaf Uobj Uobj, hW⟩).toSchPseudofunctor ⟶
            X.X.toSchPseudofunctor from
          HodgeAtoms.Stack.ofPresheafHom (chartFibreFst Uobj Uobj) ≫ Uobj.v) :=
      compositionRepresentableEtale _ _
        ((isEtaleSpaceHom_iff _).1 (chartFibreFst_isEtale Uobj Uobj hW)) ht
    let Robj : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor :=
      chartFibreObject hW hv
    let π1 : Robj ⟶ Uobj := chartFibreProj₁ hW hv
    let π2 : Robj ⟶ Uobj := chartFibreProj₂ hW hv
    ∀ (K Ω I : Type u) [Field K] [Field Ω] [Finite I] (τ : K →+* Ω) (i0 : I)
        (e : I → (U.functionField →+* K)),
      (∀ i : I, ∃ α : (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)) ⟶ Robj.V),
        yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π1).hom) =
          Spec.map (CommRingCat.ofHom (e i0)) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U ∧
        yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π2).hom) =
          Spec.map (CommRingCat.ofHom (e i)) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) →
      ∀ (i : I) (σ : K →+* Ω),
        (∀ a : U.functionField, σ (e i0 a) = τ (e i a)) →
        ∀ j : I, ∃ γ : (AlgSpace.ofScheme.obj (Spec (CommRingCat.of Ω)) ⟶ Robj.V),
          yoneda.preimage (γ.hom ≫ (EtaleSiteHom.φ π1).hom) =
            Spec.map (CommRingCat.ofHom (τ.comp (e i0))) ≫
              TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U ∧
          yoneda.preimage (γ.hom ≫ (EtaleSiteHom.φ π2).hom) =
            Spec.map (CommRingCat.ofHom (σ.comp (e j))) ≫
              TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U := by
  intro Uobj hW hv Robj π1 π2 K Ω I _ _ _ τ i0 e hα i σ hσ j
  obtain ⟨αi, hαi1, hαi2⟩ := hα i
  obtain ⟨αj, hαj1, hαj2⟩ := hα j
  -- Base changes of the two chosen points to the common overfield.
  let βi : AlgSpace.ofScheme.obj (Spec (CommRingCat.of Ω)) ⟶ Robj.V :=
    AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom τ)) ≫ αi
  let βj : AlgSpace.ofScheme.obj (Spec (CommRingCat.of Ω)) ⟶ Robj.V :=
    AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom σ)) ≫ αj
  have hβi1 : yoneda.preimage (βi.hom ≫ (EtaleSiteHom.φ π1).hom) =
      Spec.map (CommRingCat.ofHom (τ.comp (e i0))) ≫
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U := by
    rw [yoneda_preimage_ofScheme_map_comp, hαi1]
    exact specMap_comp_fromSpecFunctionField τ (e i0)
  have hβi2 : yoneda.preimage (βi.hom ≫ (EtaleSiteHom.φ π2).hom) =
      Spec.map (CommRingCat.ofHom (τ.comp (e i))) ≫
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U := by
    rw [yoneda_preimage_ofScheme_map_comp, hαi2]
    exact specMap_comp_fromSpecFunctionField τ (e i)
  have hβj1 : yoneda.preimage (βj.hom ≫ (EtaleSiteHom.φ π1).hom) =
      Spec.map (CommRingCat.ofHom (σ.comp (e i0))) ≫
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U := by
    rw [yoneda_preimage_ofScheme_map_comp, hαj1]
    exact specMap_comp_fromSpecFunctionField σ (e i0)
  have hβj2 : yoneda.preimage (βj.hom ≫ (EtaleSiteHom.φ π2).hom) =
      Spec.map (CommRingCat.ofHom (σ.comp (e j))) ≫
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U := by
    rw [yoneda_preimage_ofScheme_map_comp, hαj2]
    exact specMap_comp_fromSpecFunctionField σ (e j)
  -- The underlying algebraic-space projections are the presheaf projections.
  have hφ1 : (EtaleSiteHom.φ π1).hom = chartFibreFst Uobj Uobj := rfl
  have hφ2 : (EtaleSiteHom.φ π2).hom = chartFibreSnd Uobj Uobj := rfl
  -- The element of a projection of a point is the identity composed with the
  -- scheme morphism read off by `yoneda.preimage`.
  have elem : ∀ (β : AlgSpace.ofScheme.obj (Spec (CommRingCat.of Ω)) ⟶ Robj.V)
      (π : Robj ⟶ Uobj) (m : Spec (CommRingCat.of Ω) ⟶ U),
      yoneda.preimage (β.hom ≫ (EtaleSiteHom.φ π).hom) = m →
      (EtaleSiteHom.φ π).hom.app (Opposite.op (Spec (CommRingCat.of Ω)))
          (β.hom.app (Opposite.op (Spec (CommRingCat.of Ω))) (𝟙 _)) =
        𝟙 _ ≫ m := by
    intro β π m hm
    have h1 : β.hom ≫ (EtaleSiteHom.φ π).hom = yoneda.map m := by
      rw [← hm]
      exact (CategoryTheory.Functor.map_preimage yoneda _).symm
    have h2 := congrArg (fun η => η.app (Opposite.op (Spec (CommRingCat.of Ω)))
      (𝟙 (Spec (CommRingCat.of Ω)))) h1
    exact h2
  -- The triples of the two base-changed points over `Spec Ω`.
  let ti := βi.hom.app (Opposite.op (Spec (CommRingCat.of Ω))) (𝟙 _)
  let tj := βj.hom.app (Opposite.op (Spec (CommRingCat.of Ω))) (𝟙 _)
  -- Their middle components agree: both are the canonical generic morphism of
  -- the common composite `σ.comp (e i0) = τ.comp (e i)`.
  have hmid_elem : (chartFibreSnd Uobj Uobj).app
        (Opposite.op (Spec (CommRingCat.of Ω))) ti =
      (chartFibreFst Uobj Uobj).app (Opposite.op (Spec (CommRingCat.of Ω))) tj := by
    show (chartFibreSnd Uobj Uobj).app (Opposite.op (Spec (CommRingCat.of Ω)))
        (βi.hom.app (Opposite.op (Spec (CommRingCat.of Ω))) (𝟙 _)) =
      (chartFibreFst Uobj Uobj).app (Opposite.op (Spec (CommRingCat.of Ω)))
        (βj.hom.app (Opposite.op (Spec (CommRingCat.of Ω))) (𝟙 _))
    rw [← hφ2, ← hφ1]
    have hspec : Spec.map (CommRingCat.ofHom (τ.comp (e i))) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U =
        Spec.map (CommRingCat.ofHom (σ.comp (e i0))) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U :=
      specMap_fromSpecFunctionField_congr (fun a => by
        simp only [RingHom.comp_apply]
        exact (hσ a).symm)
    exact (elem βi π2 _ hβi2).trans
      ((congrArg (fun m => 𝟙 (Spec (CommRingCat.of Ω)) ≫ m) hspec).trans
        (elem βj π1 _ hβj1).symm)
  have hmid : ti.snd = tj.fst := by
    have h' : ti.snd.as = tj.fst.as := hmid_elem
    exact Discrete.ext h'
  -- The composite triple, as a point of the fibre-product presheaf.
  let tcomp : (chartFibrePresheaf Uobj Uobj).obj
      (Opposite.op (Spec (CommRingCat.of Ω))) :=
    ⟨ti.fst, tj.snd, ti.iso ≪≫ (by rw [hmid]; exact tj.iso)⟩
  let γ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of Ω)) ⟶ Robj.V :=
    (AlgSpace.homFromSchemeEquiv _ _).symm tcomp
  refine ⟨γ, ?_, ?_⟩
  · -- First projection: the composite triple's first component is `ti.fst`.
    have hγ : γ ≫ EtaleSiteHom.φ π1 =
        AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom (τ.comp (e i0))) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) := by
      apply (AlgSpace.homFromSchemeEquiv _ _).injective
      rw [AlgSpace.homFromSchemeEquiv_postcomp]
      have hγ0 : AlgSpace.homFromSchemeEquiv (Spec (CommRingCat.of Ω)) Robj.V γ =
          tcomp :=
        Equiv.apply_symm_apply _ _
      rw [hγ0, hφ1]
      have hfst : (chartFibreFst Uobj Uobj).app
            (Opposite.op (Spec (CommRingCat.of Ω))) ti =
          𝟙 _ ≫ (Spec.map (CommRingCat.ofHom (τ.comp (e i0))) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) := by
        rw [← hφ1]
        exact elem βi π1 _ hβi1
      rw [AlgSpace.homFromSchemeEquiv_apply]
      simp only [AlgSpace.ofScheme_map_hom, yoneda_map_app, Category.id_comp]
      exact hfst
    have hhom : γ.hom ≫ (EtaleSiteHom.φ π1).hom =
        yoneda.map (Spec.map (CommRingCat.ofHom (τ.comp (e i0))) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) := by
      rw [← AlgSpace.ofScheme_map_hom, ← hγ]
      rfl
    exact (congrArg yoneda.preimage hhom).trans (by simp)
  · -- Second projection: likewise, from `tj.snd`.
    have hγ : γ ≫ EtaleSiteHom.φ π2 =
        AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom (σ.comp (e j))) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) := by
      apply (AlgSpace.homFromSchemeEquiv _ _).injective
      rw [AlgSpace.homFromSchemeEquiv_postcomp]
      have hγ0 : AlgSpace.homFromSchemeEquiv (Spec (CommRingCat.of Ω)) Robj.V γ =
          tcomp :=
        Equiv.apply_symm_apply _ _
      rw [hγ0, hφ2]
      have hsnd : (chartFibreSnd Uobj Uobj).app
            (Opposite.op (Spec (CommRingCat.of Ω))) tj =
          𝟙 _ ≫ (Spec.map (CommRingCat.ofHom (σ.comp (e j))) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) := by
        rw [← hφ2]
        exact elem βj π2 _ hβj2
      rw [AlgSpace.homFromSchemeEquiv_apply]
      simp only [AlgSpace.ofScheme_map_hom, yoneda_map_app, Category.id_comp]
      exact hsnd
    have hhom : γ.hom ≫ (EtaleSiteHom.φ π2).hom =
        yoneda.map (Spec.map (CommRingCat.ofHom (σ.comp (e j))) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) := by
      rw [← AlgSpace.ofScheme_map_hom, ← hγ]
      rfl
    exact (congrArg yoneda.preimage hhom).trans (by simp)

end HodgeAtoms.Stack
