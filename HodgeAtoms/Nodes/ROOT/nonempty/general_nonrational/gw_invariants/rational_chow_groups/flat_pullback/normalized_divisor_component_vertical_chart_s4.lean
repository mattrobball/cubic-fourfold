module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import Mathlib.RingTheory.Localization.FractionRing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_vertical_dvr_scaling
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_generic_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_represented_value
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.closed_chart_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_atlas_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.component_over_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_substack_atlas_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_symm_stack
import HodgeAtoms.Nodes.«def».stack_layer.openImmersion_presheaf_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private theorem specFractionStalk_square {U V : Scheme.{u}} (θ : U ⟶ V)
    (a : U) (b : V) (h : b = θ a)
    (F : FractionRing (V.presheaf.stalk b) →+* FractionRing (U.presheaf.stalk a))
    (hF : ∀ s : V.presheaf.stalk b, F (algebraMap _ _ s) =
      algebraMap _ _ ((θ.stalkMap a).hom (RingEquiv.cast
        (R := fun t => ↥(V.presheaf.stalk t)) h s))) :
    (Spec.map (CommRingCat.ofHom (algebraMap (U.presheaf.stalk a)
      (FractionRing (U.presheaf.stalk a)))) ≫ U.fromSpecStalk a) ≫ θ =
    Spec.map (CommRingCat.ofHom F) ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (V.presheaf.stalk b) (FractionRing (V.presheaf.stalk b)))) ≫
        V.fromSpecStalk b := by
  subst b
  have hcomp : CommRingCat.ofHom (algebraMap (V.presheaf.stalk (θ a))
      (FractionRing (V.presheaf.stalk (θ a)))) ≫ CommRingCat.ofHom F =
      θ.stalkMap a ≫ CommRingCat.ofHom (algebraMap (U.presheaf.stalk a)
        (FractionRing (U.presheaf.stalk a))) :=
    CommRingCat.hom_ext (RingHom.ext fun s => hF s)
  rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
    ← Category.assoc, ← Spec.map_comp, ← Category.assoc (Spec.map (CommRingCat.ofHom F)),
    ← Spec.map_comp]
  exact congrArg (fun φ : V.presheaf.stalk (θ a) ⟶
      CommRingCat.of (FractionRing (U.presheaf.stalk a)) =>
    Spec.map φ ≫ V.fromSpecStalk (θ a)) hcomp.symm

/-- Evaluate the modifications on each test scheme. Full faithfulness lifts the
comparison through the target inclusion, and the coarse fibres are discrete. -/
private theorem coarseChart_square
    {X X' Y Y' : StackInGroupoids.{u}} {U V T S : Scheme.{u}}
    {M P : Scheme.{u}ᵒᵖ ⥤ Type u}
    (ι : X'.Hom X) (κ : Y'.Hom Y) (g : X.Hom Y')
    (hκ : ∀ b : Scheme.{u}ᵒᵖ, (κ.app ⟨b⟩).toFunctor.FullyFaithful)
    (π : X'.toSchPseudofunctor.StrongTrans (Pseudofunctor.ofPresheaf.{u+1} M))
    (σ : Y'.toSchPseudofunctor.StrongTrans (Pseudofunctor.ofPresheaf.{u+1} P))
    (c : M ⟶ P) (hc : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π.vcomp (HodgeAtoms.Stack.ofPresheafHom c)) ((ι.vcomp g).vcomp σ)))
    (p : (schemeStack U).Hom X) (q : (schemeStack V).Hom Y)
    (p' : (schemeStack U).Hom X') (q' : (schemeStack V).Hom Y')
    (hp : Nonempty (Pseudofunctor.StrongTrans.Modification (p'.vcomp ι) p))
    (hq : Nonempty (Pseudofunctor.StrongTrans.Modification (q'.vcomp κ) q))
    (θ : U ⟶ V) (hθ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (p.vcomp (g.vcomp κ)) ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map θ)).vcomp q)))
    (a : T ⟶ U) (b : S ⟶ V) (d : T ⟶ S) (hd : a ≫ θ = d ≫ b)
    (e : yoneda.obj T ⟶ M) (f : yoneda.obj S ⟶ P)
    (he : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp (p'.vcomp π))
      (HodgeAtoms.Stack.ofPresheafHom e)))
    (hf : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map b)).vcomp (q'.vcomp σ))
      (HodgeAtoms.Stack.ofPresheafHom f))) :
    e ≫ c = yoneda.map d ≫ f := by
  obtain ⟨mc⟩ := hc
  obtain ⟨mp⟩ := hp
  obtain ⟨mq⟩ := nonempty_modification_symm_stack hq
  obtain ⟨mθ⟩ := hθ
  obtain ⟨me⟩ := he
  obtain ⟨mf⟩ := hf
  ext R t
  let r : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨R⟩
  let u₀ : (Pseudofunctor.ofPresheaf.{u+1} (yoneda.obj U)).obj r := ⟨⟨t ≫ a⟩⟩
  let v₀ : (Pseudofunctor.ofPresheaf.{u+1} (yoneda.obj V)).obj r := ⟨⟨(t ≫ d) ≫ b⟩⟩
  let x := (p'.app r).toFunctor.obj u₀
  let y := (q'.app r).toFunctor.obj v₀
  have htv : ((t ≫ a) ≫ θ) = (t ≫ d) ≫ b := by rw [Category.assoc, hd, Category.assoc]
  have ht : (κ.app r).toFunctor.obj ((g.app r).toFunctor.obj ((p.app r).toFunctor.obj u₀)) ⟶
      (q.app r).toFunctor.obj v₀ := by
    have hv : v₀ = (show (Pseudofunctor.ofPresheaf.{u+1} (yoneda.obj V)).obj r from
        ⟨⟨(t ≫ a) ≫ θ⟩⟩) := by rw [htv]
    rw [hv]
    exact (mθ.app r).toNatTrans.app u₀
  let l := (g.app r).toFunctor.obj ((ι.app r).toFunctor.obj x)
  let m : l ⟶ y := (hκ R).preimage
    ((κ.app r).toFunctor.map ((g.app r).toFunctor.map ((mp.app r).toNatTrans.app u₀)) ≫
      ht ≫ (mq.app r).toNatTrans.app v₀)
  have h₁ := Pseudofunctor.ofPresheaf.eq_of_hom (P := M) (X := R)
    ((me.app r).toNatTrans.app ⟨⟨t⟩⟩)
  have h₂ := Pseudofunctor.ofPresheaf.eq_of_hom (P := P) (X := R)
    ((mc.app r).toNatTrans.app x)
  have h₃ := Pseudofunctor.ofPresheaf.eq_of_hom (P := P) (X := R)
    ((σ.app r).toFunctor.map m)
  have h₄ := Pseudofunctor.ofPresheaf.eq_of_hom (P := P) (X := R)
    ((mf.app r).toNatTrans.app ⟨⟨t ≫ d⟩⟩)
  exact (congrArg (c.app R) h₁.symm).trans (h₂.trans (h₃.trans h₄))

/-- Test a field-valued map on affine sections and then use fraction ring extensionality. -/
private theorem affineGenericEvaluation {L : Type u} [Field L]
    {A : Scheme.{u}} [AlgebraicGeometry.IsIntegral A] [IsAffine A]
    (e : Spec (.of L) ⟶ A) [IsDominant e] (ρ : A.functionField →+* L)
    (hρ : ∀ r : Γ(A, ⊤), ρ (A.germToFunctionField ⊤ r) =
      (Scheme.ΓSpecIso (.of L)).hom (e.appTop r)) (x : A.functionField) :
    ((Scheme.ΓSpecIso (.of L)).inv ≫ (Spec (.of L)).germToFunctionField ⊤).hom (ρ x) =
      e.functionFieldMap x := by
  let ι : L →+* (Spec (.of L)).functionField :=
    ((Scheme.ΓSpecIso (.of L)).inv ≫ (Spec (.of L)).germToFunctionField ⊤).hom
  let : IsFractionRing Γ(A, ⊤) A.functionField :=
    functionField_isFractionRing_of_isAffineOpen A ⊤ (isAffineOpen_top A)
  have he : ι.comp ρ = e.functionFieldMap.hom := by
    apply IsFractionRing.ringHom_ext (A := Γ(A, ⊤))
    intro r
    show ι (ρ (A.germToFunctionField ⊤ r)) = e.functionFieldMap (A.germToFunctionField ⊤ r)
    rw [hρ]
    have hcancel : ι ((Scheme.ΓSpecIso (.of L)).hom (e.appTop r)) =
        (Spec (.of L)).germToFunctionField ⊤ (e.appTop r) := by
      change (Spec (.of L)).germToFunctionField ⊤
        (((Scheme.ΓSpecIso (.of L)).hom ≫ (Scheme.ΓSpecIso (.of L)).inv) (e.appTop r)) = _
      rw [Iso.hom_inv_id]
      rfl
    refine hcancel.trans (Eq.trans ?_
      (ConcreteCategory.congr_hom (e.germToFunctionField_functionFieldMap ⊤) r).symm)
    change (Spec (.of L)).presheaf.germ ⊤ (genericPoint _) trivial
        ((e.app ⊤ ≫ (Spec (.of L)).presheaf.map (eqToHom (by simp))) r) =
      (Spec (.of L)).presheaf.germ (e ⁻¹ᵁ ⊤) (genericPoint _) trivial (e.app ⊤ r)
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  exact DFunLike.congr_fun he x

private theorem commonOpen_evaluation
    {A B C : Scheme.{u}} [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]
    [AlgebraicGeometry.IsIntegral C] [IsAffine A] [IsAffine B]
    {L K : Type u} [Field L] [Field K] (F : K →+* L)
    (e : Spec (.of L) ⟶ A) [IsDominant e] (f : Spec (.of K) ⟶ B)
    (ρ : A.functionField →+* L) (τ : B.functionField →+* K)
    (hρ : ∀ r : Γ(A, ⊤), ρ (A.germToFunctionField ⊤ r) =
      (Scheme.ΓSpecIso (.of L)).hom (e.appTop r))
    (hτ : ∀ r : Γ(B, ⊤), τ (B.germToFunctionField ⊤ r) =
      (Scheme.ΓSpecIso (.of K)).hom (f.appTop r))
    (i : C ⟶ A) (j : C ⟶ B) [IsOpenImmersion i] [IsDominant i] [IsDominant j]
    {P : Scheme.{u}ᵒᵖ ⥤ Type u} (a : yoneda.obj A ⟶ P) (b : yoneda.obj B ⟶ P)
    (hb : (@IsOpenImmersion).presheaf b)
    (hc : yoneda.map i ≫ a = yoneda.map j ≫ b)
    (he : yoneda.map e ≫ a = yoneda.map (Spec.map (CommRingCat.ofHom F) ≫ f) ≫ b)
    (x : B.functionField) (y : A.functionField)
    (hxy : i.functionFieldMap y = j.functionFieldMap x) :
    F (τ x) = ρ y := by
  have hr : Set.range e ⊆ Set.range i := by
    rintro _ ⟨t, rfl⟩
    rw [Subsingleton.elim t (genericPoint (Spec (.of L))), e.genericPoint_eq_of_isDominant]
    exact ⟨genericPoint C, i.genericPoint_eq_of_isDominant⟩
  let l := IsOpenImmersion.lift i e hr
  have hi : l ≫ i = e := IsOpenImmersion.lift_fac i e hr
  have hj : l ≫ j = Spec.map (CommRingCat.ofHom F) ≫ f := by
    apply openImmersion_presheaf_cancel hb
    rw [Functor.map_comp, Category.assoc, ← hc, ← Category.assoc, ← Functor.map_comp, hi, he]
  have : IsDominant (l ≫ i) := hi.symm ▸ (inferInstance : IsDominant e)
  have : IsDominant l := IsDominant.of_comp_of_isOpenImmersion l i
  have hFτ : ∀ r : Γ(B, ⊤), (F.comp τ) (B.germToFunctionField ⊤ r) =
      (Scheme.ΓSpecIso (.of L)).hom ((l ≫ j).appTop r) := by
    intro r
    show F (τ (B.germToFunctionField ⊤ r)) = _
    rw [hτ, hj, Scheme.Hom.comp_appTop]
    exact (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom F)) (f.appTop r)).symm
  let ι : L →+* (Spec (.of L)).functionField :=
    ((Scheme.ΓSpecIso (.of L)).inv ≫ (Spec (.of L)).germToFunctionField ⊤).hom
  apply ι.injective
  have hρ' : ∀ r : Γ(A, ⊤), ρ (A.germToFunctionField ⊤ r) =
      (Scheme.ΓSpecIso (.of L)).hom ((l ≫ i).appTop r) := by rw [hi]; exact hρ
  calc
    ι (F (τ x)) = (l ≫ j).functionFieldMap x :=
      affineGenericEvaluation (l ≫ j) (F.comp τ) hFτ x
    _ = l.functionFieldMap (j.functionFieldMap x) :=
      ConcreteCategory.congr_hom (Scheme.Hom.functionFieldMap_comp l j) x
    _ = l.functionFieldMap (i.functionFieldMap y) := congrArg l.functionFieldMap hxy.symm
    _ = (l ≫ i).functionFieldMap y :=
      (ConcreteCategory.congr_hom (Scheme.Hom.functionFieldMap_comp l i) y).symm
    _ = ι (ρ y) := (affineGenericEvaluation (l ≫ i) ρ hρ' y).symm

/-- Step S4 of flat_pullback_normalized_divisor_component_vertical_chart: the chart pullbacks agree through the stalk map, by transporting represented rational functions along g using that psi is the pullback along g. -/
@[blueprint "flat_pullback_normalized_divisor_component_vertical_chart_s4"]
theorem flat_pullback_normalized_divisor_component_vertical_chart_s4
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f W Z)
    (N : normalizationDatum X Z)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (g : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hg : Nonempty
      ((g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫ ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left))
    (ψ : substackFunctionField ν.source ν.sourceWhole →+*
      substackFunctionField N.source N.sourceWhole)
    (hψ : StackFunctionFieldPullback ν.source N.source ν.sourceWhole N.sourceWhole g ψ)
    (E : IntegralClosedSubstack N.source)
    (hE : E.dimension = if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥)
    (D : IntegralClosedSubstack ν.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
    (hcont : IsContainedInInverseImage
      ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) D.W
      (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (hmin : ∀ V : ClosedSubstack ν.source.X, V ≤ D.W → V ≠ D.W →
      ¬ IsContainedInInverseImage
        ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) V
        (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (V : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack V) ν.source.X)
    (hqEt : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hqSurj : IsRepresentableWith (HoldsViaSome @Surjective) q)
    (θ : U ⟶ V)
    (r : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) q))
    (heθ : (r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) q) ≅
      schemeStackMap θ)
    (hcompatθ : (r ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) q ≫ (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left))) ≅
      (r ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) q ≫ q)))
    (hpr : p = r.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) q))
    (ZU : Scheme.{u}) (jU : ZU ⟶ U) (zU : ZU)
    (ZV : Scheme.{u}) (jV : ZV ⟶ V) (zV : ZV) (hzVeq : jV zV = θ (jU zU))
    (φst' : V.presheaf.stalk (jV zV) →+* U.presheaf.stalk (jU zU))
    (hφst' : ∀ s : V.presheaf.stalk (jV zV),
      φst' s = (θ.stalkMap (jU zU)).hom
        (RingEquiv.cast (R := fun t => ↥(V.presheaf.stalk t)) hzVeq s))
    : ∀ (F : FractionRing (V.presheaf.stalk (jV zV)) →+*
        FractionRing (U.presheaf.stalk (jU zU))),
      (∀ z : V.presheaf.stalk (jV zV),
        F (algebraMap _ _ z) = algebraMap _ _ (φst' z)) →
      ∀ x : substackFunctionField ν.source ν.sourceWhole,
        F (chartRationalPullback Y W ν V q hqEt hqSurj (jV zV) x) =
          chartRationalPullback X Z N U p hpEt hpSurj (jU zU) (ψ x) := by
  intro F hF x
  let A := selectedCoarseDenseAffineOpen N.source N.sourceWhole
  let B := selectedCoarseDenseAffineOpen ν.source ν.sourceWhole
  let : AlgebraicGeometry.IsIntegral A.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
  let : AlgebraicGeometry.IsIntegral B.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties ν.source ν.sourceWhole).2.2
  let : IsAffine A.2.2.1 := (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).1
  let : IsAffine B.2.2.1 := (selectedCoarseDenseAffineOpen_properties ν.source ν.sourceWhole).1
  let : IsDomain (U.presheaf.stalk (jU zU)) := (N.normal U p hpEt hpSurj).isDomain_stalk _
  let : IsDomain (V.presheaf.stalk (jV zV)) := (ν.normal V q hqEt hqSurj).isDomain_stalk _
  rw [stackFunctionFieldPullback_eq_substack, substackFunctionFieldPullback_def] at hψ
  obtain ⟨c, C, i, j, hc, hij, hi, _, hC, hdi, hdj, hfield⟩ := hψ
  obtain ⟨p', e, he, hp, hep, hρ⟩ :=
    chartRationalPullback_genericMap_spec X Z N U p hpEt hpSurj (jU zU)
  obtain ⟨q', e', he', hq, heq, hτ⟩ :=
    chartRationalPullback_genericMap_spec Y W ν V q hqEt hqSurj (jV zV)
  let ι := (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left
  let κ := (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left
  have hθ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (p.vcomp (g.left.vcomp κ)) ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map θ)).vcomp q)) := by
    rw [hpr]
    rw [schemeStackMap_def] at heθ
    let s := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (g.left ≫ κ) q
    let t := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (g.left ≫ κ) q
    exact ⟨(Pseudofunctor.StrongTrans.associator r s (g.left ≫ κ)).hom.as.vcomp
      (hcompatθ.hom.as.vcomp ((Pseudofunctor.StrongTrans.associator r t q).inv.as.vcomp
        (Pseudofunctor.StrongTrans.whiskerRight heθ.hom q).as))⟩
  let a := Spec.map (CommRingCat.ofHom (algebraMap (U.presheaf.stalk (jU zU))
    (FractionRing (U.presheaf.stalk (jU zU))))) ≫ U.fromSpecStalk (jU zU)
  let b := Spec.map (CommRingCat.ofHom (algebraMap (V.presheaf.stalk (jV zV))
    (FractionRing (V.presheaf.stalk (jV zV))))) ≫ V.fromSpecStalk (jV zV)
  let d := Spec.map (CommRingCat.ofHom F)
  have hd' : a ≫ θ = d ≫ b :=
    specFractionStalk_square θ (jU zU) (jV zV) hzVeq F (fun s => by rw [hF, hφst'])
  have hcomm : yoneda.map e ≫ A.2.2.2.1 ≫ c.left.hom =
      yoneda.map (d ≫ e') ≫ B.2.2.2.1 := by
    rw [← Category.assoc, Functor.map_comp, Category.assoc (yoneda.map d)]
    exact coarseChart_square ι κ g.left
      (closedSubstack_inclusionOver_fullyFaithful ν.source ν.sourceWhole.W)
      A.2.1.left B.2.1.left c.left.hom hc p q p' q' hp hq θ hθ a b d hd'
      (yoneda.map e ≫ A.2.2.2.1) (yoneda.map e' ≫ B.2.2.2.1) hep heq
  exact commonOpen_evaluation F e e'
    (chartRationalPullback X Z N U p hpEt hpSurj (jU zU))
    (chartRationalPullback Y W ν V q hqEt hqSurj (jV zV)) hρ hτ i j
    (A.2.2.2.1 ≫ c.left.hom) B.2.2.2.1 B.2.2.2.2.2.2.2.2.2.1 hij hcomm x (ψ x) (hfield x)

end HodgeAtoms.Stack
