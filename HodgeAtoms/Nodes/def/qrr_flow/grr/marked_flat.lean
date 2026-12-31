module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_chart
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_regular_dm
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public noncomputable section
open TauCeti.AlgebraicGeometry.Spaces

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))


local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

noncomputable def qrrMarkedCancelEquivalence {A C P T : SchPseudofunctor.{0}}
    (E : Bicategory.Equivalence C P) (r : P ⟶ T) (s : C ⟶ T)
    (e : E.hom ≫ r ≅ s) (p : A ⟶ P) :
    p ≫ r ≅ (p ≫ E.inv) ≫ s :=
  let c : (p ≫ E.inv) ≫ E.hom ≅ p :=
    (α_ p E.inv E.hom) ≪≫ Bicategory.whiskerLeftIso p E.counit ≪≫ (ρ_ p)
  Bicategory.whiskerRightIso c.symm r ≪≫ (α_ (p ≫ E.inv) E.hom r) ≪≫
    Bicategory.whiskerLeftIso (p ≫ E.inv) e

theorem qrrMarkedAtlasSyntomic {C T A : Scheme.{0}} {P : SchPseudofunctor.{0}}
    (f : C ⟶ T) (hf : PrestableFamily f)
    (E : Bicategory.Equivalence (schemeStack C).toSchPseudofunctor P)
    (r : P ⟶ (schemeStack T).toSchPseudofunctor) (e : E.hom ≫ r ≅ schemeStackMap f)
    (p : (schemeStack A).toSchPseudofunctor ⟶ P)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p) :
    SyntomicOfRelativeDimension 1
      (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj T)
        (p.vcomp r))) := by
  let q : StackInGroupoids.Hom (schemeStack A) (schemeStack C) := p.vcomp E.inv
  have hq : IsRepresentableWith (HoldsViaSome @Etale) q :=
    (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Etale) E.symm p).mp hp
  let u : A ⟶ C := yoneda.preimage
    (homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj C) q)
  have hu : Etale u := etale_of_isRepresentableWith_etale_schemeStackMap u
    (by rw [show schemeStackMap u = q from schemeStackMap_preimage_homOfStrongTrans q]; exact hq)
  have a : p ≫ r ≅ q ≫ schemeStackMap f := qrrMarkedCancelEquivalence E r _ e p
  have h := (preimage_homOfStrongTrans_eq_of_iso a).trans
    (preimage_homOfStrongTrans_comp_schemeStackMap q f)
  have hs : SyntomicOfRelativeDimension 1 (u ≫ f) :=
    inferInstanceAs (SyntomicOfRelativeDimension (0 + 1) (u ≫ f))
  exact h.symm ▸ hs

theorem qrrMarkedFlat {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    {hM : IsDeligneMumford M(Y,n,β).X}
    (W : StableMapMarkedCotangentPresentation Y n β hM) :
    IsFlatMorphismDMStacks W.π ∧ IsPureRelativeDimensionDMStacks W.π 1 := by
  have syn (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) M(Y,n,β).X)
      (A : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack A) (twoFibreProductStack W.π t))
      (hp : IsRepresentableWith (HoldsViaSome @Etale) p) :
      SyntomicOfRelativeDimension 1
        (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj T)
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} W.π t)))) := by
    obtain ⟨C, f, a, hf, sq⟩ := qrrMarkedSchemeModel W T t
    obtain ⟨cell, he⟩ := sq.exists_lift_isEquivalence
    let L := TauCeti.Stack.twoFiberProduct.lift.{1,0} W.π t a (schemeStackMap f) cell
    let E := @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ L
      (fun ⟨b⟩ => he b)
    exact qrrMarkedAtlasSyntomic f hf E
      (TauCeti.Stack.twoFiberProduct.snd.{1,0} W.π t)
      (TauCeti.Stack.twoFiberProduct.liftCompSnd _ _ _ _ cell) p hp
  refine ⟨fun T t A p hpEt _ => ?_, ?_⟩
  · have : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1
        (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj T)
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} W.π t)))) :=
      syn T t A p hpEt
    infer_instance
  · intro T t
    have hdm : IsDeligneMumford (twoFibreProductStack W.π t) :=
      dmStackFibreProduct_isDeligneMumford W.π t W.hU
        (stableMapDMRealization_dm Y n β).1 (schemeStack_isDeligneMumford T)
    obtain ⟨A0, p0, hp0E, hp0S⟩ := hdm.exists_etale_atlas
    refine ⟨⟨A0, p0, hp0E, hp0S⟩, ?_⟩
    intro A p hpEt _
    have : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1
        (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj T)
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} W.π t)))) :=
      syn T t A p hpEt
    infer_instance

end HodgeAtoms
