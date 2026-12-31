module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.generically_finite_principal_divisor_norm_pushforward.field_helpers
import StacksFrontier.AlgebraicGeometry.PullbackSections.Stalk
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.coeff_q_sub_pullback_principal.generic_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open scoped AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory

/-- Detect the equality of the two original field elements at a common field
point of the normalizations. Compatibility of the objects implies compatibility of their coarse points. -/
theorem ratio_field_of_compatible_objects {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    {W : IntegralClosedSubstack X} {V : IntegralClosedSubstack Y}
    {factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y)}
    (aW : normalizationDatum X W) (aV : normalizationDatum Y V)
    {ψ : substackFunctionField Y V →+* substackFunctionField X W}
    (hψ : SubstackFunctionFieldPullback Y X V W factor ψ) :
    let AW := selectedCoarseDenseAffineOpen X W
    let AV := selectedCoarseDenseAffineOpen Y V
    let BW := selectedCoarseDenseAffineOpen aW.source aW.sourceWhole
    let BV := selectedCoarseDenseAffineOpen aV.source aV.sourceWhole
    letI : AlgebraicGeometry.IsIntegral BW.2.2.1 := (selectedCoarseDenseAffineOpen_properties _ _).2.2
    letI : AlgebraicGeometry.IsIntegral BV.2.2.1 := (selectedCoarseDenseAffineOpen_properties _ _).2.2
    ∀ {F : Type u} [Field F] (pW : Spec (CommRingCat.of F) ⟶ Spec BW.2.2.1.functionField)
      (pV : Spec (CommRingCat.of F) ⟶ Spec BV.2.2.1.functionField)
      (zW : aW.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩)
      (zV : aV.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
      let t := LocallyDiscrete.mk (op (Spec (CommRingCat.of F)))
      let iW := (ClosedSubstack.inclusionOver aW.source aW.sourceWhole.W).left
      let iV := (ClosedSubstack.inclusionOver aV.source aV.sourceWhole.W).left
      Nonempty ((((iW.vcomp aW.nu.left).vcomp factor.left).app t).toFunctor.obj zW ⟶
        ((iV.vcomp aV.nu.left).app t).toFunctor.obj zV) →
      BW.2.2.2.1.app t.as (pW ≫ BW.2.2.1.fromSpecStalk (genericPoint BW.2.2.1)) =
        pt BW.1.left.obj ((BW.2.1.left.app t).toFunctor.obj zW) →
      BV.2.2.2.1.app t.as (pV ≫ BV.2.2.1.fromSpecStalk (genericPoint BV.2.2.1)) =
        pt BV.1.left.obj ((BV.2.1.left.app t).toFunctor.obj zV) →
      ∀ (x : substackFunctionField X W) (y : substackFunctionField Y V),
        pW.appTop ((Scheme.ΓSpecIso BW.2.2.1.functionField).inv (aW.fieldIso x)) =
          pV.appTop ((Scheme.ΓSpecIso BV.2.2.1.functionField).inv (aV.fieldIso y)) →
        x = ψ y := by
  intro AW AV BW BV F _ pW pV zW zV t iW iV hzz hW hV x y heval
  have : AlgebraicGeometry.IsIntegral BW.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties aW.source aW.sourceWhole).2.2
  have : AlgebraicGeometry.IsIntegral BV.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties aV.source aV.sourceWhole).2.2
  obtain ⟨e⟩ := hzz
  obtain ⟨c, _, _, _, ⟨m⟩, _⟩ :=
    (substackFunctionFieldPullback_def Y X V W factor ψ).mp hψ
  obtain ⟨cW, ⟨mW⟩⟩ := coarse_map_of_normalization (Z' := aW.sourceWhole) aW.nu
  obtain ⟨cV, ⟨mV⟩⟩ := coarse_map_of_normalization (Z' := aV.sourceWhole) aV.nu
  refine ratio_field_of_generic_eval aW aV hψ pW pV (c := c) (cW := cW) (cV := cV)
    ⟨m⟩ ⟨mW⟩ ⟨mV⟩ ?_ x y heval
  apply yonedaEquiv.injective
  change c.left.hom.app t.as (cW.hom.app t.as (BW.2.2.2.1.app t.as
      (pW ≫ BW.2.2.1.fromSpecStalk (genericPoint BW.2.2.1)))) =
    cV.hom.app t.as (BV.2.2.2.1.app t.as
      (pV ≫ BV.2.2.1.fromSpecStalk (genericPoint BV.2.2.1)))
  rw [hW, hV]
  let z := ((iW.vcomp aW.nu.left).app t).toFunctor.obj zW
  have h₁ := ((ofPresheafHom c.left.hom).app t).toFunctor.map
    ((mW.app t).toNatTrans.app zW)
  have h₂ := (m.app t).toNatTrans.app z
  have h₃ := (AV.2.1.left.app t).toFunctor.map e
  have h₄ := (mV.app t).toNatTrans.app zV
  have eq₁ := Discrete.eq_of_hom h₁
  have eq₂ := Discrete.eq_of_hom h₂
  have eq₃ := Discrete.eq_of_hom h₃
  have eq₄ := Discrete.eq_of_hom h₄
  exact eq₁.trans (eq₂.trans (eq₃.trans eq₄.symm))

end HodgeAtoms.Stack
