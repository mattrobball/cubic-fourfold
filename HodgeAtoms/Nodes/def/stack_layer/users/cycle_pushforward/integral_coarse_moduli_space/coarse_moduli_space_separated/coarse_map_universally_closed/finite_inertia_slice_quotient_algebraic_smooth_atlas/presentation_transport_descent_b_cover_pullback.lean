module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
# Cover-level pullback for the descent to a larger big fppf site

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_descent_b`:
for a test point `τ` and its representing space `C` for `a0 × τ`, the presheaf pullback
`W = R.space ×_{h_U'} C.space` of the two source projections is identified only after this
base change to the cover `C`; its projection to `C.space` is smooth, and surjective, on
suitable étale presentations (base changes of the corresponding presentations of
`R.toSource`). No smoothness of `C.toSource` is used or claimed.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open MorphismProperty TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Cover-level base change: the pullback `W = R.space ×_{h_U'} C.space` is an algebraic
space, and for every étale presentation `πC` of `C.space` its projection to `C.space` is
smooth on a suitable étale presentation of `W` factoring through `πC`, and surjective on a
suitable (possibly different) étale presentation of `W` factoring through `πC`. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_descent_b_cover_pullback"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentationTransportDescentB_coverPullback
    (U' Ua V : Scheme.{u}) (𝒳 : StackOver (⊤_ Scheme.{u}))
    (a0 : StackInGroupoids.Hom (schemeStack U') 𝒳.X)
    (pOver : StackOver.Hom
      (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (R : SpaceRep a0 pOver.left)
    (τ : (schemeStack V).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (C : SpaceRep a0 τ)
    (hsmoothR : HoldsViaSome @Smooth R.toSource)
    (hsurjR : HoldsViaSome @Surjective R.toSource)
    (πC : EtalePresentation C.space) :
    IsAlgebraicSpace (pullback R.toSource C.toSource) ∧
    (∃ (πW : EtalePresentation (pullback R.toSource C.toSource)) (e : πW.U ⟶ πC.U),
      Smooth e ∧ yoneda.map e ≫ πC.a =
        πW.a ≫ pullback.snd R.toSource C.toSource) ∧
    (∃ (πW : EtalePresentation (pullback R.toSource C.toSource)) (e : πW.U ⟶ πC.U),
      Surjective e ∧ yoneda.map e ≫ πC.a =
        πW.a ≫ pullback.snd R.toSource C.toSource) := by
  classical
  have hWalg : IsAlgebraicSpace (pullback R.toSource C.toSource) :=
    isAlgebraicSpace_pullback _ _ R.isAlgebraicSpace C.isAlgebraicSpace
      (IsAlgebraicSpace.yoneda_obj U')
  have mk : ∀ (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderBaseChange]
      (πR : EtalePresentation R.space),
      Q (yoneda.preimage (πR.a ≫ R.toSource)) →
      ∃ (πW : EtalePresentation (pullback R.toSource C.toSource)) (e : πW.U ⟶ πC.U),
        Q e ∧
        yoneda.map e ≫ πC.a = πW.a ≫ pullback.snd R.toSource C.toSource := by
    intro Q _ πR hQπR
    set uR : πR.U ⟶ U' := yoneda.preimage (πR.a ≫ R.toSource) with huR
    set uC : πC.U ⟶ U' := yoneda.preimage (πC.a ≫ C.toSource) with huC
    have eR : yoneda.map uR = πR.a ≫ R.toSource := by simp [uR]
    have eC : yoneda.map uC = πC.a ≫ C.toSource := by simp [uC]
    let s : yoneda.obj (pullback uR uC) ⟶ pullback R.toSource C.toSource :=
      pullback.lift (yoneda.map (pullback.fst uR uC) ≫ πR.a)
        (yoneda.map (pullback.snd uR uC) ≫ πC.a)
        (by simp only [Category.assoc, ← eR, ← eC, ← Functor.map_comp,
          pullback.condition])
    let m : pullback (πR.a ≫ R.toSource) (πC.a ≫ C.toSource) ⟶
        pullback R.toSource C.toSource :=
      pullback.map (πR.a ≫ R.toSource) (πC.a ≫ C.toSource) R.toSource C.toSource
        πR.a πC.a (𝟙 _) (by simp) (by simp)
    let isoY : yoneda.obj (pullback uR uC) ≅
        pullback (πR.a ≫ R.toSource) (πC.a ≫ C.toSource) :=
      PreservesPullback.iso yoneda uR uC ≪≫ pullback.congrHom eR eC
    have hsm : s = isoY.hom ≫ m := by
      apply pullback.hom_ext <;> simp [s, isoY, m]
    have key : ∀ (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderComposition]
        [Q.IsStableUnderBaseChange], MorphismProperty.presheaf Q πR.a →
        MorphismProperty.presheaf Q πC.a → MorphismProperty.presheaf Q s := by
      intro Q _ _ hQa hQb
      have : (MorphismProperty.presheaf Q).IsStableUnderBaseChange :=
        relative_isStableUnderBaseChange Q
      rw [hsm, (MorphismProperty.presheaf Q).cancel_left_of_respectsIso]
      exact (MorphismProperty.presheaf Q).pullbackMap hQa hQb (by simp) (by simp)
    have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have hs : EtaleAtlas s :=
      ⟨key @Etale πR.isEtaleAtlas.etale πC.isEtaleAtlas.etale,
        key @Surjective πR.isEtaleAtlas.surjective πC.isEtaleAtlas.surjective⟩
    let πW : EtalePresentation (pullback R.toSource C.toSource) :=
      ⟨pullback uR uC, s, hs⟩
    refine ⟨πW, pullback.snd uR uC, ?_, ?_⟩
    · have hQuR : Q uR := hQπR
      exact Q.pullback_snd _ _ hQuR
    · simp [s, πW]
  obtain ⟨πs, hsmooths⟩ := hsmoothR
  obtain ⟨πq, hsurjq⟩ := hsurjR
  obtain ⟨πW1, e1, hs1, hcompat1⟩ := mk @Smooth πs hsmooths
  obtain ⟨πW2, e2, hs2, hcompat2⟩ := mk @Surjective πq hsurjq
  exact ⟨hWalg, ⟨πW1, e1, hs1, hcompat1⟩, ⟨πW2, e2, hs2, hcompat2⟩⟩

end HodgeAtoms.Stack
