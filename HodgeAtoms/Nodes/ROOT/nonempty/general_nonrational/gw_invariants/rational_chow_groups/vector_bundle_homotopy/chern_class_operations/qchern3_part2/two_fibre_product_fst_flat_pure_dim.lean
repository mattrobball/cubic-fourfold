module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import Mathlib.NumberTheory.NumberField.Basic
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport.api.comp_section

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open scoped Pseudofunctor.StrongTrans Bicategory

attribute [local instance] CategoryTheory.uliftCategory

/-- The pasting comparison `(P ×_Y Y') ×_P h_T ⟶ Y' ×_Y h_T` for a test map
`t : h_T ⟶ P`: swap, then TauCeti's pasting map `pullbackRightPullbackFst`, then swap.
Its components are equivalences. -/
private def pastingMap {P Y Y' : SchPseudofunctor.{u}} (pL : P ⟶ Y) (gL : Y' ⟶ Y)
    {T : Scheme.{u}} (t : (schemeStack T).toSchPseudofunctor ⟶ P) :
    TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL) t ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} gL (t ≫ pL) :=
  (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _ ≫
    TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} pL gL t) ≫
    TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _

/-- Fibrewise equivalence of the pasting comparison. -/
private theorem pastingMap_isEquivalence_app {P Y Y' : SchPseudofunctor.{u}}
    (pL : P ⟶ Y) (gL : Y' ⟶ Y) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ P) (b : Scheme.{u}ᵒᵖ) :
    ((pastingMap pL gL t).app ⟨b⟩).toFunctor.IsEquivalence := by
  unfold pastingMap
  show (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _).app ⟨b⟩).toFunctor ⋙
      ((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} pL gL t).app
        ⟨b⟩).toFunctor ⋙
      ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _).app ⟨b⟩).toFunctor).IsEquivalence
  infer_instance

/-- The pasting comparison composed with the second projection to `h_T` is the
second projection of `(P ×_Y Y') ×_P h_T`. -/
private def pastingMap_comp_snd {P Y Y' : SchPseudofunctor.{u}}
    (pL : P ⟶ Y) (gL : Y' ⟶ Y) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ P) :
    pastingMap pL gL t ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} gL (t ≫ pL) ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL) t :=
  (α_ _ _ _) ≪≫
    Bicategory.whiskerLeftIso _
      (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} (t ≫ pL) gL) ≪≫
    (α_ _ _ _) ≪≫
    Bicategory.whiskerLeftIso _
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (t ≫ pL) gL _ _ _) ≪≫
    TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} _ _

/-- Isomorphic strong transformations `h_U ⟶ h_T` induce the same scheme map. -/
private theorem schemeMap_eq_of_iso {U T : Scheme.{u}}
    {φ ψ : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U) ⟶
      Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)}
    (e : φ ≅ ψ) :
    yoneda.preimage (homOfStrongTrans φ) = yoneda.preimage (homOfStrongTrans ψ) :=
  congrArg yoneda.preimage (homOfStrongTrans_functorial.2.2 e)

/-- Representability with a property is preserved by postcomposition with the
pasting comparison. -/
private theorem isRepresentableWith_pastingMap_comp {P Y Y' Q : SchPseudofunctor.{u}}
    (pL : P ⟶ Y) (gL : Y' ⟶ Y) (hY' : IsGroupoidValued Y') {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ P)
    (a : Q ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL) t)
    {Pprop : BaseHomProperty.{u}} (ha : IsRepresentableWith Pprop a) :
    IsRepresentableWith Pprop (a ≫ pastingMap pL gL t) := by
  haveI : ∀ b, ((pastingMap pL gL t).app b).toFunctor.IsEquivalence :=
    fun b => pastingMap_isEquivalence_app pL gL t b.as
  refine isRepresentableWith_comp_of_section Pprop a (pastingMap pL gL t)
    (pastingMap pL gL t).equivalenceOfIsEquivalence.inv ?_
    (pastingMap pL gL t).equivalenceOfIsEquivalence.counit ?_ ha
  · intro b
    haveI := pastingMap_isEquivalence_app pL gL t b
    exact ⟨inferInstance, inferInstance⟩
  · intro S
    haveI := hY' S
    infer_instance

/-- Representability with a property is preserved by postcomposition with the
quasi-inverse of the pasting comparison. -/
private theorem isRepresentableWith_pastingMapInv_comp {P Y Y' Q : SchPseudofunctor.{u}}
    (pL : P ⟶ Y) (gL : Y' ⟶ Y) (hP : IsGroupoidValued P) (hY' : IsGroupoidValued Y')
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ P)
    (a : Q ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} gL (t ≫ pL))
    [∀ b, ((pastingMap pL gL t).app b).toFunctor.IsEquivalence]
    {Pprop : BaseHomProperty.{u}} (ha : IsRepresentableWith Pprop a) :
    IsRepresentableWith Pprop
      (a ≫ (pastingMap pL gL t).equivalenceOfIsEquivalence.inv) := by
  haveI : ∀ b, ((pastingMap pL gL t).app b).toFunctor.IsEquivalence :=
    fun b => pastingMap_isEquivalence_app pL gL t b.as
  refine isRepresentableWith_comp_of_section Pprop a
    (pastingMap pL gL t).equivalenceOfIsEquivalence.inv
    (pastingMap pL gL t).equivalenceOfIsEquivalence.hom ?_
    (pastingMap pL gL t).equivalenceOfIsEquivalence.unit.symm ?_ ha
  · intro b
    haveI := pastingMap_isEquivalence_app pL gL t b
    rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
    show (((pastingMap pL gL t).app ⟨b⟩).toFunctor.inv.Full ∧
      ((pastingMap pL gL t).app ⟨b⟩).toFunctor.inv.Faithful)
    exact ⟨inferInstance, inferInstance⟩
  · intro S
    haveI := hP S
    haveI := hY' S
    infer_instance

/-- The scheme map underlying `a` followed by the second projection from
`(P ×_Y Y') ×_P h_T` equals that from `a` transported along the pasting
comparison followed by the second projection from `Y' ×_Y h_T`. -/
private theorem pasting_snd_schemeMap_eq {P Y Y' : SchPseudofunctor.{u}}
    (pL : P ⟶ Y) (gL : Y' ⟶ Y) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ P) {U : Scheme.{u}}
    (a : (schemeStack U).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL) t) :
    yoneda.preimage (homOfStrongTrans
        (a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL) t))) =
      yoneda.preimage (homOfStrongTrans
        ((a ≫ pastingMap pL gL t).vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} gL (t.vcomp pL)))) :=
  schemeMap_eq_of_iso
    (Bicategory.whiskerLeftIso a (pastingMap_comp_snd pL gL t).symm ≪≫
      (α_ _ _ _).symm)

/-- The flatness test for `gL` applied to a test atlas transported along the
pasting comparison. -/
private theorem flat_pastingMap_apply {P Y Y' : SchPseudofunctor.{u}}
    (pL : P ⟶ Y) (gL : Y' ⟶ Y) (hg : IsFlatMorphismDMStacks gL) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ P) {U : Scheme.{u}}
    (a : (schemeStack U).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL) t)
    (haE : IsRepresentableWith (HoldsViaSome @Etale) (a ≫ pastingMap pL gL t))
    (haS : IsRepresentableWith (HoldsViaSome @Surjective) (a ≫ pastingMap pL gL t)) :
    Flat (yoneda.preimage (homOfStrongTrans
      ((a ≫ pastingMap pL gL t).vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} gL (t.vcomp pL))))) :=
  hg T (t.vcomp pL) U (a ≫ pastingMap pL gL t) haE haS

/-- Flatness of the first projection of a 2-fibre product of pseudofunctors,
by transporting test atlases along the pasting comparison. -/
private theorem isFlat_fst_pastingMap {P Y Y' : SchPseudofunctor.{u}}
    (pL : P ⟶ Y) (gL : Y' ⟶ Y) (hY' : IsGroupoidValued Y')
    (hg : IsFlatMorphismDMStacks gL) :
    IsFlatMorphismDMStacks
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL) := by
  intro T t U a haE haS
  have haE' := isRepresentableWith_pastingMap_comp pL gL hY' t a haE
  have haS' := isRepresentableWith_pastingMap_comp pL gL hY' t a haS
  rw [pasting_snd_schemeMap_eq pL gL t a]
  exact flat_pastingMap_apply pL gL hg t a haE' haS'

/-- Flatness of the first projection, by transporting test atlases along the
pasting comparison. -/
private theorem twoFibreProductFst_isFlat_aux
    {K : Type u} [Field K]
    {Y Y' P : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsDeligneMumford Y'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (g : StackOver.Hom Y' Y) (p : StackOver.Hom P Y)
    (hg : IsFlatMorphismDMStacks g.left) :
    IsFlatMorphismDMStacks (StackOver.twoFibreProductFst p g).left :=
  isFlat_fst_pastingMap p.left g.left (fun S => Y'.X.isGroupoid S) hg

/-- An étale surjective scheme atlas for `Y' ×_Y h_T` transported along the
quasi-inverse of the pasting comparison gives one for `(P ×_Y Y') ×_P h_T`. -/
private theorem exists_atlas_fst_pastingMap {P Y Y' : SchPseudofunctor.{u}}
    (pL : P ⟶ Y) (gL : Y' ⟶ Y) (hP : IsGroupoidValued P) (hY' : IsGroupoidValued Y')
    (n : ℕ) (hgn : IsPureRelativeDimensionDMStacks gL n) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ P) :
    ∃ (U : Scheme.{u})
      (p : (schemeStack U).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL) t),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p := by
  obtain ⟨U0, p0, hp0E, hp0S⟩ := (hgn T (t.vcomp pL)).1
  haveI : ∀ b, ((pastingMap pL gL t).app b).toFunctor.IsEquivalence :=
    fun b => pastingMap_isEquivalence_app pL gL t b.as
  exact ⟨U0, p0 ≫ (pastingMap pL gL t).equivalenceOfIsEquivalence.inv,
    isRepresentableWith_pastingMapInv_comp pL gL hP hY' t p0 hp0E,
    isRepresentableWith_pastingMapInv_comp pL gL hP hY' t p0 hp0S⟩

/-- The pure-relative-dimension test for `gL` applied to a test atlas
transported along the pasting comparison. -/
private theorem pure_pastingMap_apply {P Y Y' : SchPseudofunctor.{u}}
    (pL : P ⟶ Y) (gL : Y' ⟶ Y) (n : ℕ)
    (hgn : IsPureRelativeDimensionDMStacks gL n) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ P) {U : Scheme.{u}}
    (a : (schemeStack U).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL) t)
    (haE : IsRepresentableWith (HoldsViaSome @Etale) (a ≫ pastingMap pL gL t))
    (haS : IsRepresentableWith (HoldsViaSome @Surjective) (a ≫ pastingMap pL gL t)) :
    PureRelativeDimension n (yoneda.preimage (homOfStrongTrans
      ((a ≫ pastingMap pL gL t).vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} gL (t.vcomp pL))))) :=
  (hgn T (t.vcomp pL)).2 U (a ≫ pastingMap pL gL t) haE haS

/-- Pure relative dimension of the first projection of a 2-fibre product of
pseudofunctors, by transporting test atlases along the pasting comparison
and its quasi-inverse. -/
private theorem isPure_fst_pastingMap {P Y Y' : SchPseudofunctor.{u}}
    (pL : P ⟶ Y) (gL : Y' ⟶ Y) (hP : IsGroupoidValued P) (hY' : IsGroupoidValued Y')
    (n : ℕ) (hgn : IsPureRelativeDimensionDMStacks gL n) :
    IsPureRelativeDimensionDMStacks
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL) n := by
  intro T t
  refine ⟨exists_atlas_fst_pastingMap pL gL hP hY' n hgn t, ?_⟩
  intro U a haE haS
  have haE' := isRepresentableWith_pastingMap_comp pL gL hY' t a haE
  have haS' := isRepresentableWith_pastingMap_comp pL gL hY' t a haS
  rw [pasting_snd_schemeMap_eq pL gL t a]
  exact pure_pastingMap_apply pL gL n hgn t a haE' haS'

/-- Pure relative dimension of the first projection, by transporting test
atlases along the pasting comparison and its quasi-inverse. -/
private theorem twoFibreProductFst_isPure_aux
    {K : Type u} [Field K]
    {Y Y' P : StackOver (Spec (CommRingCat.of K))}
    (hP : IsDeligneMumford P.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (hY' : IsDeligneMumford Y'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (g : StackOver.Hom Y' Y) (p : StackOver.Hom P Y) (n : ℕ)
    (hgn : IsPureRelativeDimensionDMStacks g.left n) :
    IsPureRelativeDimensionDMStacks (StackOver.twoFibreProductFst p g).left n :=
  isPure_fst_pastingMap p.left g.left (fun S => P.X.isGroupoid S)
    (fun S => Y'.X.isGroupoid S) n hgn

/-- The first projection of the canonical 2-fibre product is flat of pure
relative dimension `n` when the second map is: it is the base change of `g`
along `p`. This is a missing lemma for the transport child
`cyclePushforward_flatPullback_equiv_transport`; see its node. -/
@[blueprint "two_fibre_product_fst_flat_pure_dim"]
theorem twoFibreProductFst_flat_pureDimension_of_isTwoCartesian
    {K : Type u} [Field K]
    {Y Y' P : StackOver (Spec (CommRingCat.of K))}
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (hP : IsDeligneMumford P.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (g : StackOver.Hom Y' Y) (p : StackOver.Hom P Y)
    (hg : IsFlatMorphismDMStacks g.left) (n : ℕ)
    (hgn : IsPureRelativeDimensionDMStacks g.left n) :
    IsFlatMorphismDMStacks (StackOver.twoFibreProductFst p g).left ∧
      IsPureRelativeDimensionDMStacks (StackOver.twoFibreProductFst p g).left n := by
  exact ⟨twoFibreProductFst_isFlat_aux hY' g p hg,
    twoFibreProductFst_isPure_aux hP hY' g p n hgn⟩

end HodgeAtoms.Stack
