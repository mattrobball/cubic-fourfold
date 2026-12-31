module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with

public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child3.representable_implies_atlas
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces

open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A scheme morphism satisfying a base-change stable property induces a
representable stack morphism satisfying that property on some presentation. -/
theorem schemeStackMap_of_stableUnderBaseChange (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] {Y X : Scheme.{u}} (r : Y ⟶ X) (hr : P r) :
    IsRepresentableWith (HoldsViaSome P) (schemeStackMap r) := by
  have hgpd : ∀ W : Scheme.{u}, IsGroupoidValued (schemeStack W).toSchPseudofunctor :=
    fun W T => isGroupoid (yoneda.obj W) T
  refine ⟨hgpd Y, hgpd X, fun T t => ?_⟩
  let g : T ⟶ X := yoneda.preimage (homOfStrongTrans t)
  have hg : yoneda.map g = homOfStrongTrans t := yoneda.map_preimage _
  have hr_hom : homOfStrongTrans (schemeStackMap r) = yoneda.map r := by
    ext b x
    rfl
  have hp : IsPullback (yoneda.map (Limits.pullback.fst r g))
      (yoneda.map (Limits.pullback.snd r g))
      (homOfStrongTrans (schemeStackMap r)) (homOfStrongTrans t) := by
    rw [hr_hom, ← hg]
    exact (IsPullback.of_hasPullback r g).map yoneda
  obtain ⟨R, he, htoBase⟩ := exists_spaceRep_toBase_eq
    (X := AlgSpace.ofScheme.obj Y) (Y := AlgSpace.ofScheme.obj X)
    (m := schemeStackMap r) (t := t)
    (IsAlgebraicSpace.yoneda_obj (Limits.pullback r g)) hp
  let e : yoneda.obj (Limits.pullback r g) ≅ R.space := (eqToIso he).symm
  let π : EtalePresentation R.space :=
    ⟨Limits.pullback r g, e.hom, (EtaleAtlas.of_isIso (𝟙 _)).comp_iso e⟩
  refine ⟨R, π, ?_⟩
  have hcomp : π.a ≫ R.toBase = yoneda.map (Limits.pullback.snd r g) := by
    rw [htoBase]
    simp [π, e]
  change P (yoneda.preimage (π.a ≫ R.toBase))
  rw [hcomp, yoneda.preimage_map]
  exact MorphismProperty.pullback_snd r g hr

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

variable {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
local notation "S" => Spec (CommRingCat.of k)
variable {Q : StackOver (Spec (CommRingCat.of k))} (a : EdidinGrahamStablePair (K := k) r v d)
variable (q : StackOver.Hom Q (quotientStackOver
  (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))) (Over.mk (𝟙 (Spec (CommRingCat.of k))))))

set_option backward.isDefEq.respectTransparency false

/-- The projection from the principal cover of a good pair is smooth and
surjective, as it is a base change of the pair's split torus torsor. -/
theorem goodPairPrincipalProjection_smoothSurjective
    (hP : IsDeligneMumford (a.principalCover q).X) (hZ : IsDeligneMumford (a.mixed q).X) :
    SmoothSurjectiveDMStackHom hP hZ (a.principalProjection q).left := by
  let G := Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))
  let U := a.pair.torsorObject
  have : SmoothOfRelativeDimension r G.hom :=
    splitTorusGroup_smoothOfRelativeDimension (k := k) (r := r)
  have : IsFppfGTorsor (G := G) U.π := U.isTorsor
  have : SmoothOfRelativeDimension r U.π.left :=
    fppfTorsor_smoothOfRelativeDimension (G := G) U.π
  have baseChange (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
      (h : P U.π.left) : IsRepresentableWith (HoldsViaSome P) (a.principalProjection q).left :=
    twoFiberProductFst_isRepresentableWith_gen (StackOver.twoFibreProductSnd q a.classifying).left
      (schemeStackMap U.π.left) (fun _ => inferInstance) (fun _ => inferInstance)
      (schemeStackMap_of_stableUnderBaseChange P U.π.left h)
  have hs := baseChange (@Smooth) (SmoothOfRelativeDimension.smooth r _)
  refine smoothSurjectiveDMStackHom_representable_implies_atlas hP hZ _ ?_ hs
    (baseChange (@Surjective) U.isTorsor.isSurjective)
  exact ⟨hs.1, hs.2.1, fun T t => ⟨(hs.2.2 T t).choose, trivial⟩⟩

end HodgeAtoms.Stack
