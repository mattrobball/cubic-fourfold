module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1.api
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.retarget_coarse_affine_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.retarget_etale_product_chart

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The field-isomorphism part of a normalization datum transports across an equality
of the underlying stacks in groupoids and a change of base field: given normalization
data `νY` of `W'`, stacks `S'` and `V'` over `Spec K` with the same underlying stacks in
groupoids as the source and birational open of `νY`, an integral closed substack `SW'` of
`S'` with the same underlying stack as the whole source substack of `νY`, morphisms
`ν'`, `j'` over `Spec K` whose underlying morphisms are the transports of those of `νY`
along the equality of the underlying substack stacks, and `j'` a representable open
immersion of separated finite-type Deligne-Mumford stacks over `Spec K`, there is a ring
isomorphism of the function fields of `W` and of `SW'` that is the pullback along the
second projection for `ν'`, `j'`, and the induced point map of `j'` has dense range. -/
@[blueprint "stack_div_anchor_model_retarget_field_pullback"]
theorem stackDivAnchorModelRetargetFieldPullback {K K' : Type u}
    [Field K] [Field K']
    (X : StackOver (Spec (CommRingCat.of K)))
    (Y : StackOver (Spec (CommRingCat.of K')))
    (W : IntegralClosedSubstack X) (W' : IntegralClosedSubstack Y)
    (hToStack : W'.W.toStack = W.W.toStack)
    (νY : normalizationDatum Y W')
    (S' V' : StackOver (Spec (CommRingCat.of K)))
    (ν' : StackOver.Hom S' (W.W.toStackOver X))
    (j' : StackOver.Hom V' (W.W.toStackOver X))
    (SW' : IntegralClosedSubstack S')
    (hSX : S'.X = νY.source.X)
    (hVX : V'.X = νY.birationalOpen.X)
    (hν : HEq ν'.left (Eq.ndrec
      (motive := fun Z : StackInGroupoids.{u} =>
        StackInGroupoids.Hom νY.source.X Z) νY.nu.left hToStack))
    (hj : HEq j'.left (Eq.ndrec
      (motive := fun Z : StackInGroupoids.{u} =>
        StackInGroupoids.Hom νY.birationalOpen.X Z) νY.birationalOpenMap.left hToStack))
    (hWhole : SW'.W.objects.prop = ⊤)
    (hSW : SW'.W.toStack = νY.sourceWhole.W.toStack)
    (hOpen : dmStackOpenImmersion (W.W.toStackOver X) V' j') :
    ∃ φ : substackFunctionField X W ≃+* substackFunctionField S' SW',
      normalizationFieldPullback X W S' SW' ν' V' j' φ ∧
      (letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.W.toStack
       DenseRange (Classical.choose
         (points_map_continuous (Y := W.W.toStack) j'.left))) := by
  have transportDense : ∀ {A B : StackInGroupoids.{u}}
      (hA : A = νY.birationalOpen.X) (hB : W'.W.toStack = B)
      (f : StackInGroupoids.Hom A B),
      HEq f (Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
        StackInGroupoids.Hom νY.birationalOpen.X Z) νY.birationalOpenMap.left hB) →
      (letI : TopologicalSpace (dmFiniteTypeProperStacks.points B) :=
         dmFiniteTypeProperStacks.pointsTopology B
       DenseRange (Classical.choose (points_map_continuous (Y := B) f))) := by
    intro A B hA hB f hf
    subst A B
    have heq : f = νY.birationalOpenMap.left := eq_of_heq hf
    subst f
    exact νY.birationalDense
  have hdense := transportDense hVX hToStack j'.left hj
  have transportEquiv : ∀ {A B C : StackInGroupoids.{u}}
      (hA : A = νY.source.X) (hB : B = νY.birationalOpen.X)
      (hC : W'.W.toStack = C) (f : StackInGroupoids.Hom A C) (g : StackInGroupoids.Hom B C),
      HEq f (Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
        StackInGroupoids.Hom νY.source.X Z) νY.nu.left hC) →
      HEq g (Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
        StackInGroupoids.Hom νY.birationalOpen.X Z) νY.birationalOpenMap.left hC) →
      StackInGroupoids.Hom.IsFiberwiseEquiv
        (X := twoFibreProductStack f g) (Y := B)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) := by
    intro A B C hA hB hC f g hf hg
    subst A B C
    have ef : f = νY.nu.left := eq_of_heq hf
    have eg : g = νY.birationalOpenMap.left := eq_of_heq hg
    subst f g
    exact νY.birationalProjectionEquivalence
  have hfb := transportEquiv hSX hVX hToStack ν'.left j'.left hν hj
  have hpb := νY.fieldIso_pullback
  rw [normalizationFieldPullback_eq] at hpb
  obtain ⟨_, _, _, _, U, T, a, i, g, hT, hi, hg, p, hp, hs, v, z, hv, hz,
    hvp, hzp, ⟨hvg⟩, hzi, hfield⟩ := hpb
  -- Compare the two target affines and the two source affines separately.
  obtain ⟨eW, OW, hOW, hW⟩ := retargetCoarseAffineChart Y X W' W hToStack T
    (v.vcomp νY.birationalOpenMap.left) g
    ⟨(Pseudofunctor.StrongTrans.associator v νY.birationalOpenMap.left
      (selectedCoarseDenseAffineOpen Y W').2.1.left).hom.as.vcomp hvg⟩
  obtain ⟨eS, OS, hOS, hS⟩ := retargetCoarseAffineChart νY.source S' νY.sourceWhole SW'
    hSW.symm T z i hzi
  let Q : T.Opens := OW ⊓ OS
  have hQ : genericPoint T ∈ Q := ⟨hOW, hOS⟩
  obtain ⟨hQT, hι, g', hg', hgchart, hgfield⟩ := hW Q inf_le_left hQ
  obtain ⟨_, _, i', hi', hichart, hifield⟩ := hS Q inf_le_right hQ
  obtain ⟨p', hp', hs', v', z', hv', hz', hvp', hzp', hvj', hzz'⟩ :=
    retargetEtaleProductChart νY.source S' νY.sourceWhole.W SW'.W
      νY.birationalOpen.X V'.X W'.W.toStack W.W.toStack νY.nu.left ν'.left
      νY.birationalOpenMap.left j'.left hSX hVX hToStack hν hj
      νY.source_is_whole hWhole hSW.symm U T a Q p hp hs v z hv hz hvp hzp
  obtain ⟨hvg'⟩ := hgchart (v'.vcomp j'.left) hvj'
  have hpts := Classical.choose_spec (points_map_continuous (Y := W.W.toStack) j'.left)
  refine ⟨eW.symm.trans (νY.fieldIso.trans eS), ?_, hdense⟩
  rw [normalizationFieldPullback_eq]
  refine ⟨hWhole, hOpen, ⟨_, hpts.1, hpts.2, hdense⟩, hfb,
    U, Q.toScheme, Q.ι ≫ a, i', g', hQT, hi', hg', p', hp', hs', v', z', hv', hz',
    hvp', hzp', ⟨(Pseudofunctor.StrongTrans.associator v' j'.left
      (selectedCoarseDenseAffineOpen X W).2.1.left).inv.as.vcomp hvg'⟩,
    hichart z' hzz', ?_⟩
  intro x
  -- Both pullbacks restrict the original equation to the common neighbourhood.
  refine (hifield (νY.fieldIso (eW.symm x))).trans ?_
  letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties X W).2.2
  exact (congrArg (fun y : T.functionField =>
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap Q.ι) y)
    (hfield (eW.symm x))).trans ((hgfield (eW.symm x)).symm.trans
      (congrArg (fun y : substackFunctionField X W =>
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g') y)
        (eW.apply_symm_apply x)))

end HodgeAtoms.Stack
