module

public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_step
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_iter
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.mixed_stage_bridge.api
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.mixed_stage_proj_product_bridge
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.pullback_chernClass_isNilpotent_equivariant
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_zero_base
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.chern_operation_total_nilpotent
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.chern_split
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack

universe u

/-- Finite locally free modules of the same constant rank with isomorphic underlying carriers
have the same total `j`-th Chern operation on rational Chow groups. -/
theorem chernOperationTotal_eq_of_carrier_iso
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    (A B : StackFiniteLocallyFreeModule Y.X) (d : ℕ)
    (hA : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (A.pullback x).rank t = d)
    (hB : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (B.pullback x).rank t = d)
    (e : A.carrier ≅ B.carrier) (j : ℕ) :
    chernOperationTotal Y hY A d hA j = chernOperationTotal Y hY B d hB j := by
  have htot : chernTotalSeries Y hY A d hA = chernTotalSeries Y hY B d hB :=
    chernTotalSeries_congr_iso A B d d hA hB e
  apply DirectSum.linearMap_ext ℚ
  intro m
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply]
  rw [chernOperationTotal_lof, chernOperationTotal_lof]
  rw [chernOperationsDMStacks_eq_of_chernTotalSeries_eq (Y := Y) (hY := hY)
    A B d d hA hB htot j m]

/-- Abstract transfer of nilpotence of a total Chern operation from an iterated projective-space
product `projProductIter K ns Fst` to a stack `M` along a fibrewise equivalence `e` compatible
up to 2-isomorphism with a factored projection `p = f ≫ g : M ⟶ Q ⟶ Fst`. -/
theorem chernOperationTotal_pow_eq_zero_of_pullback_equiv
    {K : Type u} [Field K]
    {M Q Fst : StackOver (Spec (CommRingCat.of K))}
    (hM : IsSeparatedDMFiniteType M)
    (f : StackInGroupoids.Hom M.X Q.X)
    (g : StackInGroupoids.Hom Q.X Fst.X)
    (p : StackOver.Hom M Fst)
    (hp : p.left = f.vcomp g)
    (B : StackFiniteLocallyFreeModule Fst.X) (d : ℕ)
    (hB : ∀ (x : Fst.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (B.pullback x).rank t = d)
    (hW : ∀ (x : M.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback f (stackFiniteLocallyFree_pullback g B)).pullback x).rank t = d)
    (j kpow : ℕ)
    (ns : List ℕ)
    (hP : IsSeparatedDMFiniteType (projProductIter K ns Fst))
    (hPpow : chernOperationTotal (projProductIter K ns Fst) hP
      (pullbackIter K ns B) d (pullbackIter_rank K B d hB ns) j ^ kpow = 0)
    (e : StackOver.Hom M (projProductIter K ns Fst))
    (he : e.left.IsFiberwiseEquiv)
    (hσ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (e.left.vcomp (projProductIter_proj K ns Fst).left) p.left)) :
    chernOperationTotal M hM
      (stackFiniteLocallyFree_pullback f (stackFiniteLocallyFree_pullback g B)) d hW j ^ kpow = 0 := by
  have hMepow := chernOperationTotal_pow_eq_zero_of_isFiberwiseEquiv hM hP e he
    (pullbackIter K ns B) d (pullbackIter_rank K B d hB ns) j kpow hPpow
  obtain ⟨iE⟩ := pullbackIter_pullback_carrier_iso B ns e p hσ
  obtain ⟨iW⟩ :=
    stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso f g p.left (eqToIso hp.symm) B
  have hEq := chernOperationTotal_eq_of_carrier_iso M hM
    (stackFiniteLocallyFree_pullback f (stackFiniteLocallyFree_pullback g B))
    (stackFiniteLocallyFree_pullback e.left (pullbackIter K ns B))
    d hW
    (fun x t => pullbackIter_rank K B d hB ns ((Pseudofunctor.CoGrothendieck.map e.left).obj x) t)
    (iW ≪≫ iE.symm) j
  exact (congrArg (· ^ kpow) hEq).trans hMepow

/-- Given an abstract morphism `g : [F/T] → F` compatible with `trivialActionMixedProjection`,
transfer nilpotence of a total Chern operation from `F` to the mixed space of an Edidin–Graham
stable pair whose quotient is isomorphic to an `r`-fold product of projective spaces. -/
theorem trivialActionMixed_pow_eq_zero_of_proj
    {k : Type u} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation
      (𝟙 (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F F
      (trivialCoherentAction
        (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val)
      (𝟙 _) desc)
    (g : StackInGroupoids.Hom
      (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F
        (trivialCoherentAction
          (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val)).X
      (StackOver.ofSlice F.val F.property.1 F.property.2).X)
    (B : StackFiniteLocallyFreeModule (StackOver.ofSlice F.val F.property.1 F.property.2).X)
    (d : ℕ)
    (hB : ∀ (x : (StackOver.ofSlice F.val F.property.1 F.property.2).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), (B.pullback x).rank t = d)
    (j kpow : ℕ)
    (hkpow : chernOperationTotal (StackOver.ofSlice F.val F.property.1 F.property.2) hF B d hB j ^ kpow = 0)
    (hsurj : ∀ (Y : StackOver (Spec (CommRingCat.of k)))
      (hY : IsSeparatedDMFiniteType Y) (n : ℕ),
      projProductHyperplanePullbackSurj k Y hY n)
    {v dF : ℤ} (a : EdidinGrahamStablePair (K := k) r v dF)
    (hp : (trivialActionMixedProjection r F hdesc a).left =
      (a.toQuotient (stackActionQuotientForget
        (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F
        (trivialCoherentAction
          (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val))).left.vcomp g)
    (m : ℕ) (hm : 0 < m)
    (hQuot : Nonempty (a.pair.quotient ≅
      ∏ᶜ fun _ : ULift.{u} (Fin r) =>
        Over.mk (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin m)) k) ≫
          Spec.map (CommRingCat.ofHom
            (ProjectiveSpace.degreeZeroEquiv (ULift.{u} (Fin m)) k).symm.toRingHom))))
    (hM : IsSeparatedDMFiniteType
      (a.mixed (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F
        (trivialCoherentAction
          (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val))))
    (hW : ∀ (x : (a.mixed (stackActionQuotientForget
        (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F
        (trivialCoherentAction
          (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val))).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base),
      ((stackFiniteLocallyFree_pullback
        (a.toQuotient (stackActionQuotientForget
          (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F
          (trivialCoherentAction
            (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val))).left
        (stackFiniteLocallyFree_pullback g B)).pullback x).rank t = d) :
    chernOperationTotal
      (a.mixed (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F
        (trivialCoherentAction
          (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val)))
      hM
      (stackFiniteLocallyFree_pullback
        (a.toQuotient (stackActionQuotientForget
          (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F
          (trivialCoherentAction
            (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val))).left
        (stackFiniteLocallyFree_pullback g B))
      d hW j ^ kpow = 0 := by
  obtain ⟨e, he, hσ⟩ :=
    exists_trivialActionMixed_projProductIter_equiv_of_quotientIso F hF hdesc a m hm hQuot
  exact chernOperationTotal_pow_eq_zero_of_pullback_equiv
    (Q := stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F
      (trivialCoherentAction
        (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val))
    (Fst := StackOver.ofSlice F.val F.property.1 F.property.2)
    hM
    (a.toQuotient (stackActionQuotientForget
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F
      (trivialCoherentAction
        (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val))).left
    g
    (trivialActionMixedProjection r F hdesc a)
    hp
    B d hB hW j kpow
    (List.replicate r (m - 1))
    (projProductIter_dm k (List.replicate r (m - 1))
      (StackOver.ofSlice F.val F.property.1 F.property.2) hF)
    (projProductIter_chernOperationTotal_pow_eq_zero
      (StackOver.ofSlice F.val F.property.1 F.property.2) hF B d hB j kpow hkpow hsurj
      (List.replicate r (m - 1)))
    e he hσ

/-- Given an abstract morphism `g : [F/T] → F` whose composite with every standard stable
pair's projection to `[F/T]` agrees with `trivialActionMixedProjection`, every positive-degree
character-localized equivariant Chern cap of the pullback of `B` along `g` is nilpotent. -/
theorem pullback_chernClass_isNilpotent_of_proj
    {k : Type u} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation
      (𝟙 (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F F
      (trivialCoherentAction
        (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val)
      (𝟙 _) desc)
    (g : StackInGroupoids.Hom
      (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F
        (trivialCoherentAction
          (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val)).X
      (StackOver.ofSlice F.val F.property.1 F.property.2).X)
    (hproj : ∀ {v dF : ℤ} (a : EdidinGrahamStablePair (K := k) r v dF),
      (trivialActionMixedProjection r F hdesc a).left =
        (a.toQuotient (stackActionQuotientForget
          (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F
          (trivialCoherentAction
            (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val))).left.vcomp g)
    (B : StackFiniteLocallyFreeModule (StackOver.ofSlice F.val F.property.1 F.property.2).X)
    (d : ℕ)
    (hB : ∀ (x : (StackOver.ofSlice F.val F.property.1 F.property.2).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), (B.pullback x).rank t = d)
    (j : ℕ) (hj : 1 ≤ j)
    (hsurj : ∀ (Y : StackOver (Spec (CommRingCat.of k)))
      (hY : IsSeparatedDMFiniteType Y) (n : ℕ),
      projProductHyperplanePullbackSurj k Y hY n) :
    IsNilpotent (localizedEquivariantChernCap
      (⟨F, trivialCoherentAction
          (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val, hF⟩ :
        AffineEquivariantDMStack k r)
      (stackFiniteLocallyFree_pullback g B) j) := by
  obtain ⟨kpow, hkpow⟩ := chernOperationTotal_isNilpotent
    (StackOver.ofSlice F.val F.property.1 F.property.2) hF B d hB j hj
  refine isNilpotent_localizedEquivariantChernCap_of_mixed_pow_eq_zero
    (⟨F, trivialCoherentAction
        (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val, hF⟩ :
      AffineEquivariantDMStack k r)
    (stackFiniteLocallyFree_pullback g B) d j kpow
    (fun x t => stackFiniteLocallyFree_pullback_rank g B d hB x t) ?_
  intro v c hc
  exact trivialActionMixed_pow_eq_zero_of_proj F hF hdesc g B d hB j kpow hkpow hsurj
    (mkStandardStablePair (k := k) (r := r) v _ c hc)
    (hproj (mkStandardStablePair (k := k) (r := r) v _ c hc))
    (max c 1) (by omega)
    (mkStandardStablePair_quotient_iso (k := k) (r := r) v _ c hc) _ _

/-- For a split torus `T` acting trivially on a separated finite-type Deligne–Mumford stack `F`
over a field `k`, and a finite locally free module `B` of constant rank `d` on `F`, every
positive-degree (`1 ≤ j`) character-localized equivariant Chern cap of the pullback of `B` to
the quotient `[F/T]` is nilpotent, assuming hyperplane-complement flat pullback surjectivity on
products with projective space over `k`. -/
theorem pullback_chernClass_isNilpotent
    {k : Type u} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation
      (𝟙 (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F F
      (trivialCoherentAction
        (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val)
      (𝟙 _) desc)
    (B : StackFiniteLocallyFreeModule (StackOver.ofSlice F.val F.property.1 F.property.2).X)
    (d : ℕ)
    (hB : ∀ (x : (StackOver.ofSlice F.val F.property.1 F.property.2).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), (B.pullback x).rank t = d)
    (j : ℕ) (hj : 1 ≤ j)
    (hsurj : ∀ (Y : StackOver (Spec (CommRingCat.of k)))
      (hY : IsSeparatedDMFiniteType Y) (n : ℕ),
      projProductHyperplanePullbackSurj k Y hY n) :
    IsNilpotent (localizedEquivariantChernCap
      (⟨F, trivialCoherentAction
          (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val, hF⟩ :
        AffineEquivariantDMStack k r)
      (stackFiniteLocallyFree_pullback
        (trivialActionQuotientProjection
          (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F desc hdesc).left B) j) :=
  pullback_chernClass_isNilpotent_of_proj F hF hdesc
    (trivialActionQuotientProjection
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F desc hdesc).left
    (fun a => trivialActionMixedProjection_left r F hdesc a)
    B d hB j hj hsurj

end HodgeAtoms.Stack
