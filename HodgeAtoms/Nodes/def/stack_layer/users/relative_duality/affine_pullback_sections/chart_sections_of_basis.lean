module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_transport
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_transport_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.sectionPairRingEvaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.affine_space_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.semilinear_basis

/-!
# Sections of a pullback over an affine chart that is free over an affine chart below

Let `f : Y ⟶ X` be a morphism of Deligne-Mumford stacks, `V` and `W` affine étale charts of `X`
and `Y` with a section pair `s` from `W` to `V`, and `M` a quasi-coherent module on `X`. If the
functions on `W` are free over the functions on `V` on a family `b`, every section over `W` of the
pullback of `M` is a unique finite sum of terms `b i • s^* x`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

/-- The finite sums of values of the maps `g i` give every element of `P` exactly once, and each
`g i` sends zero to zero. -/
private def SumBijective {I A P : Type*} [AddCommMonoid A] [AddCommMonoid P] (g : I → A → P) :
    Prop :=
  (∀ i, g i 0 = 0) ∧ Function.Bijective (fun m : I →₀ A => m.sum g)

/-- An additive bijection. -/
private def IsAddBijection {A A' : Type*} [AddCommMonoid A] [AddCommMonoid A'] (θ : A → A') :
    Prop :=
  Function.Bijective θ ∧ ∀ x y, θ (x + y) = θ x + θ y

/-- A family of additive maps whose finite sums give every element once keeps this property when
source and target are replaced by isomorphic ones. -/
private theorem bijective_finsuppSum_of_transport {I A A' P P' : Type*} [AddCommMonoid A]
    [AddCommMonoid A'] [AddCommMonoid P] [AddCommMonoid P'] (θ : A → A')
    (hθ' : IsAddBijection θ) (τ : P → P') (hτ' : IsAddBijection τ) (g : I → A → P)
    (g' : I → A' → P') (hg : ∀ i x, τ (g i x) = g' i (θ x)) (h : SumBijective g') :
    Function.Bijective (fun m : I →₀ A => m.sum g) := by
  obtain ⟨hθ, hθadd⟩ := hθ'
  obtain ⟨hτ, hτadd⟩ := hτ'
  have hτ0 : τ 0 = 0 := by
    obtain ⟨p, hp⟩ := hτ.2 0
    have h1 := hτadd p 0
    rw [add_zero, hp, zero_add] at h1
    exact h1.symm
  have hθ0 : θ 0 = 0 := by
    obtain ⟨p, hp⟩ := hθ.2 0
    have h1 := hθadd p 0
    rw [add_zero, hp, zero_add] at h1
    exact h1.symm
  let e : A ≃+ A' := AddEquiv.ofBijective (⟨⟨θ, hθ0⟩, hθadd⟩ : A →+ A') hθ
  let t : P →+ P' := ⟨⟨τ, hτ0⟩, hτadd⟩
  refine (Function.Bijective.of_comp_iff' hτ _).mp ?_
  refine (congrArg Function.Bijective (funext fun m => ?_)).mp
    (h.2.comp (Finsupp.mapRange.addEquiv (ι := I) e).bijective)
  refine (Finsupp.sum_mapRange_index (f := e) (hf := hθ0) (g := m) h.1).trans ?_
  refine Eq.trans ?_ (map_finsuppSum t m g).symm
  exact Finsupp.sum_congr fun i _ => (hg i (m i)).symm

/-- The slice map of the identity chart is an isomorphism. -/
private theorem sliceMap_isIso_of_eq_identity (A : AlgSpace.{u})
    (c : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor)
    (hc : c = ⟨A, Pseudofunctor.ofPresheafMap (𝟙 A : A ⟶ A).hom,
      (isEtaleSpaceHom_iff (𝟙 A)).mp (iso_isEtaleSpaceHom (Iso.refl A))⟩) :
    IsIso (sliceMap c) := by
  subst hc
  exact inferInstanceAs (IsIso (𝟙 A))

/-- Pullback of functions along an isomorphism is bijective. -/
private theorem globalFunctionsMap_bijective {A B : AlgSpace.{u}} (a : A ⟶ B) [IsIso a] :
    Function.Bijective (globalFunctionsMap a.hom) := by
  have h1 : (inv a).hom ≫ a.hom = 𝟙 _ := congrArg InducedCategory.Hom.hom (IsIso.inv_hom_id a)
  have h2 : a.hom ≫ (inv a).hom = 𝟙 _ := congrArg InducedCategory.Hom.hom (IsIso.hom_inv_id a)
  refine Function.bijective_iff_has_inverse.mpr
    ⟨globalFunctionsMap (inv a).hom, fun g => ?_, fun g => ?_⟩
  · rw [globalFunctionsMap_comp_apply, h1, globalFunctionsMap_id_apply]
  · rw [globalFunctionsMap_comp_apply, h2, globalFunctionsMap_id_apply]

/-- Every section of the structure sheaf over a chart is the class of a unique function. -/
theorem chartRingSection_bijective (X : StackInGroupoids.{u})
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    Function.Bijective (chartRingSection X V) := by
  have hC : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})
      (structurePresheaf_isSheaf X)
  have hiso : IsIso (toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor)) := isIso_toSheafify _ hC
  have happ : IsIso ((toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor)).app (op V)) := inferInstance
  exact (congrArg Function.Bijective (funext fun g => chartRingSection_eq X V g)).mpr
    (ConcreteCategory.bijective_of_isIso _)

/-- The class of a function on a chart, as a ring homomorphism. -/
private noncomputable def chartRingHom (X : StackInGroupoids.{u})
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    globalFunctions V.V.obj →+* (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V) :=
  ((toSheafify (etaleTopology X.toSchPseudofunctor)
    (structurePresheaf X.toSchPseudofunctor)).app (op V)).hom

private theorem chartRingHom_apply (X : StackInGroupoids.{u})
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (g : globalFunctions V.V.obj) :
    chartRingHom X V g = chartRingSection X V g := (chartRingSection_eq X V g).symm

/-- A function on an algebraic space as a section of the structure sheaf over the identity chart,
as a ring homomorphism. -/
private noncomputable def chartFunctionHom (A : AlgSpace.{u}) :
    globalFunctions A.obj →+* (spRing A).obj.obj (op (identityChart A)) :=
  (chartRingHom (ofAlgSpace A) (identityChart A)).comp
    (globalFunctionsMap (sliceMap (identityChart A)).hom)

private theorem chartFunctionHom_apply (A : AlgSpace.{u}) (g : globalFunctions A.obj) :
    chartFunctionHom A g = chartFunction A g :=
  (chartRingHom_apply _ _ _).trans (chartFunction_eq A g).symm

private theorem chartFunctionHom_bijective (A : AlgSpace.{u}) :
    Function.Bijective (chartFunctionHom A) := by
  have := sliceMap_isIso_of_eq_identity A _ (identityChart_eq A)
  have h1 : Function.Bijective (chartRingHom (ofAlgSpace A) (identityChart A)) :=
    (congrArg Function.Bijective (funext fun g => chartRingHom_apply _ _ g)).mpr
      (chartRingSection_bijective (ofAlgSpace A) (identityChart A))
  exact h1.comp (globalFunctionsMap_bijective (sliceMap (identityChart A)))

/-- The map of functions on the identity charts along which sections are pulled back by `q`. -/
private noncomputable def spRingSectionsMap {A B : AlgSpace.{u}} (q : A ⟶ B) :
    (spRing B).obj.obj (op (identityChart B)) →+*
      (spRing A).obj.obj (op (identityChart A)) :=
  cotangentPulledBackRingSections (spRinged q).geometric (spRinged q).structureMap
    ((sectionPairsToEtaleInverseImage (algebraicSpace_isDeligneMumford B)
      (algebraicSpace_isDeligneMumford A) (Pseudofunctor.ofPresheafMap q.hom)
      (identityChart B)).hom.app (op (identityChart A)) (spSectionPair q))

/-- On classes of functions, this map is pullback of functions along `q`. -/
private theorem spRingSectionsMap_chartFunctionHom {A B : AlgSpace.{u}} (q : A ⟶ B)
    (g : globalFunctions B.obj) :
    spRingSectionsMap q (chartFunctionHom B g) =
      chartFunctionHom A (globalFunctionsMap q.hom g) := by
  have h1 := (sectionPairRingEvaluation (X := ofAlgSpace B) (X' := ofAlgSpace A)
    (Pseudofunctor.ofPresheafMap q.hom) (algebraicSpace_isDeligneMumford B)
    (algebraicSpace_isDeligneMumford A)).2 (identityChart B) (identityChart A)
    (spSectionPair q) (globalFunctionsMap (sliceMap (identityChart B)).hom g)
  refine Eq.trans h1 (congrArg (chartRingHom (ofAlgSpace A) (identityChart A)) ?_)
  rw [globalFunctionsMap_comp_apply, globalFunctionsMap_comp_apply]
  exact congrArg (fun k => globalFunctionsMap k g) (congrArg InducedCategory.Hom.hom
    (slicePair_square q (identityChart B) (identityChart A) (spSectionPair q)))

/-- The case of affine algebraic spaces: if the functions on `A` are free over the functions on
`B` on a family `b`, every section over `A` of the pullback of a quasi-coherent module `N` on `B`
is a unique finite sum of terms `b i • q^* x`. -/
private theorem spSectionPullback_bijective_of_basis {A B : AlgSpace.{u}}
    (hA : IsAffineEtaleObject (identityChart A)) (hB : IsAffineEtaleObject (identityChart B))
    (q : A ⟶ B) (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))) (hN : N.IsQuasicoherent)
    {I : Type (u + 1)} (b : I → globalFunctions A.obj)
    (hb : Function.Bijective (fun r : I →₀ globalFunctions B.obj =>
      r.sum fun i a => globalFunctionsMap q.hom a * b i)) :
    Function.Bijective (fun m : I →₀ chartSections N =>
      m.sum fun i x => chartFunction A (b i) • spSectionPullback q x) := by
  let c := spRingSectionsMap q
  have hc := spRingSectionsMap_chartFunctionHom q
  have hsurj := (chartFunctionHom_bijective B).2
  have hjsmul : ∀ (r : (spRing B).obj.obj (op (identityChart B))) (x : chartSections N),
      spSectionPullback q ((show (ringCatSheaf (spRing B)).obj.obj (op (identityChart B)) from r)
        • x) = (show (ringCatSheaf (spRing A)).obj.obj (op (identityChart A)) from c r) •
          spSectionPullback q x := by
    intro r x
    obtain ⟨g, rfl⟩ := hsurj r
    refine Eq.trans ?_ ((spSectionPullback_smul q N g x).trans ?_)
    · exact congrArg (fun t => spSectionPullback q
        ((show (ringCatSheaf (spRing B)).obj.obj (op (identityChart B)) from t) • x))
        (chartFunctionHom_apply B g)
    · exact congrArg (fun t => (show (ringCatSheaf (spRing A)).obj.obj (op (identityChart A))
        from t) • spSectionPullback q x)
        ((chartFunctionHom_apply A (globalFunctionsMap q.hom g)).symm.trans (hc g).symm)
  -- freeness transported to the sections of the structure sheaves
  have hb' : Function.Bijective (fun r : I →₀ (spRing B).obj.obj (op (identityChart B)) =>
      r.sum fun i a => c a * chartFunctionHom A (b i)) := by
    let eB := RingEquiv.ofBijective (chartFunctionHom B) (chartFunctionHom_bijective B)
    have h1 := (chartFunctionHom_bijective A).comp
      (hb.comp (Finsupp.mapRange.equiv eB.symm.toEquiv (map_zero eB.symm)).bijective)
    refine (congrArg Function.Bijective (funext fun r => ?_)).mp h1
    change chartFunctionHom A ((Finsupp.mapRange eB.symm (map_zero eB.symm) r).sum
      fun i a => globalFunctionsMap q.hom a * b i) = _
    rw [Finsupp.sum_mapRange_index (fun i => by rw [map_zero, zero_mul]), map_finsuppSum]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [map_mul, ← hc]
    exact congrArg (fun t => c t * chartFunctionHom A (b i)) (eB.apply_symm_apply (r i))
  have key := bijective_sum_smul_of_existsUnique
    (R := (spRing B).obj.obj (op (identityChart B)))
    (S := (spRing A).obj.obj (op (identityChart A)))
    (M := chartSections N) (P := chartSections ((spModPb q).obj N)) c (spSectionPullback q)
    (spSectionPullback_add q N) hjsmul
    (fun Q g h1 h2 => spSectionPullback_existsUnique hA hB q N hN Q g h1 h2)
    (fun i => chartFunctionHom A (b i)) hb'
  refine (congrArg Function.Bijective (funext fun m => Finsupp.sum_congr fun i _ => ?_)).mp key
  exact congrArg (fun t => (show (ringCatSheaf (spRing A)).obj.obj (op (identityChart A))
    from t) • spSectionPullback q (m i)) (chartFunctionHom_apply A (b i))

/-- The identity chart of an affine algebraic space is affine. -/
private theorem identityChart_isAffine (A : AlgSpace.{u})
    (hA : ∃ Z : AlgebraicGeometry.Scheme.{u},
      AlgebraicGeometry.IsAffine Z ∧ Nonempty (A ≅ AlgSpace.ofScheme.obj Z)) :
    IsAffineEtaleObject (identityChart A) := by
  obtain ⟨Z, hZ, ⟨e⟩⟩ := hA
  exact ⟨Z, hZ, ⟨eqToIso (identityChart_underlying A) ≪≫ e⟩⟩

/-- Multiples of the pullback of zero vanish. -/
private theorem smul_spSectionPullback_zero {A B : AlgSpace.{u}} (q : A ⟶ B)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))) (g : globalFunctions A.obj) :
    chartFunction A g • spSectionPullback q (0 : chartSections N) = 0 :=
  (congrArg (chartFunction A g • ·) (AddMonoidHom.mk' (spSectionPullback q)
    (spSectionPullback_add q N)).map_zero).trans (smul_zero _)

/-- The case of affine algebraic spaces, with the value at zero. -/
private theorem spSectionPullback_sumBijective {A B : AlgSpace.{u}}
    (hA : IsAffineEtaleObject (identityChart A)) (hB : IsAffineEtaleObject (identityChart B))
    (q : A ⟶ B) (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))) (hN : N.IsQuasicoherent)
    {I : Type (u + 1)} (b : I → globalFunctions A.obj)
    (hb : Function.Bijective (fun r : I →₀ globalFunctions B.obj =>
      r.sum fun i a => globalFunctionsMap q.hom a * b i)) :
    SumBijective (fun (i : I) (x : chartSections N) =>
      chartFunction A (b i) • spSectionPullback q x) :=
  ⟨fun i => smul_spSectionPullback_zero q N (b i),
    spSectionPullback_bijective_of_basis hA hB q N hN b hb⟩

/-- The affine case for the pullback of a quasi-coherent module to an affine étale chart. -/
private theorem spSectionPullback_chart_sumBijective {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : M.IsQuasicoherent)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hV : IsAffineEtaleObject V)
    {A : AlgSpace.{u}} (hA : IsAffineEtaleObject (identityChart A)) (q : A ⟶ V.V)
    {I : Type (u + 1)} (b : I → globalFunctions A.obj)
    (hb : Function.Bijective (fun r : I →₀ globalFunctions V.V.obj =>
      r.sum fun i a => globalFunctionsMap q.hom a * b i)) :
    SumBijective (fun (i : I) (x : chartSections ((etalePullback (Y := ofAlgSpace V.V) hX
        (algebraicSpace_isDeligneMumford V.V) V.v).obj M)) =>
      chartFunction A (b i) • spSectionPullback q x) :=
  spSectionPullback_sumBijective hA (identityChart_isAffine V.V hV) q _
    (modulePullback_isQuasicoherent V.v hX (algebraicSpace_isDeligneMumford V.V) M hM) b hb

/-- The comparison of the pullback along `f` with the pullback along the map of charts `s` sends a
multiple of `s^* x` to the same multiple of the pullback of `x`. -/
private theorem chartTransport_smul_pullback {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hX hY).obj (op W)) (g : globalFunctions W.V.obj)
    (x : M.val.obj (op V)) :
    chartTransport hX hY f s M
        (chartRingSection Y W g • etaleSectionPullbackPub f hX hY M V W s x) =
      chartFunction W.V g • spSectionPullback s.1
        (etaleSectionPullbackPub (X' := ofAlgSpace V.V) V.v hX
          (algebraicSpace_isDeligneMumford V.V) M V (identityChart V.V)
            (chartIdentityPair hX V) x) :=
  (chartTransport_smul hX hY f s M g _).trans
    (congrArg (chartFunction W.V g • ·) (chartTransport_pullback hX hY f s M x))

/-- Restriction of sections to a chart is an additive bijection. -/
private theorem chartIdentityPair_pullback_isAddBijection {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    IsAddBijection (A' := chartSections ((etalePullback (Y := ofAlgSpace V.V) hX
        (algebraicSpace_isDeligneMumford V.V) V.v).obj M))
      (fun x : M.val.obj (op V) => etaleSectionPullbackPub (X' := ofAlgSpace V.V) V.v hX
        (algebraicSpace_isDeligneMumford V.V) M V (identityChart V.V) (chartIdentityPair hX V) x) :=
  ⟨chartIdentityPair_pullback_bijective hX V M, etaleSectionPullbackPub_add
    (X' := ofAlgSpace V.V) V.v hX (algebraicSpace_isDeligneMumford V.V) M V
      (identityChart V.V) (chartIdentityPair hX V)⟩

/-- The comparison of the two pullbacks to a chart is an additive bijection. -/
private theorem chartTransport_isAddBijection {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hX hY).obj (op W)) :
    IsAddBijection (chartTransport hX hY f s M) :=
  ⟨chartTransport_bijective hX hY f s M, chartTransport_add hX hY f s M⟩

/-- Let `f : Y ⟶ X` be a morphism of Deligne-Mumford stacks, `V` and `W` affine étale charts of
`X` and `Y`, `s` a section pair from `W` to `V` and `M` a quasi-coherent module on `X`. If every
function on `W` is a unique finite combination of functions `b i` with coefficients pulled back
from `V`, every section over `W` of the pullback of `M` is a unique finite sum of terms
`b i • s^* x` with `x` a section of `M` over `V`. -/
@[blueprint "affine_chart_pullback_sections_of_basis"]
theorem etaleSectionPullback_bijective_of_basis {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : M.IsQuasicoherent)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hV : IsAffineEtaleObject V)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (hW : IsAffineEtaleObject W)
    (s : (sectionPairPresheaf f V hX hY).obj (op W))
    {I : Type (u + 1)} (b : I → globalFunctions W.V.obj)
    (hb : Function.Bijective (fun r : I →₀ globalFunctions V.V.obj =>
      r.sum fun i a => globalFunctionsMap s.1.hom a * b i)) :
    Function.Bijective (fun m : I →₀ M.val.obj (op V) =>
      m.sum fun i x => chartRingSection Y W (b i) • etaleSectionPullbackPub f hX hY M V W s x) := by
  have h1 := spSectionPullback_chart_sumBijective hX M hM V hV (identityChart_isAffine W.V hW)
    s.1 b hb
  have h2 := chartTransport_isAddBijection f hX hY M V W s
  have h3 := chartIdentityPair_pullback_isAddBijection hX M V
  have h4 := fun (i : I) x => chartTransport_smul_pullback f hX hY M V W s (b i) x
  exact bijective_finsuppSum_of_transport _ h3 _ h2 _ _ h4 h1

/-- A universal property of generators of a module can be read on an isomorphic copy of the
module, over an isomorphic copy of the ring. -/
private theorem existsUnique_of_transport {H R P P' Q I : Type*} [CommRing H] [Ring R]
    [AddCommGroup P] [AddCommGroup P'] [Module R P'] [AddCommGroup Q] [Module H Q]
    (φ : H →+* R) (hφ : Function.Bijective φ) (act : H → P → P) (τ : P → P')
    (hτ : IsAddBijection τ) (hτact : ∀ h z, τ (act h z) = φ h • τ z) (j : I → P')
    (k : I → P) (hjk : ∀ i, τ (k i) = j i) (g : I → Q)
    (huniv : ∀ [Module R Q], (∀ (h : H) (q : Q), φ h • q = h • q) →
      ∃! L : P' →ₗ[R] Q, ∀ i, L (j i) = g i) :
    ∃! g' : P → Q, (∀ x y, g' (x + y) = g' x + g' y) ∧ (∀ h z, g' (act h z) = h • g' z) ∧
      ∀ i, g' (k i) = g i := by
  let e := RingEquiv.ofBijective φ hφ
  let T := Equiv.ofBijective τ hτ.1
  letI : Module R Q := Module.compHom Q e.symm.toRingHom
  have hact : ∀ (h : H) (q : Q), φ h • q = h • q := fun h q =>
    congrArg (· • q) (e.symm_apply_apply h)
  obtain ⟨L, hL, huniq⟩ := huniv hact
  have hTsymm : ∀ x, T (T.symm x) = x := T.apply_symm_apply
  refine ⟨fun z => L (τ z), ⟨fun x y => ?_, fun h z => ?_, fun i => ?_⟩, ?_⟩
  · exact (congrArg L (hτ.2 x y)).trans (map_add L _ _)
  · exact (congrArg L (hτact h z)).trans ((map_smul L _ _).trans (hact h _))
  · exact (congrArg L (hjk i)).trans (hL i)
  · rintro g1 ⟨g1add, g1act, g1k⟩
    have hadd : ∀ x y, T.symm (x + y) = T.symm x + T.symm y := fun x y =>
      T.injective ((hTsymm _).trans (Eq.symm ((hτ.2 _ _).trans
        (congrArg₂ (· + ·) (hTsymm x) (hTsymm y)))))
    have hsmul : ∀ (h : H) y, T.symm (φ h • y) = act h (T.symm y) := fun h y =>
      T.injective ((hTsymm _).trans (Eq.symm ((hτact _ _).trans
        (congrArg (φ h • ·) (hTsymm y)))))
    let G : P' →ₗ[R] Q :=
      { toFun := fun y => g1 (T.symm y)
        map_add' := fun x y => (congrArg g1 (hadd x y)).trans (g1add _ _)
        map_smul' := fun r y => by
          obtain ⟨h, rfl⟩ := hφ.2 r
          exact (congrArg g1 (hsmul h y)).trans ((g1act _ _).trans (hact h _).symm) }
    have hG : G = L := by
      refine huniq G fun i => ?_
      refine Eq.trans (congrArg g1 (T.injective ((hTsymm _).trans ?_))) (g1k i)
      exact (hjk i).symm
    funext z
    exact (congrArg g1 (T.symm_apply_apply z).symm).trans (LinearMap.congr_fun hG (τ z))

/-- Restriction of sections to the identity chart is linear over the functions on the chart. -/
private theorem chartIdentityPair_pullback_smul {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (a : globalFunctions V.V.obj)
    (m : M.val.obj (op V)) :
    etaleSectionPullbackPub (X' := ofAlgSpace V.V) V.v hX
        (algebraicSpace_isDeligneMumford V.V) M V (identityChart V.V) (chartIdentityPair hX V)
        (chartRingSection X V a • m) =
      chartFunction V.V a • etaleSectionPullbackPub (X' := ofAlgSpace V.V) V.v hX
        (algebraicSpace_isDeligneMumford V.V) M V (identityChart V.V) (chartIdentityPair hX V)
        m := by
  refine (etaleSectionPullbackPub_smul (X' := ofAlgSpace V.V) V.v hX
    (algebraicSpace_isDeligneMumford V.V) M V (identityChart V.V)
    (chartIdentityPair hX V) a m).trans ?_
  rw [chartIdentityPair_fst, chartFunction_eq]

/-- The universal property of the sections of a pullback along a map of affine algebraic spaces,
read through an isomorphic copy of the sections and of the ring of functions. -/
private theorem existsUnique_spPullback {A B : AlgSpace.{u}}
    (hA : IsAffineEtaleObject (identityChart A)) (hB : IsAffineEtaleObject (identityChart B))
    (q : A ⟶ B) (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))) (hN : N.IsQuasicoherent)
    {P : Type (u + 1)} [AddCommGroup P] (a : globalFunctions B.obj → P → P)
    (t : P → chartSections N) (ht : IsAddBijection t)
    (htsmul : ∀ c m, t (a c m) = chartFunction B c • t m)
    (Q : Type (u + 1)) [AddCommGroup Q] [Module (globalFunctions A.obj) Q]
    [Module ((ringCatSheaf (spRing A)).obj.obj (op (identityChart A))) Q]
    (hact : ∀ (h : globalFunctions A.obj) (x : Q),
      (show (ringCatSheaf (spRing A)).obj.obj (op (identityChart A)) from chartFunctionHom A h) • x
        = h • x)
    (g : P → Q) (hadd : ∀ x y, g (x + y) = g x + g y)
    (hsmul : ∀ c m, g (a c m) = globalFunctionsMap q.hom c • g m) :
    ∃! L : ((spModPb q).obj N).val.obj (op (identityChart A)) →ₗ[
        (ringCatSheaf (spRing A)).obj.obj (op (identityChart A))] Q,
      ∀ m, L (spSectionPullback q (t m)) = g m := by
  let E := Equiv.ofBijective t ht.1
  have hgadd : ∀ x y, g (E.symm (x + y)) = g (E.symm x) + g (E.symm y) := by
    intro x y
    have h1 : E.symm (x + y) = E.symm x + E.symm y := by
      refine E.injective ?_
      rw [E.apply_symm_apply]
      refine Eq.symm ((ht.2 _ _).trans ?_)
      exact congrArg₂ (· + ·) (E.apply_symm_apply x) (E.apply_symm_apply y)
    rw [h1, hadd]
  have hgsmul : ∀ (b : (ringCatSheaf (spRing B)).obj.obj (op (identityChart B)))
      (x : chartSections N), g (E.symm (b • x)) =
        (show (ringCatSheaf (spRing A)).obj.obj (op (identityChart A)) from
          spRingSectionsMap q b) • g (E.symm x) := by
    intro b x
    obtain ⟨c, hc⟩ := (chartFunctionHom_bijective B).2 b
    obtain ⟨m, rfl⟩ := E.surjective x
    have h2 : E.symm (b • E m) = a c m := by
      refine E.injective ?_
      rw [E.apply_symm_apply]
      refine Eq.trans ?_ (htsmul c m).symm
      exact congrArg (· • t m) (hc.symm.trans (chartFunctionHom_apply B c))
    rw [h2, hsmul, E.symm_apply_apply, ← hc, spRingSectionsMap_chartFunctionHom]
    exact (hact _ _).symm
  obtain ⟨g'', hg'', huniq⟩ := spSectionPullback_existsUnique hA hB q N hN
    (ModuleCat.of ((ringCatSheaf (spRing A)).obj.obj (op (identityChart A))) Q)
    (fun x => g (E.symm x)) hgadd hgsmul
  refine ⟨g''.hom, fun m => (hg'' (t m)).trans (congrArg g (E.symm_apply_apply m)),
    fun L hL => ?_⟩
  have hG : ModuleCat.ofHom (X := ((spModPb q).obj N).val.obj (op (identityChart A))) L = g'' := by
    refine huniq _ fun x => ?_
    obtain ⟨m, rfl⟩ := E.surjective x
    exact (hL m).trans (congrArg g (E.symm_apply_apply m)).symm
  exact congrArg ModuleCat.Hom.hom hG

/-- Let `f : Y ⟶ X` be a morphism of Deligne-Mumford stacks, `V` and `W` affine étale charts
of `X` and `Y`, `s` a section pair from `W` to `V` and `M` a quasi-coherent module on `X`. Every
additive map from the sections of `M` over `V` to a module over the functions on `W`, semilinear
along the pullback of functions, extends uniquely to a linear map on the sections over `W` of the
pullback of `M`: these sections are the extension of scalars of the sections of `M`. -/
@[blueprint "affine_chart_pullback_sections_universal"]
theorem etaleSectionPullback_existsUnique {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : M.IsQuasicoherent)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hV : IsAffineEtaleObject V)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (hW : IsAffineEtaleObject W)
    (s : (sectionPairPresheaf f V hX hY).obj (op W))
    (Q : Type (u + 1)) [AddCommGroup Q] [Module (globalFunctions W.V.obj) Q]
    (g : M.val.obj (op V) → Q) (hadd : ∀ x y, g (x + y) = g x + g y)
    (hsmul : ∀ (a : globalFunctions V.V.obj) (x : M.val.obj (op V)),
      g (chartRingSection X V a • x) = globalFunctionsMap s.1.hom a • g x) :
    ∃! g' : ((etalePullback hX hY f).obj M).val.obj (op W) → Q,
      (∀ x y, g' (x + y) = g' x + g' y) ∧
      (∀ (h : globalFunctions W.V.obj) z, g' (chartRingSection Y W h • z) = h • g' z) ∧
      ∀ m, g' (etaleSectionPullbackPub f hX hY M V W s m) = g m := by
  have ht := chartIdentityPair_pullback_isAddBijection hX M V
  have hN := modulePullback_isQuasicoherent V.v hX (algebraicSpace_isDeligneMumford V.V) M hM
  refine existsUnique_of_transport (H := globalFunctions W.V.obj)
    (R := (ringCatSheaf (spRing W.V)).obj.obj (op (identityChart W.V)))
    (show globalFunctions W.V.obj →+*
      (ringCatSheaf (spRing W.V)).obj.obj (op (identityChart W.V)) from chartFunctionHom W.V)
    (chartFunctionHom_bijective W.V) (fun h z => chartRingSection Y W h • z)
    (chartTransport hX hY f s M) (chartTransport_isAddBijection f hX hY M V W s)
    (fun h z => (chartTransport_smul hX hY f s M h z).trans
      (congrArg (· • _) (chartFunctionHom_apply W.V h).symm))
    (fun m => spSectionPullback s.1 (etaleSectionPullbackPub (X' := ofAlgSpace V.V) V.v hX
      (algebraicSpace_isDeligneMumford V.V) M V (identityChart V.V) (chartIdentityPair hX V) m))
    (fun m => etaleSectionPullbackPub f hX hY M V W s m)
    (fun m => chartTransport_pullback hX hY f s M m) g ?_
  intro _ hact
  exact existsUnique_spPullback (identityChart_isAffine W.V hW) (identityChart_isAffine V.V hV)
    s.1 _ hN (fun c m => chartRingSection X V c • m)
    (fun x => etaleSectionPullbackPub (X' := ofAlgSpace V.V) V.v hX
      (algebraicSpace_isDeligneMumford V.V) M V (identityChart V.V) (chartIdentityPair hX V) x)
    ht (fun a m => chartIdentityPair_pullback_smul hX M V a m) Q hact g hadd hsmul

end HodgeAtoms.Stack
