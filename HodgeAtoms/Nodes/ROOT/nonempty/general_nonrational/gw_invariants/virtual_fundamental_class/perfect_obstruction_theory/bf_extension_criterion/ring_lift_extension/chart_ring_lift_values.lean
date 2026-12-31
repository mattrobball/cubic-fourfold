module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Defs.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_pulled_back_sections_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.scheme_chart_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.thickening_ring_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.chart_ring_sections

/-!
# Maps to an affine étale chart given by a ring map

Let `t : T ⟶ X` be a morphism from a scheme to a Deligne-Mumford stack, `i : T ⟶ T'` a universal
homeomorphism and `s` a map from the inverse image on `T` of the structure sheaf of `X` to the inverse
image of the structure sheaf of `T'`, compatible with the maps to the structure sheaf of `T`. For an
étale scheme `B` over `T'` with restriction `A` to `T` and a section pair on `A` with values in an
affine étale chart `V` of `X`, the map `s` gives a morphism from `B` to `V`. It extends the morphism
from `A` to `V`, and it is natural.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SchemeDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "Chart" T:max A:max => ((schemeEtaleComparisonFunctor T).obj A).object

set_option quotPrecheck false in
local notation "ChartF" T:max => schemeEtaleComparisonFunctor T ⋙
  inducedFunctor (fun Q : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor => Q.object)

set_option quotPrecheck false in
local notation "Struct" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

set_option quotPrecheck false in
local notation "Geom" i:max =>
  inducedEtaleGeometricMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "PairPoint" i:max B:max =>
  sectionPairsToEtaleInverseImage (SchemeDM _) (SchemeDM _) (schemeStackMap i) (Chart _ B)

set_option quotPrecheck false in
/-- The section of the structure sheaf over a chart given by a regular function. -/
local notation "Fn" X:max S:max U:max =>
  fun f : Γ(S, ⊤) => (toSheafify (etaleTopology (StackInGroupoids.toSchPseudofunctor X))
    (structurePresheaf (StackInGroupoids.toSchPseudofunctor X))).app (op U)
      ((representedGlobalSectionsEvaluation S).symm f)

set_option quotPrecheck false in
/-- The étale object of a stack given by a representable étale morphism from a scheme. -/
local notation "ChartOf" X:max V:max v:max hv:max =>
  (AlgebraicSpaceEtaleObject.mk (X := StackInGroupoids.toSchPseudofunctor X)
    (AlgSpace.ofScheme.obj V) v hv)

/-- Morphisms from a scheme `W` to an affine scheme `V` are given by ring maps, here read through an
isomorphism of the regular functions of `W` with a ring `I`. -/
private theorem exists_hom_of_ringHom {W V : Scheme.{u}} [IsAffine V] {I : Type*} [CommRing I]
    (β : Γ(W, ⊤) →+* I) (hβ : Function.Bijective β) (σ : Γ(V, ⊤) →+* I) :
    ∃ Φ : W ⟶ V, ∀ f : Γ(V, ⊤), β (Φ.appTop f) = σ f := by
  let φ : Γ(V, ⊤) ⟶ Γ(W, ⊤) :=
    CommRingCat.ofHom (((RingEquiv.ofBijective β hβ).symm : I →+* Γ(W, ⊤)).comp σ)
  have h : (W.toSpecΓ ≫ Spec.map φ ≫ V.isoSpec.inv).appTop = φ := by
    have h1 : V.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(V, ⊤)).hom = 𝟙 _ := by
      rw [← Scheme.toSpecΓ_appTop, ← Scheme.Hom.comp_appTop, Scheme.toSpecΓ_isoSpec_inv]
      exact Scheme.Hom.id_appTop
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Category.assoc,
      Scheme.ΓSpecIso_naturality, reassoc_of% h1]
  refine ⟨W.toSpecΓ ≫ Spec.map φ ≫ V.isoSpec.inv, fun f => ?_⟩
  rw [h]
  exact (RingEquiv.ofBijective β hβ).apply_symm_apply (σ f)

variable {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) {T T' : Scheme.{u}}
  (t : (schemeStack T).Hom X) (i : T ⟶ T')
  (s : (Sheaf.ringedInverseImage (inducedEtaleGeometricMorphism t hX (SchemeDM T))).obj (Struct X) ⟶
    (Sheaf.ringedInverseImage (Geom i)).obj (Struct (schemeStack T')))

/-- A section pair on the restriction `A` to `T` of an étale scheme `B` over `T'` with values in an
affine étale chart `V` gives a morphism from `B` to `V` whose pullback of functions is given by `s`. -/
theorem exists_chartMap_of_ringMap [Stacks.AlgebraicGeometry.UniversalHomeomorphism i]
    {A : T.Etale} {B : T'.Etale} {j : A.left ⟶ B.left} (h : IsPullback j A.hom B.hom i)
    {V : Scheme.{u}} [IsAffine V]
    (v : (ofAlgSpace (AlgSpace.ofScheme.obj V)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (p : (sectionPairPresheaf t (ChartOf X V v hv) hX (SchemeDM T)).obj
      (op (Chart T A))) :
    ∃ Φ : B.left ⟶ V, ∀ q : (sectionPairPresheaf (schemeStackMap i) (Chart T' B) (SchemeDM T') (SchemeDM T)).obj
            (op (Chart T A)), q.1 = AlgSpace.ofScheme.map j → ∀ f : Γ(V, ⊤),
          cotangentPulledBackRingSections (Geom i) (𝟙 ((Sheaf.ringedInverseImage (Geom i)).obj
                (Struct (schemeStack T'))))
              ((PairPoint i B).hom.app (op (Chart T A)) q)
              ((Fn (schemeStack T') (B.left) (Chart T' B)) (Φ.appTop f)) =
            cotangentPulledBackRingSections (inducedEtaleGeometricMorphism t hX (SchemeDM T)) s
              ((sectionPairsToEtaleInverseImage hX (SchemeDM T) t (ChartOf X V v hv)).hom.app
                (op (Chart T A)) p)
              ((Fn X V (ChartOf X V v hv)) f) := by
  obtain ⟨ε, hbij, hε, -, -⟩ := exists_chartFunctions.{u}
  obtain ⟨q, hq⟩ := exists_sectionPair_of_scheme i A B j h.w
  have hb := bijective_pulledBackRingSections_of_universalHomeomorphism i h q hq
    (Struct (schemeStack T'))
  obtain ⟨Φ, hΦ⟩ := exists_hom_of_ringHom (W := B.left) (V := V)
    ((cotangentPulledBackRingSections (Geom i) (𝟙 _)
      ((PairPoint i B).hom.app (op (Chart T A)) q)).comp
        (ε (schemeStack T') B.left (Chart T' B).v (Chart T' B).isEtale))
    (hb.comp (hbij _ _ _ _))
    ((cotangentPulledBackRingSections (inducedEtaleGeometricMorphism t hX (SchemeDM T)) s
      ((sectionPairsToEtaleInverseImage hX (SchemeDM T) t (ChartOf X V v hv)).hom.app
        (op (Chart T A)) p)).comp (ε X V v hv))
  refine ⟨Φ, fun q' hq' f => ?_⟩
  obtain rfl : q' = q := sectionPair_ext_of_scheme _ _ _ _ _ _ (hq'.trans hq.symm)
  have e1 := hε (schemeStack T') B.left (Chart T' B).v (Chart T' B).isEtale (Φ.appTop f)
  have e2 := hε X V v hv f
  exact ((congrArg _ e1).symm.trans (hΦ f)).trans (congrArg _ e2)

/-- If `s` is compatible with the maps to the structure sheaf of `T`, the morphism from `B` to `V`
given by `s` extends the morphism from `A` to `V` of the section pair. -/
theorem chartMap_restrict
    (hs : s ≫ (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T')
        (SchemeDM T)).structureMap =
      (inducedEtaleRingedToposMorphism t hX (SchemeDM T)).structureMap)
    {A : T.Etale} {B : T'.Etale} {j : A.left ⟶ B.left} (h : j ≫ B.hom = A.hom ≫ i)
    {V : Scheme.{u}} [IsAffine V]
    (v : (ofAlgSpace (AlgSpace.ofScheme.obj V)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (p : (sectionPairPresheaf t (ChartOf X V v hv) hX (SchemeDM T)).obj
      (op (Chart T A)))
    {c : A.left ⟶ V} (hp : p.1 = AlgSpace.ofScheme.map c) {Φ : B.left ⟶ V}
    (hΦ : ∀ q : (sectionPairPresheaf (schemeStackMap i) (Chart T' B) (SchemeDM T') (SchemeDM T)).obj
              (op (Chart T A)), q.1 = AlgSpace.ofScheme.map j → ∀ f : Γ(V, ⊤),
            cotangentPulledBackRingSections (Geom i) (𝟙 ((Sheaf.ringedInverseImage (Geom i)).obj
                  (Struct (schemeStack T'))))
                ((PairPoint i B).hom.app (op (Chart T A)) q)
                ((Fn (schemeStack T') (B.left) (Chart T' B)) (Φ.appTop f)) =
              cotangentPulledBackRingSections (inducedEtaleGeometricMorphism t hX (SchemeDM T)) s
                ((sectionPairsToEtaleInverseImage hX (SchemeDM T) t (ChartOf X V v hv)).hom.app
                  (op (Chart T A)) p)
                ((Fn X V (ChartOf X V v hv)) f)) :
    j ≫ Φ = c := by
  obtain ⟨ε, hbij, hε, -, hstr⟩ := exists_chartFunctions.{u}
  obtain ⟨q, hq⟩ := exists_sectionPair_of_scheme i A B j h
  refine ext_of_isAffine ?_
  ext f
  refine (hbij (schemeStack T) A.left (Chart T A).v (Chart T A).isEtale).1 ?_
  have h1 := hstr (schemeStack T') (schemeStack T) (schemeStackMap i) (SchemeDM T')
    (SchemeDM T) B.left A.left (Chart T' B).v (Chart T' B).isEtale (Chart T A).v
    (Chart T A).isEtale q j hq (Φ.appTop f)
  have h2 := hstr X (schemeStack T) t hX (SchemeDM T) V A.left v hv (Chart T A).v
    (Chart T A).isEtale p c hp f
  have e1 := hε (schemeStack T') B.left (Chart T' B).v (Chart T' B).isEtale (Φ.appTop f)
  have e2 := hε X V v hv f
  have h3 := ((congrArg _ e1).trans (hΦ q hq f)).trans (congrArg _ e2).symm
  rw [Scheme.Hom.comp_appTop]
  refine h1.symm.trans (Eq.trans ?_ h2)
  rw [← hs]
  refine Eq.trans ?_ (cotangentPulledBackRingSections_comp _ s _ _ _ _ _).symm
  refine Eq.trans ?_ (congrArg _ h3)
  refine Eq.trans ?_ (cotangentPulledBackRingSections_comp (Geom i) (𝟙 _) _ _ _ _ _)
  exact congrArg (fun b => cotangentPulledBackRingSections (Geom i) b
    ((PairPoint i B).hom.app (op (Chart T A)) q)
    (ε (schemeStack T') B.left (Chart T' B).v (Chart T' B).isEtale (Φ.appTop f)))
    (Category.id_comp _).symm

/-- The morphisms to affine étale charts given by `s` are natural in the étale scheme over `T'` and
in the chart. -/
theorem chartMap_natural [Stacks.AlgebraicGeometry.UniversalHomeomorphism i]
    {A₁ A : T.Etale} {B₁ B : T'.Etale} {j₁ : A₁.left ⟶ B₁.left} {j : A.left ⟶ B.left}
    (h₁ : IsPullback j₁ A₁.hom B₁.hom i) (h : j ≫ B.hom = A.hom ≫ i) (m : A₁ ⟶ A) (k : B₁ ⟶ B)
    (hmk : m.left ≫ j = j₁ ≫ k.left)
    {V₁ : Scheme.{u}} [IsAffine V₁]
    (v₁ : (ofAlgSpace (AlgSpace.ofScheme.obj V₁)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (hv₁ : IsRepresentableWith (HoldsViaSome @Etale) v₁)
    {V : Scheme.{u}} [IsAffine V]
    (v : (ofAlgSpace (AlgSpace.ofScheme.obj V)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (N : ChartOf X V₁ v₁ hv₁ ⟶ ChartOf X V v hv) (n : V₁ ⟶ V) (hN : N.φ = AlgSpace.ofScheme.map n)
    (p₁ : (sectionPairPresheaf t (ChartOf X V₁ v₁ hv₁) hX (SchemeDM T)).obj
      (op (Chart T A₁)))
    (p : (sectionPairPresheaf t (ChartOf X V v hv) hX (SchemeDM T)).obj
      (op (Chart T A)))
    (hp : (sectionPairPresheaf t (ChartOf X V v hv) hX (SchemeDM T)).map ((ChartF T).map m).op p =
      ((sectionPairFunctor t hX (SchemeDM T)).map N).hom.app (op (Chart T A₁)) p₁)
    {Φ₁ : B₁.left ⟶ V₁} {Φ : B.left ⟶ V}
    (hΦ₁ : ∀ q : (sectionPairPresheaf (schemeStackMap i) (Chart T' B₁) (SchemeDM T') (SchemeDM T)).obj
              (op (Chart T A₁)), q.1 = AlgSpace.ofScheme.map j₁ → ∀ f : Γ(V₁, ⊤),
            cotangentPulledBackRingSections (Geom i) (𝟙 ((Sheaf.ringedInverseImage (Geom i)).obj
                  (Struct (schemeStack T'))))
                ((PairPoint i B₁).hom.app (op (Chart T A₁)) q)
                ((Fn (schemeStack T') (B₁.left) (Chart T' B₁)) (Φ₁.appTop f)) =
              cotangentPulledBackRingSections (inducedEtaleGeometricMorphism t hX (SchemeDM T)) s
                ((sectionPairsToEtaleInverseImage hX (SchemeDM T) t (ChartOf X V₁ v₁ hv₁)).hom.app
                  (op (Chart T A₁)) p₁)
                ((Fn X V₁ (ChartOf X V₁ v₁ hv₁)) f))
    (hΦ : ∀ q : (sectionPairPresheaf (schemeStackMap i) (Chart T' B) (SchemeDM T') (SchemeDM T)).obj
              (op (Chart T A)), q.1 = AlgSpace.ofScheme.map j → ∀ f : Γ(V, ⊤),
            cotangentPulledBackRingSections (Geom i) (𝟙 ((Sheaf.ringedInverseImage (Geom i)).obj
                  (Struct (schemeStack T'))))
                ((PairPoint i B).hom.app (op (Chart T A)) q)
                ((Fn (schemeStack T') (B.left) (Chart T' B)) (Φ.appTop f)) =
              cotangentPulledBackRingSections (inducedEtaleGeometricMorphism t hX (SchemeDM T)) s
                ((sectionPairsToEtaleInverseImage hX (SchemeDM T) t (ChartOf X V v hv)).hom.app
                  (op (Chart T A)) p)
                ((Fn X V (ChartOf X V v hv)) f)) :
    k.left ≫ Φ = Φ₁ ≫ n := by
  obtain ⟨ε, hbij, hε, hmap, -⟩ := exists_chartFunctions.{u}
  obtain ⟨q, hq⟩ := exists_sectionPair_of_scheme i A B j h
  obtain ⟨q₁, hq₁⟩ := exists_sectionPair_of_scheme i A₁ B₁ j₁ h₁.w
  have hb := bijective_pulledBackRingSections_of_universalHomeomorphism i h₁ q₁ hq₁
    (Struct (schemeStack T'))
  have hpair := sectionPair_restrict_eq_map i m k (c₁ := j₁) (c₂ := j) hmk q₁ hq₁ q hq
  refine ext_of_isAffine ?_
  ext f
  refine (hbij (schemeStack T') B₁.left (Chart T' B₁).v (Chart T' B₁).isEtale).1 (hb.1 ?_)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  -- the left side is the restriction of the value of `s` for the larger chart
  have hL₁ := hmap (schemeStack T') B₁.left B.left (Chart T' B₁).v (Chart T' B₁).isEtale
    (Chart T' B).v (Chart T' B).isEtale ((ChartF T').map k) k.left rfl (Φ.appTop f)
  have hL₂ := pulledBackRingSections_chart_map (schemeStackMap i) (SchemeDM T')
    (SchemeDM T) (𝟙 ((Sheaf.ringedInverseImage (Geom i)).obj (Struct (schemeStack T'))))
    ((ChartF T').map k) (Chart T A₁) q₁
    (ε (schemeStack T') B.left (Chart T' B).v (Chart T' B).isEtale (Φ.appTop f))
  have hL₃ := pulledBackRingSections_restrict (schemeStackMap i) (SchemeDM T')
    (SchemeDM T) (𝟙 ((Sheaf.ringedInverseImage (Geom i)).obj (Struct (schemeStack T'))))
    ((ChartF T).map m) q
    (ε (schemeStack T') B.left (Chart T' B).v (Chart T' B).isEtale (Φ.appTop f))
  have e1 := hε (schemeStack T') B.left (Chart T' B).v (Chart T' B).isEtale (Φ.appTop f)
  have e2 := hε X V v hv f
  have h3 := ((congrArg _ e1).trans (hΦ q hq f)).trans (congrArg _ e2).symm
  have hL₄ := pulledBackRingSections_restrict t hX (SchemeDM T) s ((ChartF T).map m) p
    (ε X V v hv f)
  -- the right side is the value of `s` for the smaller chart
  have hR₁ := hmap X V₁ V v₁ hv₁ v hv N n hN f
  have hR₂ := pulledBackRingSections_chart_map t hX (SchemeDM T) s N (Chart T A₁) p₁ (ε X V v hv f)
  have e1' := hε (schemeStack T') B₁.left (Chart T' B₁).v (Chart T' B₁).isEtale
    (Φ₁.appTop (n.appTop f))
  have e2' := hε X V₁ v₁ hv₁ (n.appTop f)
  have h3' := ((congrArg _ e1').trans (hΦ₁ q₁ hq₁ (n.appTop f))).trans (congrArg _ e2').symm
  refine ((congrArg _ hL₁.symm).trans (hL₂.trans ?_)).trans h3'.symm
  refine (congrArg (fun p => cotangentPulledBackRingSections (Geom i)
    (𝟙 ((Sheaf.ringedInverseImage (Geom i)).obj (Struct (schemeStack T'))))
    ((PairPoint i B).hom.app (op (Chart T A₁)) p)
    (ε (schemeStack T') B.left (Chart T' B).v (Chart T' B).isEtale (Φ.appTop f)))
      hpair.symm).trans ?_
  refine hL₃.trans ((congrArg _ h3).trans (hL₄.symm.trans ?_))
  refine Eq.trans ?_ ((congrArg _ hR₁).symm.trans hR₂).symm
  exact congrArg (fun p => cotangentPulledBackRingSections
    (inducedEtaleGeometricMorphism t hX (SchemeDM T)) s
    ((sectionPairsToEtaleInverseImage hX (SchemeDM T) t (ChartOf X V v hv)).hom.app
      (op (Chart T A₁)) p) (ε X V v hv f)) hp

end HodgeAtoms.Stack
