module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Defs.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.chart_ring_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_situations
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.affine_etale_object_is_scheme_etale_obj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

/-!
# Ring maps out of the inverse image of a structure sheaf, given on charts

Let `x₀` be an object of a Deligne-Mumford stack `X` over a scheme `T`. A map of sheaves of rings out
of the inverse image on `T` of the structure sheaf of `X` is determined by its values on the regular
functions of affine étale charts of `X`, at the morphisms from restrictions of `x₀` to charts.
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
/-- The morphism from the scheme stack of the base of an object classified by that object. -/
local notation "Class" X:max v:max =>
  (show StackInGroupoids.Hom (schemeStack (Pseudofunctor.CoGrothendieck.base v)) X from
    (StackInGroupoids.yonedaEquiv (Pseudofunctor.CoGrothendieck.base v) X).inverse.obj
      (Pseudofunctor.CoGrothendieck.fiber v))

set_option quotPrecheck false in
/-- The classifying morphism of `v` is an étale chart. -/
local notation "IsChart" X:max v:max => IsRepresentableWith (HoldsViaSome @Etale)
  ((StackInGroupoids.yonedaEquiv (Pseudofunctor.CoGrothendieck.base v) X).inverse.obj
    (Pseudofunctor.CoGrothendieck.fiber v))

set_option quotPrecheck false in
local notation "StackChart" X:max v:max hv:max =>
  (AlgebraicSpaceEtaleObject.mk (X := StackInGroupoids.toSchPseudofunctor X)
    (AlgSpace.ofScheme.obj (Pseudofunctor.CoGrothendieck.base v))
    ((StackInGroupoids.yonedaEquiv (Pseudofunctor.CoGrothendieck.base v) X).inverse.obj
      (Pseudofunctor.CoGrothendieck.fiber v)) hv)

set_option quotPrecheck false in
local notation "EtMk" f:max hf:max =>
  (show Scheme.Etale _ from MorphismProperty.Over.mk ⊤ f hf)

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

/-- Two sections of a sheaf are equal if they agree on all objects of a class which covers, up to
isomorphism. -/
private theorem section_eq_of_enoughObjects {D : Type (u + 1)} [SmallCategory D]
    {K : GrothendieckTopology D} (F : Sheaf K (Type (u + 1))) {P : D → Prop}
    (hP : Stacks.CategoryTheory.GrothendieckTopology.HasEnoughObjects K P) {U : D}
    (x y : F.obj.obj (op U))
    (h : ∀ ⦃U₁ : D⦄ (m : U₁ ⟶ U), P U₁ → ∃ (U₂ : D) (j : U₂ ≅ U₁),
      F.obj.map (j.hom ≫ m).op x = F.obj.map (j.hom ≫ m).op y) : x = y := by
  obtain ⟨I, Ui, a, ha, hI⟩ := hP U
  refine (((isSheaf_iff_isSheaf_of_type K F.obj).1 F.property _ ha).isSeparatedFor).ext ?_
  rintro U' m ⟨Y, c, _, ⟨i⟩, rfl⟩
  obtain ⟨U₂, j, hj⟩ := h (a i) (hI i)
  have e : c ≫ a i = (c ≫ j.inv) ≫ j.hom ≫ a i := by simp
  rw [e, op_comp, F.obj.map_comp]
  exact congrArg (F.obj.map (c ≫ j.inv).op) hj

/-- Two maps out of the inverse image of a sheaf of rings are equal if they agree on pulled back
sections over all objects of a class which covers, up to isomorphism. -/
private theorem ringedInverseImage_hom_ext_of_enoughObjects {C D : Type (u + 1)} [SmallCategory C]
    [SmallCategory D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K) {A : Sheaf J CommRingCat.{u + 1}} {A' : Sheaf K CommRingCat.{u + 1}}
    {a a' : (Sheaf.ringedInverseImage g).obj A ⟶ A'} {P : C → Prop}
    (hP : Stacks.CategoryTheory.GrothendieckTopology.HasEnoughObjects J P)
    (h : ∀ V₁ : C, P V₁ → ∃ (V : C) (_ : V ≅ V₁), ∀ (U : D)
      (p : (g.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
      (x : A.obj.obj (op V)),
      cotangentPulledBackRingSections g a p x = cotangentPulledBackRingSections g a' p x) :
    a = a' := by
  apply ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _).injective
  ext V x
  refine section_eq_of_enoughObjects ((sheafCompose J (forget CommRingCat.{u + 1})).obj
    ((Sheaf.ringedDirectImage g).obj A')) hP _ _ fun V₁ m hV₁ => ?_
  obtain ⟨V₂, j, hj⟩ := h V₁ hV₁
  refine ⟨V₂, j, ?_⟩
  refine (NatTrans.naturality_apply ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
    g).homEquiv _ _ a).hom (j.hom ≫ m).op x).symm.trans (Eq.trans ?_ (NatTrans.naturality_apply
      ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _ a').hom
        (j.hom ≫ m).op x))
  refine evaluateDirectImageSection_ext g
    (F := (sheafCompose K (forget CommRingCat.{u + 1})).obj A') (V := V₂) (fun U p => ?_)
  exact (evaluateDirectImageSection_ring g a p _).trans
    ((hj U p _).trans (evaluateDirectImageSection_ring g a' p _).symm)

/-- An affine étale object of a stack is isomorphic to the chart of an object of the stack. -/
private theorem exists_chart_iso_of_isAffineEtaleObject {X : StackInGroupoids.{u}}
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hV : IsAffineEtaleObject V) :
    ∃ (v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)
      (hv : IsAffine v.base ∧ IsChart X v), Nonempty (StackChart X v hv.2 ≅ V) := by
  obtain ⟨A, hA, ⟨e⟩⟩ := (isAffineEtaleObject_iff V).1 hV
  let w : (schemeStack A).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    (ofPresheafHom e.inv.hom).vcomp V.v
  have hw : IsRepresentableWith (HoldsViaSome @Etale) w :=
    compositionRepresentableEtale (ofPresheafHom e.inv.hom) V.v
      ((isEtaleSpaceHom_iff e.inv).1 (iso_isEtaleSpaceHom e.symm)) V.isEtale
  let v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor :=
    ⟨A, (StackInGroupoids.yonedaEquiv A X).functor.obj w⟩
  have hv : IsChart X v :=
    isRepresentableWith_of_iso ((StackInGroupoids.yonedaEquiv A X).unitIso.app w) hw
  let N : StackChart X v hv ⟶ V :=
    (⟨e.inv, ((StackInGroupoids.yonedaEquiv A X).unitIso.app w).symm⟩ :
      EtaleSiteHom (StackChart X v hv) V)
  have h₁ : IsIso (EtaleSiteHom.φ N) := inferInstanceAs (IsIso e.inv)
  have h₂ : IsIso N := etaleSiteHom_isIso_of_underlying_isIso N
  exact ⟨v, ⟨hA, hv⟩, ⟨asIso N⟩⟩

/-- Every point of the inverse image of a chart is given by a section pair. -/
private theorem exists_sectionPair_of_point {X X' : StackInGroupoids.{u}} (g : X'.Hom X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((inducedEtaleGeometricMorphism g hX hX').L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op W)) :
    ∃ q : (sectionPairPresheaf g V hX hX').obj (op W),
      (sectionPairsToEtaleInverseImage hX hX' g V).hom.app (op W) q = p := by
  obtain ⟨ι, -, hι⟩ := exists_sheafifiedRepresentableIso_inducedEtale g hX hX'
  have hιV : ι.inv.app V = sectionPairsToEtaleInverseImage hX hX' g V :=
    (hι V).trans (sectionPairsToEtaleInverseImage_eq hX hX' g V).symm
  rw [← hιV]
  exact ⟨(ι.hom.app V).hom.app (op W) p,
    congrArg (fun f => f.hom.app (op W) p) (ι.hom_inv_id_app V)⟩

/-- Let `x₀` be an object of a Deligne-Mumford stack `X` over a scheme `T`. Two maps of sheaves of
rings from the inverse image on `T` of the structure sheaf of `X` to a sheaf `B` are equal if they
have the same values on the regular functions of the affine étale charts `v` of `X`, at the section
pairs `pr` of the morphisms from étale restrictions of `x₀` to `v`. -/
theorem ringMap_ext_of_sectionPairs {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (x₀ : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)
    (pr : ∀ ⦃r v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor⦄ (a : r ⟶ x₀) (_ : r ⟶ v)
        (ha : Etale a.base) (hv : IsChart X v),
        (sectionPairPresheaf (Class X x₀) (StackChart X v hv) hX (SchemeDM (x₀.base))).obj
          (op (Chart (x₀.base) (EtMk (a.base) ha))))
    (hsurj : ∀ ⦃r v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor⦄ (a : r ⟶ x₀)
        (ha : Etale a.base) (hv : IsChart X v)
        (p : (sectionPairPresheaf (Class X x₀) (StackChart X v hv) hX (SchemeDM (x₀.base))).obj
          (op (Chart (x₀.base) (EtMk (a.base) ha)))), ∃ c : r ⟶ v, pr a c ha hv = p)
    {B : Sheaf (etaleTopology (schemeStack (x₀.base)).toSchPseudofunctor) CommRingCat.{u + 1}}
    {s s' : (Sheaf.ringedInverseImage (inducedEtaleGeometricMorphism (Class X x₀) hX
        (SchemeDM (x₀.base)))).obj (Struct X) ⟶ B}
    (h : ∀ ⦃r v : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor⦄ (a : r ⟶ x₀) (c : r ⟶ v)
      (ha : Etale a.base) (hv : IsAffine v.base ∧ IsChart X v) (f : Γ(v.base, ⊤)),
      cotangentPulledBackRingSections
          (inducedEtaleGeometricMorphism (Class X x₀) hX (SchemeDM (x₀.base))) s
          ((sectionPairsToEtaleInverseImage hX (SchemeDM (x₀.base)) (Class X x₀)
            (StackChart X v hv.2)).hom.app (op (Chart (x₀.base) (EtMk (a.base) ha))) (pr a c ha hv.2))
          ((Fn X (v.base) (StackChart X v hv.2)) f) =
        cotangentPulledBackRingSections
          (inducedEtaleGeometricMorphism (Class X x₀) hX (SchemeDM (x₀.base))) s'
          ((sectionPairsToEtaleInverseImage hX (SchemeDM (x₀.base)) (Class X x₀)
            (StackChart X v hv.2)).hom.app (op (Chart (x₀.base) (EtMk (a.base) ha))) (pr a c ha hv.2))
          ((Fn X (v.base) (StackChart X v hv.2)) f)) : s = s' := by
  refine ringedInverseImage_hom_ext_of_enoughObjects _ etale_hasEnoughObjects fun V₁ hV₁ => ?_
  obtain ⟨v, hv, ⟨j⟩⟩ := exists_chart_iso_of_isAffineEtaleObject V₁ hV₁
  refine ⟨StackChart X v hv.2, j, fun W p x => ?_⟩
  obtain ⟨q, rfl⟩ := exists_sectionPair_of_point _ hX (SchemeDM (x₀.base)) _ W p
  obtain ⟨E, hE, hval, -, -⟩ := exists_chartFunctions.{u}
  obtain ⟨f, hf⟩ := (hE X v.base _ hv.2).2 x
  obtain rfl : (Fn X (v.base) (StackChart X v hv.2)) f = x := (hval X v.base _ hv.2 f).symm.trans hf
  refine section_eq_of_enoughObjects ((sheafCompose _ (forget CommRingCat.{u + 1})).obj B)
    etale_hasEnoughObjects _ _ fun W₁ m hW₁ => ?_
  obtain ⟨S, hS, e, he, ⟨k⟩⟩ := exists_schemeEtaleObj_iso_of_isAffineEtaleObject W₁ hW₁
  refine ⟨Chart (x₀.base) (EtMk e he), k.symm, ?_⟩
  let r : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor :=
    ⟨S, (X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x₀.fiber⟩
  let a : r ⟶ x₀ := ⟨e, 𝟙 _⟩
  obtain ⟨c, hc⟩ := hsurj (r := r) a he hv.2
    ((sectionPairPresheaf (Class X x₀) (StackChart X v hv.2) hX (SchemeDM (x₀.base))).map
      (k.symm.hom ≫ m).op q)
  have key := h a c he hv f
  rw [hc] at key
  exact (pulledBackRingSections_restrict (Class X x₀) hX (SchemeDM (x₀.base)) s (k.symm.hom ≫ m) q
    _).symm.trans (key.trans (pulledBackRingSections_restrict (Class X x₀) hX (SchemeDM (x₀.base)) s'
      (k.symm.hom ≫ m) q _))

end HodgeAtoms.Stack
