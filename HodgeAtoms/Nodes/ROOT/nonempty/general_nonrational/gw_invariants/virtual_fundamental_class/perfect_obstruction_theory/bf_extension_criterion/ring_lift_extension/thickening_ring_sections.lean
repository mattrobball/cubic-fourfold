module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Defs.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.section_pair_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_dense_subsite_public.schemeEtaleComparison_denseSubsite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_scheme_chart_dense_subsite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.scheme_chart_pairs
import StacksFrontier.CategoryTheory.Sites.Topos.ToposReplacement
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvariance.DenseSubsite

/-!
# Sections of the inverse image of a sheaf of rings along a universal homeomorphism

For a universal homeomorphism `i : T ⟶ T'` of schemes, the direct image of étale sheaves along `i`
is an equivalence. Hence for a cartesian square of étale charts `A ⟶ B` over `i` and a sheaf of
rings `F` on the étale site of `T'` the pullback `F(B) ⟶ (i⁻¹ F)(A)` is bijective.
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
local notation "Geom" i:max =>
  inducedEtaleGeometricMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "Jet" T:max => etaleTopology (schemeStack T).toSchPseudofunctor

set_option quotPrecheck false in
local notation "PairPoint" i:max B:max =>
  sectionPairsToEtaleInverseImage (SchemeDM _) (SchemeDM _) (schemeStackMap i) (Chart _ B)

/-- The étale schemes over a scheme `T` form a dense subsite of the étale site of its stack. -/
private theorem chartFunctor_isDenseSubsite (T : Scheme.{u}) :
    (ChartF T).IsDenseSubsite T.smallEtaleTopology (Jet T) := by
  have h₁ := schemeEtaleComparison_denseSubsite T
  have h₂ : (inducedFunctor (fun Q : SchemeChartEtaleObjectData
      (schemeStack T).toSchPseudofunctor => Q.object)).IsDenseSubsite
        (schemeObjectSite (schemeStack T).toSchPseudofunctor) (Jet T) :=
    schemeChartsDense (AlgSpace.ofScheme.obj T)
  exact Stacks.CategoryTheory.Functor.isDenseSubsite_comp _
    (schemeObjectSite (schemeStack T).toSchPseudofunctor) _ _ _

/-- Evaluation of a section of a direct image at the pair of a cartesian square of étale charts is
bijective. -/
private theorem evaluate_bijective_of_isPullback {T T' : Scheme.{u}} (i : T ⟶ T') {A : T.Etale}
    {B : T'.Etale} {c : A.left ⟶ B.left} (h : IsPullback c A.hom B.hom i)
    (p : (sectionPairPresheaf (schemeStackMap i) (Chart T' B) (SchemeDM T') (SchemeDM T)).obj
      (op (Chart T A))) (hp : p.1 = AlgSpace.ofScheme.map c)
    (G : Sheaf (Jet T) (Type (u + 1))) :
    Function.Bijective (fun x : ((Geom i).R.obj G).obj.obj (op (Chart T' B)) =>
      evaluateDirectImageSection (Geom i) ((PairPoint i B).hom.app (op (Chart T A)) p) x) :=
  evaluateDirectImageSection_sectionPair_bijective (schemeStackMap i) (SchemeDM T') (SchemeDM T)
    (Chart T' B) (Chart T A) p (sectionPair_bijective_of_isPullback i h p hp) G

/-- Evaluation at pairs of charts is compatible with morphisms of charts. -/
private theorem evaluate_map_of_scheme {T T' : Scheme.{u}} (i : T ⟶ T') {A₁ A₂ : T.Etale}
    {B₁ B₂ : T'.Etale} (m : A₁ ⟶ A₂) (k : B₁ ⟶ B₂) {c₁ : A₁.left ⟶ B₁.left} {c₂ : A₂.left ⟶ B₂.left}
    (hmk : m.left ≫ c₂ = c₁ ≫ k.left)
    (p₁ : (sectionPairPresheaf (schemeStackMap i) (Chart T' B₁) (SchemeDM T') (SchemeDM T)).obj
      (op (Chart T A₁))) (hp₁ : p₁.1 = AlgSpace.ofScheme.map c₁)
    (p₂ : (sectionPairPresheaf (schemeStackMap i) (Chart T' B₂) (SchemeDM T') (SchemeDM T)).obj
      (op (Chart T A₂))) (hp₂ : p₂.1 = AlgSpace.ofScheme.map c₂)
    (G : Sheaf (Jet T) (Type (u + 1))) (x : ((Geom i).R.obj G).obj.obj (op (Chart T' B₂))) :
    evaluateDirectImageSection (Geom i) ((PairPoint i B₁).hom.app (op (Chart T A₁)) p₁)
        (((Geom i).R.obj G).obj.map ((ChartF T').map k).op x) =
      G.obj.map ((ChartF T).map m).op
        (evaluateDirectImageSection (Geom i) ((PairPoint i B₂).hom.app (op (Chart T A₂)) p₂) x) := by
  obtain ⟨ι, -, hι⟩ := exists_sheafifiedRepresentableIso_inducedEtale (schemeStackMap i)
    (SchemeDM T') (SchemeDM T)
  have hιV : ∀ V, ι.inv.app V =
      sectionPairsToEtaleInverseImage (SchemeDM T') (SchemeDM T) (schemeStackMap i) V := fun V =>
    (hι V).trans (sectionPairsToEtaleInverseImage_eq (SchemeDM T') (SchemeDM T)
      (schemeStackMap i) V).symm
  refine (evaluateDirectImageSection_section_map (Geom i) G ((ChartF T').map k) _ x).trans
    (Eq.trans (congrArg (fun q => evaluateDirectImageSection (Geom i) q x) ?_)
      (evaluateDirectImageSection_point_map (Geom i) G ((ChartF T).map m) _ x))
  rw [← hιV, ← hιV]
  have h₁ := congrArg (fun f => f.hom.app (op (Chart T A₁)) p₁) (ι.inv.naturality ((ChartF T').map k))
  have h₂ := NatTrans.naturality_apply (ι.inv.app (Chart T' B₂)).hom ((ChartF T).map m).op p₂
  refine Eq.trans h₁.symm (Eq.trans ?_ h₂)
  exact congrArg (fun q => (ι.inv.app (Chart T' B₂)).hom.app (op (Chart T A₁)) q)
    (sectionPair_restrict_eq_map i m k hmk p₁ hp₁ p₂ hp₂).symm

/-- If base change along `i` of étale schemes is a dense subsite inclusion, the direct image of
étale sheaves along `i` is an equivalence. -/
private theorem isEquivalence_directImage_of_denseSubsite {T T' : Scheme.{u}} (i : T ⟶ T')
    (E : T'.Etale ⥤ T.Etale) (hE : E.IsDenseSubsite T'.smallEtaleTopology T.smallEtaleTopology)
    (c : ∀ B, (E.obj B).left ⟶ B.left) (hc : ∀ B, IsPullback (c B) (E.obj B).hom B.hom i)
    (hnat : ∀ {B₁ B₂ : T'.Etale} (k : B₁ ⟶ B₂), (E.map k).left ≫ c B₂ = c B₁ ≫ k.left) :
    (Geom i).R.IsEquivalence := by
  have hT := chartFunctor_isDenseSubsite T
  have hT' := chartFunctor_isDenseSubsite T'
  have hET : (E ⋙ ChartF T).IsDenseSubsite T'.smallEtaleTopology (Jet T) :=
    Stacks.CategoryTheory.Functor.isDenseSubsite_comp _ T.smallEtaleTopology _ _ _
  have hcont' : (ChartF T').IsContinuous T'.smallEtaleTopology (Jet T') :=
    Functor.IsDenseSubsite.instIsContinuous _ _ _
  have hcont : (E ⋙ ChartF T).IsContinuous T'.smallEtaleTopology (Jet T) :=
    Functor.IsDenseSubsite.instIsContinuous _ _ _
  let P := (ChartF T').sheafPushforwardContinuous (Type (u + 1)) T'.smallEtaleTopology (Jet T')
  let Q := (E ⋙ ChartF T).sheafPushforwardContinuous (Type (u + 1)) T'.smallEtaleTopology (Jet T)
  have hP : P.IsEquivalence := inferInstance
  have hQ : Q.IsEquivalence := inferInstance
  choose p hp using fun B => exists_sectionPair_of_scheme i (E.obj B) B (c B) (hc B).w
  let τ : (Geom i).R ⋙ P ⟶ Q :=
    { app := fun G => ⟨
        { app := fun B => TypeCat.ofHom fun x =>
            evaluateDirectImageSection (Geom i)
              ((PairPoint i B.unop).hom.app (op (Chart T (E.obj B.unop))) (p B.unop)) x
          naturality := by
            intro B₂ B₁ k
            ext x
            exact evaluate_map_of_scheme i (E.map k.unop) k.unop (hnat k.unop) (p _) (hp _) (p _)
              (hp _) G x }⟩
      naturality := by
        intro G G' f
        ext B x
        exact evaluateDirectImageSection_map (Geom i) f _ x }
  have hτ : ∀ G, IsIso (τ.app G) := by
    intro G
    have h : IsIso ((sheafToPresheaf T'.smallEtaleTopology (Type (u + 1))).map (τ.app G)) := by
      have : ∀ B, IsIso (((sheafToPresheaf T'.smallEtaleTopology (Type (u + 1))).map
          (τ.app G)).app B) := fun B =>
        (CategoryTheory.isIso_iff_bijective _).2
          (evaluate_bijective_of_isPullback i (hc B.unop) (p B.unop) (hp B.unop) G)
      exact NatIso.isIso_of_isIso_app _
    exact isIso_of_reflects_iso (τ.app G) (sheafToPresheaf T'.smallEtaleTopology (Type (u + 1)))
  have hτ' : IsIso τ := NatIso.isIso_of_isIso_app τ
  have hRP : ((Geom i).R ⋙ P).IsEquivalence := Functor.isEquivalence_of_iso (asIso τ).symm
  exact Functor.isEquivalence_of_comp_right _ P

/-- The direct image of étale sheaves along a universal homeomorphism of schemes is an
equivalence. -/
theorem isEquivalence_directImage_of_universalHomeomorphism {T T' : Scheme.{u}} (i : T ⟶ T')
    [Stacks.AlgebraicGeometry.UniversalHomeomorphism i] : (Geom i).R.IsEquivalence :=
  isEquivalence_directImage_of_denseSubsite i (Stacks.EtaleCohomology.smallEtaleBaseChange i)
    (Stacks.EtaleCohomology.isDenseSubsite_of_universalHomeomorphism i)
    (fun B => pullback.fst B.hom i) (fun B => IsPullback.of_hasPullback B.hom i)
    (fun k => (Stacks.EtaleCohomology.isPullback_smallEtaleBaseChange_map_left i k).w.symm)

/-- Let `i : T ⟶ T'` be a universal homeomorphism of schemes and `A ⟶ B` the restriction to `T` of
an étale chart `B` of `T'`. For a sheaf of rings `F` on the étale site of `T'` the pullback of
sections `F(B) ⟶ (i⁻¹ F)(A)` is bijective. -/
theorem bijective_pulledBackRingSections_of_universalHomeomorphism {T T' : Scheme.{u}} (i : T ⟶ T')
    [Stacks.AlgebraicGeometry.UniversalHomeomorphism i] {A : T.Etale} {B : T'.Etale} {c : A.left ⟶ B.left}
    (h : IsPullback c A.hom B.hom i)
    (p : (sectionPairPresheaf (schemeStackMap i) (Chart T' B) (SchemeDM T') (SchemeDM T)).obj
      (op (Chart T A))) (hp : p.1 = AlgSpace.ofScheme.map c)
    (F : Sheaf (Jet T') CommRingCat.{u + 1}) :
    Function.Bijective (cotangentPulledBackRingSections (Geom i)
      (𝟙 ((Sheaf.ringedInverseImage (Geom i)).obj F))
      ((PairPoint i B).hom.app (op (Chart T A)) p)) := by
  have hR := isEquivalence_directImage_of_universalHomeomorphism i
  have hL : (Geom i).L.IsEquivalence := (Geom i).adj.isEquivalence_left_of_isEquivalence_right
  have hunit : IsIso ((Geom i).adj.unit.app
      ((sheafCompose (Jet T') (forget CommRingCat.{u + 1})).obj F)) := inferInstance
  have h₁ : ∀ x, evaluateDirectImageSection
      (F := (sheafCompose (Jet T) (forget CommRingCat.{u + 1})).obj
        ((Sheaf.ringedInverseImage (Geom i)).obj F)) (Geom i)
      ((PairPoint i B).hom.app (op (Chart T A)) p)
      (((Geom i).adj.unit.app ((sheafCompose (Jet T') (forget CommRingCat.{u + 1})).obj
        F)).hom.app (op (Chart T' B)) x) =
      cotangentPulledBackRingSections (Geom i) (𝟙 ((Sheaf.ringedInverseImage (Geom i)).obj F))
        ((PairPoint i B).hom.app (op (Chart T A)) p) x := by
    intro x
    refine Eq.trans ?_ (evaluateDirectImageSection_ring (Geom i)
      (𝟙 ((Sheaf.ringedInverseImage (Geom i)).obj F)) _ x)
    rw [Adjunction.homEquiv_id, ← Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction_unit_forget]
    rfl
  have h₂ : Function.Bijective (fun x => ((Geom i).adj.unit.app
      ((sheafCompose (Jet T') (forget CommRingCat.{u + 1})).obj F)).hom.app (op (Chart T' B)) x) := by
    have : IsIso (((sheafToPresheaf (Jet T') (Type (u + 1))).map ((Geom i).adj.unit.app
      ((sheafCompose (Jet T') (forget CommRingCat.{u + 1})).obj F))).app (op (Chart T' B))) :=
        inferInstance
    exact (CategoryTheory.isIso_iff_bijective _).1 this
  have h₃ := (evaluate_bijective_of_isPullback i h p hp
    ((sheafCompose (Jet T) (forget CommRingCat.{u + 1})).obj
      ((Sheaf.ringedInverseImage (Geom i)).obj F))).comp h₂
  exact (funext h₁ : _ = _) ▸ h₃

end HodgeAtoms.Stack
