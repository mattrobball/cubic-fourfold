module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».chow.stack_points.eqvGen_rel_iff
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_has_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_has_isos
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_unique_component_length_one
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.etale_chart_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.two_yoneda_schemeStack

public section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {X : StackInGroupoids.{u}}

/-- The value of a map `f : h_W ⟶ X` at `i ≫ z` is the restriction along `i` of its value at `z`. -/
theorem nonempty_chartValue_restrict {W N L : Scheme.{u}} (f : StackInGroupoids.Hom (schemeStack W) X)
    (i : L ⟶ N) (z : N ⟶ W) :
    Nonempty ((X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj ((f.app ⟨op N⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (N ⟶ W)) from ⟨⟨z⟩⟩)) ≅
      (f.app ⟨op L⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (L ⟶ W)) from ⟨⟨i ≫ z⟩⟩)) :=
  ⟨((Cat.Hom.toNatIso (f.naturality i.op.toLoc)).app
    (show ULift.{u + 1} (Discrete (N ⟶ W)) from ⟨⟨z⟩⟩)).symm⟩

/-- The value of `f : h_W ⟶ X` at `z` is the restriction along `z` of its value at the identity. -/
theorem nonempty_chartValue_identity {W N : Scheme.{u}} (f : StackInGroupoids.Hom (schemeStack W) X)
    (z : N ⟶ W) :
    Nonempty ((X.toSchPseudofunctor.map z.op.toLoc).toFunctor.obj ((f.app ⟨op W⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)) ≅
      (f.app ⟨op N⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (N ⟶ W)) from ⟨⟨z⟩⟩)) := by
  obtain ⟨e⟩ := nonempty_chartValue_restrict f z (𝟙 W)
  exact ⟨e ≪≫ (f.app ⟨op N⟩).toFunctor.mapIso (eqToIso (by rw [Category.comp_id]))⟩

/-- Two scheme points with the same image in `|X|` are the images of geometric points over one algebraically closed
field with isomorphic values in `X`. -/
theorem exists_common_geometricPoint {W T : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack W) X)
    (t : StackInGroupoids.Hom (schemeStack T) X) (w : W) (x : T)
    (h : StackPoints.ofScheme a w = StackPoints.ofScheme t x) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (w' : Spec (CommRingCat.of K) ⟶ W)
      (s : Spec (CommRingCat.of K) ⟶ T), (∀ k, w' k = w) ∧ (∀ k, s k = x) ∧
      Nonempty ((a.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K) ⟶ W)) from ⟨⟨w'⟩⟩) ≅
        (t.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K) ⟶ T)) from ⟨⟨s⟩⟩)) := by
  rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj] at h
  obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.1 (StackPoints.eqvGen_rel_iff.1 (StackPoints.mk_eq_mk.1 h))
  obtain ⟨k, hk, ⟨eK⟩⟩ := hL
  let _ : Field k := hk.toField
  let r : Spec (CommRingCat.of (AlgebraicClosure k)) ⟶ L :=
    Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) ≫ eK.inv
  obtain ⟨a₁⟩ := nonempty_chartValue_identity a (W.fromSpecResidueField w)
  obtain ⟨a₂⟩ := nonempty_chartValue_restrict a i (W.fromSpecResidueField w)
  obtain ⟨a₃⟩ := nonempty_chartValue_restrict a r (i ≫ W.fromSpecResidueField w)
  obtain ⟨t₁⟩ := nonempty_chartValue_identity t (T.fromSpecResidueField x)
  obtain ⟨t₂⟩ := nonempty_chartValue_restrict t j (T.fromSpecResidueField x)
  obtain ⟨t₃⟩ := nonempty_chartValue_restrict t r (j ≫ T.fromSpecResidueField x)
  let F := X.toSchPseudofunctor
  let e' := a₂.symm ≪≫ (F.map i.op.toLoc).toFunctor.mapIso a₁.symm ≪≫ e ≪≫
    (F.map j.op.toLoc).toFunctor.mapIso t₁ ≪≫ t₂
  refine ⟨AlgebraicClosure k, inferInstance, inferInstance, r ≫ i ≫ W.fromSpecResidueField w,
    r ≫ j ≫ T.fromSpecResidueField x, fun z => ?_, fun z => ?_,
    ⟨a₃.symm ≪≫ (F.map r.op.toLoc).toFunctor.mapIso e' ≪≫ t₃⟩⟩
  · rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact W.fromSpecResidueField_apply w _
  · rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact T.fromSpecResidueField_apply x _

/-- Let `a : h_W ⟶ X` be étale and `t : h_T ⟶ X` any map from a scheme. If a point `x` of `T` has the same image in
`|X|` as a point of `W`, then an affine scheme étale over `T` at `x` maps to `W` over `X`. -/
theorem exists_affine_etale_chart_lift {W T : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack W) X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a) (t : StackInGroupoids.Hom (schemeStack T) X) (w : W) (x : T)
    (h : StackPoints.ofScheme a w = StackPoints.ofScheme t x) :
    ∃ (O : Scheme.{u}) (_ : IsAffine O) (p : O ⟶ T) (v : O ⟶ W) (o : O), Etale p ∧ p o = x ∧
      Nonempty ((show (schemeStack O).toSchPseudofunctor ⟶ X.toSchPseudofunctor from
          (schemeStackMap v).vcomp a) ≅
        (show (schemeStack O).toSchPseudofunctor ⟶ X.toSchPseudofunctor from (schemeStackMap p).vcomp t)) := by
  obtain ⟨K, _, _, w', s, -, hs, he⟩ := exists_common_geometricPoint a t w x h
  obtain ⟨O, p, v, l, hp, hl, ⟨e⟩⟩ := exists_etale_chart_through_point a ha t w' s he
  let y : Spec (CommRingCat.of K) := default
  have hy : p (l y) = x := by
    rw [← Scheme.Hom.comp_apply, hl]
    exact hs y
  obtain ⟨R, f, hf, ⟨o, ho⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (U := (⊤ : O.Opens))
    (by trivial : l y ∈ (⊤ : O.Opens))
  obtain ⟨e₁⟩ := nonempty_chartValue_restrict a f v
  obtain ⟨e₂⟩ := nonempty_chartValue_restrict t f p
  refine ⟨Spec R, inferInstance, f ≫ p, f ≫ v, o, inferInstance, ?_, ⟨strongTrans_iso_of_schemeStack_id _ _ ?_⟩⟩
  · rw [Scheme.Hom.comp_apply, ho, hy]
  · have h₁ : (((schemeStackMap (f ≫ v)).vcomp a).app ⟨op (Spec R)⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩ =
        (a.app ⟨op (Spec R)⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Spec R ⟶ W)) from ⟨⟨𝟙 _ ≫ f ≫ v⟩⟩) := rfl
    have h₂ : (((schemeStackMap (f ≫ p)).vcomp t).app ⟨op (Spec R)⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩ =
        (t.app ⟨op (Spec R)⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Spec R ⟶ T)) from ⟨⟨𝟙 _ ≫ f ≫ p⟩⟩) := rfl
    rw [Category.id_comp] at h₁ h₂
    exact eqToIso h₁ ≪≫ e₁.symm ≪≫ (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e.symm ≪≫ e₂ ≪≫
      eqToIso h₂.symm

/-- Isomorphic maps from a scheme give the same points of a stack. -/
theorem ofScheme_eq_of_iso {W : Scheme.{u}} {a b : StackInGroupoids.Hom (schemeStack W) X}
    (e : (show (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor from a) ≅ b) (w : W) :
    StackPoints.ofScheme a w = StackPoints.ofScheme b w := by
  have h := pointOfScheme_eq_of_iso e w
  rwa [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme] at h

/-- The point given by `v o` under `a` is the point given by `o` under the composite. -/
theorem ofScheme_schemeStackMap_vcomp {W O : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack W) X)
    (v : O ⟶ W) (o : O) :
    StackPoints.ofScheme ((schemeStackMap v).vcomp a) o = StackPoints.ofScheme a (v o) :=
  StackPoints.ofScheme_precomp a v o

/-- The image of an étale map from a scheme is open in the points of a stack. -/
theorem isOpen_range_ofScheme {W : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack W) X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a) :
    @IsOpen _ (StackPoints.instTopologicalSpace X) (Set.range (StackPoints.ofScheme a)) := by
  rw [StackPoints.isOpen_iff_ofScheme]
  intro T t
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨w, hw⟩
  obtain ⟨O, -, p, v, o, hp, ho, ⟨e⟩⟩ := exists_affine_etale_chart_lift a ha t w x hw
  refine ⟨Set.range p, ?_, (Scheme.Hom.isOpenMap p).isOpen_range, ⟨o, ho⟩⟩
  rintro _ ⟨o', rfl⟩
  refine ⟨v o', ?_⟩
  rw [← ofScheme_schemeStackMap_vcomp, ← ofScheme_schemeStackMap_vcomp]
  exact ofScheme_eq_of_iso e o'

/-- Every point of a Deligne–Mumford stack lies on an affine étale chart. -/
theorem exists_affine_etale_chart_point (hX : IsDeligneMumford X) (z : StackPoints X) :
    ∃ (A : Scheme.{u}) (_ : IsAffine A) (v : StackInGroupoids.Hom (schemeStack A) X)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) v) (d : A), StackPoints.ofScheme v d = z := by
  obtain ⟨U, p, hE, hS⟩ := hX.exists_etale_atlas
  have hSm : IsRepresentableWith (HoldsViaSome @Smooth) p := by
    refine ⟨hE.1, hE.2.1, fun T s => ?_⟩
    obtain ⟨R, π, hπ⟩ := hE.2.2 T s
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  obtain ⟨y, hy⟩ := smoothAtlas_pointOfScheme_surjective X ⟨U, p, hSm, hS⟩ z
  obtain ⟨R, f, hf, ⟨d, hd⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (U := (⊤ : U.Opens))
    (by trivial : (y : U) ∈ (⊤ : U.Opens))
  refine ⟨Spec R, inferInstance, (schemeStackMap f).vcomp p,
    compositionRepresentableEtale _ _ (schemeStackMap_representableEtale f) hE, d, ?_⟩
  rw [ofScheme_schemeStackMap_vcomp, hd]
  exact (dmFiniteTypeProperStacks_pointOfScheme _ _).symm.trans hy

/-- A covering sieve of the small étale site is jointly surjective on points. -/
theorem exists_point_lift_of_mem_etaleTopology (F : SchPseudofunctor.{u}) {Q : AlgebraicSpaceEtaleObject F}
    {S : Sieve Q} (hS : S ∈ etaleTopology F Q) (x : Points Q.V.obj) :
    ∃ (W : AlgebraicSpaceEtaleObject F) (g : W ⟶ Q), S g ∧
      ∃ y : Points W.V.obj, Points.map (EtaleSiteHom.φ g).hom y = x := by
  have := etalePrecoverage_stableComposition F
  have := etalePrecoverage_stableBaseChange F
  have := etalePrecoverage_hasPullbacks F
  have := etalePrecoverage_hasIsos F
  obtain ⟨R, hR, hRS⟩ :=
    (Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition (J := etalePrecoverage F)).1 hS
  obtain ⟨W, g, hg, y, hy⟩ := hR.2 x
  exact ⟨W, g, hRS W g hg, y, hy⟩

/-- The map on points of a composite is the composite of the maps on points. -/
theorem points_map_comp {F G H : SchemePresheaf.{u}} (φ : F ⟶ G) (ψ : G ⟶ H) (x : Points F) :
    Points.map (φ ≫ ψ) x = Points.map ψ (Points.map φ x) := by
  obtain ⟨a, rfl⟩ := Points.exists_rep x
  rw [Points.map_mk, Points.map_mk, Points.map_mk]
  rfl

/-- The identity induces the identity on points. -/
theorem points_map_id {F : SchemePresheaf.{u}} (x : Points F) : Points.map (𝟙 F) x = x := by
  obtain ⟨a, rfl⟩ := Points.exists_rep x
  rw [Points.map_mk]
  rfl

end HodgeAtoms.Stack
