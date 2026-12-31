module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.point_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.inverse_image_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_local_unit_span
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}

/-- A splitting of a module on an étale slice pulls back along a section pair,
with its matrix of coefficients pulled back entry by entry. -/
theorem etaleSplitting_pullback (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (Y : Mod(X.toSchPseudofunctor)) (Z₁ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (Z₂ : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (u : (sectionPairPresheaf g Z₁ hX hX').obj (op Z₂)) {n : ℕ}
    (y : Fin n → Y.val.obj (op Z₁)) :
  let y' := fun k => etaleSectionPullbackPub g hX hX' Y Z₁ Z₂ u (y k)
  let Y₂ := (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj Y
  let φ := inducedEtaleRingedToposMorphism g hX hX'
  let q := (sectionPairsToEtaleInverseImage hX hX' g Z₁).hom.app (op Z₂) u
  let c := cotangentPulledBackRingSections φ.geometric φ.structureMap q
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := Z₁
  ∀ (ι : Fin n → (𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z))) ⟶
      (SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj Y))
    (π : Fin n → ((SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj Y ⟶
      𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z))))),
    ∑ k, π k ≫ ι k = 𝟙 _ →
    (∀ k, (ι k).val.app (op (Over.mk (𝟙 Z))) (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))) = y k) →
  let R := structureSheafCommRing X'.toSchPseudofunctor
  let Z := Z₂
  ∃ (ι' : Fin n → (𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z))) ⟶
      (SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj Y₂))
    (π' : Fin n → ((SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj Y₂ ⟶
      𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z))))),
    ∑ k, π' k ≫ ι' k = 𝟙 _ ∧
    (∀ k, (ι' k).val.app (op (Over.mk (𝟙 Z))) (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))) = y' k) ∧
    ∀ i k, c ((π i).val.app (op (Over.mk (𝟙 Z₁))) (y k)) =
      (π' i).val.app (op (Over.mk (𝟙 Z))) ((ι' k).val.app (op (Over.mk (𝟙 Z)))
        (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z))))) := by
  have general : ∀ {C D : Type 1} [SmallCategory C] [SmallCategory D] [HasBinaryProducts C]
      {J : GrothendieckTopology C} {K : GrothendieckTopology D}
      [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
      [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
      [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
      [HasSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
      {R₁ : Sheaf J CommRingCat.{1}} {R₂ : Sheaf K CommRingCat.{1}}
      (φ : Sheaf.RingedToposMorphism R₁ R₂)
      (M : SheafOfModules.{1} (ringCatSheaf R₁)) (V : C) (U : D)
      [(J.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
      [(K.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
      [HasWeakSheafify (J.over V) AddCommGrpCat.{1}] [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{1}]
      [HasWeakSheafify (K.over U) AddCommGrpCat.{1}] [(K.over U).WEqualsLocallyBijective AddCommGrpCat.{1}]
      (q : (φ.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj V))).obj.obj (op U))
      (s : Fin n → M.val.obj (op V))
      (ι : Fin n → (𝟙_ (SheafOfModules.{1} (ringCatSheaf (R₁.over V))) ⟶
          (SheafOfModules.overFunctor.{1} (ringCatSheaf R₁) V).obj M))
      (π : Fin n → ((SheafOfModules.overFunctor.{1} (ringCatSheaf R₁) V).obj M ⟶
          𝟙_ (SheafOfModules.{1} (ringCatSheaf (R₁.over V))))),
      ∑ k, π k ≫ ι k = 𝟙 _ →
      (∀ k, (ι k).val.app (op (Over.mk (𝟙 V)))
        (1 : (ringCatSheaf (R₁.over V)).obj.obj (op (Over.mk (𝟙 V)))) = s k) →
      ∃ (ι' : Fin n → (𝟙_ (SheafOfModules.{1} (ringCatSheaf (R₂.over U))) ⟶
          (SheafOfModules.overFunctor.{1} (ringCatSheaf R₂) U).obj ((Sheaf.modulePullback R₁ R₂ φ).obj M)))
        (π' : Fin n → ((SheafOfModules.overFunctor.{1} (ringCatSheaf R₂) U).obj ((Sheaf.modulePullback R₁ R₂ φ).obj M) ⟶
          𝟙_ (SheafOfModules.{1} (ringCatSheaf (R₂.over U))))),
        ∑ k, π' k ≫ ι' k = 𝟙 _ ∧
        (∀ k, (ι' k).val.app (op (Over.mk (𝟙 U)))
          (1 : (ringCatSheaf (R₂.over U)).obj.obj (op (Over.mk (𝟙 U)))) = modulePullbackPointValue φ M q (s k)) ∧
        ∀ i k, cotangentPulledBackRingSections φ.geometric φ.structureMap q ((π i).val.app (op (Over.mk (𝟙 V))) (s k)) =
          (π' i).val.app (op (Over.mk (𝟙 U))) ((ι' k).val.app (op (Over.mk (𝟙 U)))
            (1 : (ringCatSheaf (R₂.over U)).obj.obj (op (Over.mk (𝟙 U))))) := by
    intro C D _ _ _ J K _ _ _ _ _ _ R₁ R₂ φ M V U _ _ _ _ _ _ q s ι π hsplit hs
    let _ : (Sheaf.modulePullback R₁ R₂ φ).Monoidal := Sheaf.modulePullbackMonoidal R₁ R₂ φ
    let M₂ := (Sheaf.modulePullback R₁ R₂ φ).obj M
    let c := cotangentPulledBackRingSections φ.geometric φ.structureMap q
    let s' := fun k => modulePullbackPointValue φ M q (s k)
    let O₁ := 𝟙_ (SheafOfModules.{1} (ringCatSheaf R₁))
    let O₂ := 𝟙_ (SheafOfModules.{1} (ringCatSheaf R₂))
    let x : Fin n → (SheafOfModules.dual M).val.obj (op V) :=
      fun i => (SheafOfModules.ihomObjEquiv M O₁ V).symm (π i)
    let κ := monoidalInternalDualComparison (Sheaf.modulePullback R₁ R₂ φ) M
    let x' : Fin n → (SheafOfModules.dual M₂).val.obj (op U) :=
      fun i => κ.val.app (op U) (modulePullbackPointValue φ (SheafOfModules.dual M) q (x i))
    let π' : Fin n → ((SheafOfModules.overFunctor.{1} (ringCatSheaf R₂) U).obj M₂ ⟶
        𝟙_ (SheafOfModules.{1} (ringCatSheaf (R₂.over U)))) :=
      fun i => SheafOfModules.ihomObjEquiv M₂ O₂ U (x' i)
    let ι' : Fin n → (𝟙_ (SheafOfModules.{1} (ringCatSheaf (R₂.over U))) ⟶
        (SheafOfModules.overFunctor.{1} (ringCatSheaf R₂) U).obj M₂) :=
      fun k => (M₂.over U).unitHomEquiv.symm ((M₂.overSectionsEquiv U).symm (s' k))
    have hι'_app : ∀ (k : Fin n) (F : Over U) (r : (ringCatSheaf R₂).obj.obj (op F.left)),
        (ι' k).val.app (op F) r = r • M₂.val.map F.hom.op (s' k) :=
      fun k F r => TauCeti.SheafOfModules.unitHomEquiv_symm_overSectionsEquiv_symm_val_app (s' k) F r
    have hs' : ∀ k, (ι' k).val.app (op (Over.mk (𝟙 U)))
        (1 : (ringCatSheaf (R₂.over U)).obj.obj (op (Over.mk (𝟙 U)))) = s' k := by
      intro k
      refine (hι'_app k (Over.mk (𝟙 U)) (1 : (ringCatSheaf R₂).obj.obj (op U))).trans ?_
      refine (one_smul ((ringCatSheaf R₂).obj.obj (op U))
        (show M₂.val.obj (op U) from M₂.val.map (Over.mk (𝟙 U)).hom.op (s' k))).trans ?_
      refine (PresheafOfModules.presheaf_map_apply_coe M₂.val _ (s' k)).symm.trans ?_
      simp only [PresheafOfModules.presheaf_obj_coe, Over.mk_left, Over.mk_hom, op_id,
        CategoryTheory.Functor.map_id, AddCommGrpCat.hom_id]
      rfl
    have hπ_id : ∀ (i : Fin n) (m : M.val.obj (op V)),
        evaluateSheafDualSection R₁ M V m (x i) = (π i).val.app (op (Over.mk (𝟙 V))) m := by
      intro i m
      refine (evaluateSheafDualSection_eq M V m (x i)).trans ?_
      exact congrArg (fun k : M.over V ⟶ O₁.over V => k.val.app (op (Over.mk (𝟙 V))) m)
        ((SheafOfModules.ihomObjEquiv M O₁ V).apply_symm_apply (π i))
    have hπ'_id : ∀ (i : Fin n) (z : M₂.val.obj (op U)),
        (π' i).val.app (op (Over.mk (𝟙 U))) z = evaluateSheafDualSection R₂ M₂ U z (x' i) :=
      fun i z => (evaluateSheafDualSection_eq M₂ U z (x' i)).symm
    have he' : ∀ i k, c ((π i).val.app (op (Over.mk (𝟙 V))) (s k)) =
        (π' i).val.app (op (Over.mk (𝟙 U))) ((ι' k).val.app (op (Over.mk (𝟙 U)))
          (1 : (ringCatSheaf (R₂.over U)).obj.obj (op (Over.mk (𝟙 U))))) := by
      intro i k
      rw [hs' k, hπ'_id i (s' k)]
      exact (congrArg c (hπ_id i (s k)).symm).trans
        (evaluateSheafDualSection_pointValue φ M q (s k) (x i)).symm
    have hπ_eval : ∀ (i : Fin n) {W : C} (h : W ⟶ V) (m : M.val.obj (op W)),
        (π i).val.app (op (Over.mk h)) m =
          evaluateSheafDualSection R₁ M W m ((SheafOfModules.dual M).val.map h.op (x i)) := by
      intro i W h m
      refine Eq.trans ?_ (evaluateSheafDualSection_eq M W m ((SheafOfModules.dual M).val.map h.op (x i))).symm
      refine Eq.trans ?_ (SheafOfModules.ihomObjEquiv_map_app M O₁ (x i) h (𝟙 W) m).symm
      have hix : SheafOfModules.ihomObjEquiv M O₁ V (x i) = π i :=
        (SheafOfModules.ihomObjEquiv M O₁ V).apply_symm_apply (π i)
      have key : ∀ h' : W ⟶ V, h' = h →
          (π i).val.app (op (Over.mk h)) m =
            (SheafOfModules.ihomObjEquiv M O₁ V (x i)).val.app (op (Over.mk h')) m := by
        rintro _ rfl
        rw [hix]
        rfl
      exact key (𝟙 W ≫ h) (Category.id_comp h)
    have hπ'_eval : ∀ (i : Fin n) {U' : D} (f : U' ⟶ U) (z : M₂.val.obj (op U')),
        (π' i).val.app (op (Over.mk f)) z =
          evaluateSheafDualSection R₂ M₂ U' z ((SheafOfModules.dual M₂).val.map f.op (x' i)) := by
      intro i U' f z
      refine Eq.trans ?_ (evaluateSheafDualSection_eq M₂ U' z ((SheafOfModules.dual M₂).val.map f.op (x' i))).symm
      refine Eq.trans ?_ (SheafOfModules.ihomObjEquiv_map_app M₂ O₂ (x' i) f (𝟙 U') z).symm
      have key : ∀ f' : U' ⟶ U, f' = f →
          (π' i).val.app (op (Over.mk f)) z = (π' i).val.app (op (Over.mk f')) z := by
        rintro _ rfl
        rfl
      exact key (𝟙 U' ≫ f) (Category.id_comp f)
    have hι_app : ∀ (k : Fin n) {W : C} (h : W ⟶ V) (a : (ringCatSheaf R₁).obj.obj (op W)),
        (show M.val.obj (op W) from (ι k).val.app (op (Over.mk h)) a) =
          a • (show M.val.obj (op W) from M.val.map h.op (s k)) := by
      intro k W h a
      have h1 : (show M.val.obj (op W) from (ι k).val.app (op (Over.mk h)) a) =
          a • (show M.val.obj (op W) from (ι k).val.app (op (Over.mk h))
            (1 : (ringCatSheaf R₁).obj.obj (op W))) := by
        have ha1 : a • (1 : (ringCatSheaf R₁).obj.obj (op W)) = a := mul_one a
        exact (congrArg ((ι k).val.app (op (Over.mk h))).hom ha1.symm).trans
          (((ι k).val.app (op (Over.mk h))).hom.map_smul a (1 : (ringCatSheaf R₁).obj.obj (op W)))
      refine h1.trans (congrArg (a • ·) ?_)
      have hnat := PresheafOfModules.naturality_apply (ι k).val
        (Over.homMk h (Category.comp_id h) : Over.mk h ⟶ Over.mk (𝟙 V)).op
        (1 : (ringCatSheaf (R₁.over V)).obj.obj (op (Over.mk (𝟙 V))))
      have hmap1 : ((ringCatSheaf R₁).obj.map h.op)
          (1 : (ringCatSheaf R₁).obj.obj (op V)) =
          (1 : (ringCatSheaf R₁).obj.obj (op W)) := map_one _
      rw [hs k] at hnat
      exact (congrArg ((ι k).val.app (op (Over.mk h))).hom hmap1.symm).trans hnat
    have sum_app_over₁ : ∀ {W : C} (h : W ⟶ V) (m : M.val.obj (op W)),
        (∑ k, π k ≫ ι k).val.app (op (Over.mk h)) m =
          ∑ k, (ι k).val.app (op (Over.mk h)) ((π k).val.app (op (Over.mk h)) m) := fun h m =>
      map_sum (AddMonoidHom.mk' (fun g : M.over V ⟶ M.over V => (g.val.app (op (Over.mk h))).hom m)
        fun _ _ => rfl) (fun k => π k ≫ ι k) Finset.univ
    have sum_app_over₂ : ∀ {U' : D} (f : U' ⟶ U) (z : M₂.val.obj (op U')),
        (∑ k, π' k ≫ ι' k).val.app (op (Over.mk f)) z =
          ∑ k, (ι' k).val.app (op (Over.mk f)) ((π' k).val.app (op (Over.mk f)) z) := fun f z =>
      map_sum (AddMonoidHom.mk' (fun g : M₂.over U ⟶ M₂.over U => (g.val.app (op (Over.mk f))).hom z)
        fun _ _ => rfl) (fun k => π' k ≫ ι' k) Finset.univ
    let α : (SheafOfModules.overFunctor.{1} (ringCatSheaf R₂) U).obj M₂ ⟶
        (SheafOfModules.overFunctor.{1} (ringCatSheaf R₂) U).obj M₂ := ∑ k, π' k ≫ ι' k
    have hpt : ∀ (U' : D) (f : U' ⟶ U) (W : C)
        (p : (φ.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj W))).obj.obj (op U'))
        (m : M.val.obj (op W)),
        α.val.app (op (Over.mk f)) (modulePullbackPointValue φ M p m) =
          modulePullbackPointValue φ M p m := by
      intro U' f W p m
      let qf := (φ.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj V))).obj.map f.op q
      obtain ⟨r, hr₁, hr₂⟩ := inverseImage_point_pair φ.geometric p qf
      let m' : M.val.obj (op (W ⨯ V)) := M.val.map prod.fst.op m
      have hsplit_m' : m' = ∑ k,
          (show (ringCatSheaf R₁).obj.obj (op (W ⨯ V)) from (π k).val.app (op (Over.mk prod.snd)) m') •
          (show M.val.obj (op (W ⨯ V)) from M.val.map prod.snd.op (s k)) := by
        have h1 : m' = (∑ k, π k ≫ ι k).val.app (op (Over.mk prod.snd)) m' :=
          (congrArg (fun g : M.over V ⟶ M.over V => g.val.app (op (Over.mk prod.snd)) m') hsplit).symm
        refine h1.trans ((sum_app_over₁ prod.snd m').trans ?_)
        exact Finset.sum_congr rfl fun k _ => hι_app k prod.snd _
      have hrm' : modulePullbackPointValue φ M r m' = modulePullbackPointValue φ M p m :=
        (modulePullbackPointValue_map φ M prod.fst r m).trans
          (congrArg (fun t => modulePullbackPointValue φ M t m) hr₁)
      have hlin := modulePullbackPointValue_linear φ M r
      have hsum_lin : ∀ (A : Finset (Fin n)) (t : Fin n → M.val.obj (op (W ⨯ V))),
          modulePullbackPointValue φ M r (∑ k ∈ A, t k) =
            ∑ k ∈ A, modulePullbackPointValue φ M r (t k) := fun A t =>
        map_sum (AddMonoidHom.mk' (fun v => modulePullbackPointValue φ M r v) hlin.1) t A
      symm
      refine hrm'.symm.trans ((congrArg (modulePullbackPointValue φ M r) hsplit_m').trans ?_)
      refine (hsum_lin Finset.univ _).trans ?_
      refine Eq.trans ?_ (sum_app_over₂ f (modulePullbackPointValue φ M p m)).symm
      refine Finset.sum_congr rfl fun k _ => ?_
      refine (hlin.2 _ _).trans ?_
      refine Eq.trans ?_ (hι'_app k (Over.mk f) _).symm
      refine congrArg₂ (· • ·) ?_ ?_
      · refine (congrArg (cotangentPulledBackRingSections φ.geometric φ.structureMap r)
          (hπ_eval k prod.snd m')).trans ?_
        refine Eq.trans ?_ (hπ'_eval k f (modulePullbackPointValue φ M p m)).symm
        refine (evaluateSheafDualSection_pointValue φ M r m'
          ((SheafOfModules.dual M).val.map prod.snd.op (x k))).symm.trans ?_
        have hdual : κ.val.app (op U') (modulePullbackPointValue φ (SheafOfModules.dual M) r
            ((SheafOfModules.dual M).val.map prod.snd.op (x k))) =
            (SheafOfModules.dual M₂).val.map f.op (x' k) := by
          have h1 : modulePullbackPointValue φ (SheafOfModules.dual M) r
              ((SheafOfModules.dual M).val.map prod.snd.op (x k)) =
              ((Sheaf.modulePullback R₁ R₂ φ).obj (SheafOfModules.dual M)).val.map f.op
                (modulePullbackPointValue φ (SheafOfModules.dual M) q (x k)) :=
            (modulePullbackPointValue_map φ (SheafOfModules.dual M) prod.snd r (x k)).trans
              ((congrArg (fun t => modulePullbackPointValue φ (SheafOfModules.dual M) t (x k)) hr₂).trans
                (modulePullbackPointValue_restrict φ (SheafOfModules.dual M) f q (x k)))
          exact (congrArg (κ.val.app (op U')) h1).trans
            (PresheafOfModules.naturality_apply κ.val f.op
              (modulePullbackPointValue φ (SheafOfModules.dual M) q (x k)))
        exact congrArg₂ (evaluateSheafDualSection R₂ M₂ U') hrm' hdual
      · exact (modulePullbackPointValue_map φ M prod.snd r (s k)).trans
          ((congrArg (fun t => modulePullbackPointValue φ M t (s k)) hr₂).trans
            (modulePullbackPointValue_restrict φ M f q (s k)))
    have hsplit' : α = 𝟙 ((SheafOfModules.overFunctor.{1} (ringCatSheaf R₂) U).obj M₂) := by
      apply SheafOfModules.Hom.ext
      apply PresheafOfModules.hom_ext
      intro F
      ext z
      let U' := F.unop.left
      let f : U' ⟶ U := F.unop.hom
      let z' : M₂.val.obj (op U') := z
      let T : ∀ X₀ : Dᵒᵖ, Set (M₂.val.obj X₀) := fun X₀ =>
        {y | ∃ (W : C)
          (p : (φ.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj W))).obj.obj (op X₀.unop))
          (m : M.val.obj (op W)),
          y = modulePullbackPointValue φ M p m}
      have hz : z' ∈ (Stacks.SheafOfModules.localSpan M₂ T).obj (op U') := by
        have eT : T = fun X₀ => {y | ∃ (W : C)
            (p : (φ.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj W))).obj.obj (op X₀.unop))
            (m : M.val.obj (op W)),
            y = evaluateDirectImageSection
              (F := (SheafOfModules.toSheaf (ringCatSheaf R₂) ⋙
                sheafCompose K (forget AddCommGrpCat.{1})).obj M₂)
              φ.geometric p ((Sheaf.modulePullbackUnitOnTypes φ M).hom.app (op W) m)} := by
          simp only [T, modulePullbackPointValue_eq]
          rfl
        rw [eT]
        exact modulePullback_mem_localSpan_unit φ M (op U') z'
      have hcov := (Stacks.SheafOfModules.mem_localSpan_iff z').1 hz
      have hM₂sheaf : Presieve.IsSheaf K (M₂.val.presheaf ⋙ forget AddCommGrpCat.{1}) :=
        (isSheaf_iff_isSheaf_of_type _ _).1 (GrothendieckTopology.HasSheafCompose.isSheaf _ M₂.isSheaf)
      refine (hM₂sheaf (Stacks.SheafOfModules.spanSieve M₂ T z') hcov).isSeparatedFor.ext fun V' h hh => ?_
      have hnat : M₂.val.map h.op (α.val.app F z') =
          α.val.app (op (Over.mk (h ≫ f))) (M₂.val.map h.op z') :=
        (PresheafOfModules.naturality_apply α.val
          (Over.homMk h rfl : Over.mk (h ≫ f) ⟶ F.unop).op z').symm
      refine hnat.trans ?_
      let g : M₂.val.obj (op V') →ₗ[(ringCatSheaf R₂).obj.obj (op V')] M₂.val.obj (op V') :=
        (α.val.app (op (Over.mk (h ≫ f)))).hom
      have hfix : ∀ w : M₂.val.obj (op V'), w ∈ Submodule.span ((ringCatSheaf R₂).obj.obj (op V'))
          {y : M₂.val.obj (op V') | ∃ (V₀ : Dᵒᵖ) (k : V₀ ⟶ op V') (t : M₂.val.obj V₀),
            t ∈ T V₀ ∧ M₂.val.map k t = y} →
          g w = w := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨V₀, k, t, ⟨W, p, m, rfl⟩, rfl⟩ := hy
          have hr : M₂.val.map k (modulePullbackPointValue φ M p m) =
              modulePullbackPointValue φ M
                ((φ.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj W))).obj.map k p) m :=
            (modulePullbackPointValue_restrict φ M k.unop p m).symm
          rw [hr]
          exact hpt V' (h ≫ f) W _ m
        | zero => exact map_zero g
        | add a b _ _ ha hb => exact (map_add g a b).trans (congrArg₂ (· + ·) ha hb)
        | smul r a _ ha => exact (map_smul g r a).trans (congrArg (r • ·) ha)
      exact hfix (M₂.val.map h.op z') hh
    exact ⟨ι', π', hsplit', hs', he'⟩
  dsimp only
  intro ι π hsplit hy
  let _ : HasBinaryProducts (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts X hX
  obtain ⟨ι', π', hsplit', hy', he'⟩ := general (inducedEtaleRingedToposMorphism g hX hX') Y Z₁ Z₂
    ((sectionPairsToEtaleInverseImage hX hX' g Z₁).hom.app (op Z₂) u) y ι π hsplit hy
  exact ⟨ι', π', hsplit',
    fun k => (hy' k).trans (etaleSectionPullbackPub_eq_pointValue g hX hX' Y Z₁ Z₂ u (y k)).symm, he'⟩

end HodgeAtoms.Stack
