module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector

public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.affine_case
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.direct_image_eval
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.scheme_charts
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.affine_sections_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.affine_etale_object_is_scheme_etale_obj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_affine_sections_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import TauCeti.RingTheory.TensorProduct.IsBaseChange

public noncomputable section
open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open scoped TensorProduct ZeroObject
namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- A surjective additive map taking scalar multiples to scalar multiples sends a spanning family into a generating family whenever every image generator occurs in the latter family. -/
theorem spanRangeOfSemilinearSurjection {B A M N I J : Type 1} [CommRing B] [CommRing A] [AddCommGroup M]
    [AddCommGroup N] [Module B M] [Module A N] (r : I → M) (t : J → N) (E : M → N)
    (h : Submodule.span B (Set.range r) = ⊤)
    (hsur : Function.Surjective E) (hadd : ∀ x y, E (x+y) = E x + E y)
    (hsmul : ∀ (a : B) x, ∃ b : A, E (a • x) = b • E x)
    (hgen : ∀ x, ∃ y, t y = E (r x)) : Submodule.span A (Set.range t) = ⊤ := by
  apply top_unique
  intro y htop
  clear htop
  obtain ⟨x,rfl⟩ := hsur y
  have hx : x ∈ Submodule.span B (Set.range r) := by rw [h]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact Submodule.subset_span (hgen i)
  | zero =>
    have h0 := hadd 0 0
    rw [zero_add] at h0
    rw [show E 0 = 0 from (add_left_cancel ((add_zero _).trans h0)).symm]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [hadd]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    obtain ⟨b,hb⟩ := hsmul a x
    rw [hb]
    exact Submodule.smul_mem _ b hx


set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The étale module direct image along a quasi-compact open immersion into an affine scheme preserves quasi-coherence. -/
theorem schemeEtaleDirectImageQCZero {Y T : Scheme.{0}} [IsAffine T]
    (g : Y ⟶ T) [IsOpenImmersion g] [QuasiCompact g]
    (Z : DifferentialStackModules (schemeStack Y))
    (hZ : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) Z) :
    ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).obj Z).IsQuasicoherent := by
  have h := schemeEtaleRightDerivedPreservesQcAffine g inferInstance Z hZ 0
  let F := inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)
  let D := Sheaf.moduleDirectImage F
  let : D.Additive := _root_.Child1 _
  let : D.IsRightAdjoint := (Sheaf.modulePullbackDirectImageAdjunction _ _ F).isRightAdjoint
  exact (SheafOfModules.isQuasicoherent _).prop_of_iso
    ((Functor.rightDerivedZeroIsoSelf D).app Z) h

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Restrictions of a quasi-coherent module along a map of affine étale objects of a Deligne–Mumford stack span over the target section ring. -/
theorem affineEtaleRestrictionSpan {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (Z : DifferentialStackModules X)
    (hZ : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Z)
    {V₀ V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (hV₀ : IsAffineEtaleObject V₀) (hV : IsAffineEtaleObject V) (a : V ⟶ V₀) :
    let B := (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V)
    Submodule.span B (Set.range (α := ↥(Z.val.obj (op V))) (fun x => Z.val.map a.op x)) = ⊤ := by
  let O := (structureSheafCommRing X.toSchPseudofunctor).obj
  let R := O.obj (op V₀)
  let B := O.obj (op V)
  let : Algebra R B := (O.map a.op).hom.toAlgebra
  let : Module R (Z.val.obj (op V)) := Module.compHom _ (O.map a.op).hom
  let : IsScalarTower R B (Z.val.obj (op V)) := ⟨fun _ _ _ => mul_smul _ _ _⟩
  let res : Z.val.obj (op V₀) → Z.val.obj (op V) :=
    fun x => Z.val.map a.op x
  have span : Submodule.span B (Set.range res) = ⊤ :=
    by
      have hbc := etaleAffineSectionsBaseChange hX hZ hV₀ hV a
      exact IsBaseChange.span_range_eq_top (R := R) (R' := B)
        (M := Z.val.obj (op V₀)) (M' := Z.val.obj (op V))
        (f := (show Z.val.obj (op V₀) →ₗ[R] Z.val.obj (op V)
          from (Z.val.map a.op).hom)) hbc
  exact span

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- For a scheme open immersion and an étale chart on its source, the chart and identity section pairs commute with restriction to the chart, and the chart pair represents the pullback. -/
theorem openChartSectionPairs {Y T S : Scheme.{0}} (g : Y ⟶ T) [IsOpenImmersion g]
    (w : S ⟶ Y) [Etale w] :
    let f := schemeStackMap g
    let ht := schemeStack_isDeligneMumford T
    let hy := schemeStack_isDeligneMumford Y
    let V := schemeEtaleObj T (w ≫ g)
    let U := schemeEtaleObj Y w
    let V₀ := schemeEtaleObj T (𝟙 T)
    let U₀ := schemeEtaleObj Y (𝟙 Y)
    let a := (schemeEtaleObjIdentityIsTerminal T).from V
    let b := (schemeEtaleObjIdentityIsTerminal Y).from U
    ∃ (s : (sectionPairPresheaf f V ht hy).obj (op U))
      (s₀ : (sectionPairPresheaf f V₀ ht hy).obj (op U₀)),
      s.1 = AlgSpace.ofScheme.map (𝟙 S) ∧
      (∀ W : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor,
        Function.Bijective (fun c : W ⟶ U => (sectionPairPresheaf f V ht hy).map c.op s)) ∧
      ((sectionPairFunctor f ht hy).map a).hom.app (op U) s =
        (sectionPairPresheaf f V₀ ht hy).map b.op s₀ := by
  intro f ht hy V U V₀ U₀ a b
  let e := w ≫ g
  have hv : ∀ {B C : Scheme.{0}} (v : B ⟶ C) [Etale v],
      homOfStrongTrans (schemeEtaleObj C v).v = yoneda.map v := by
    intro B C v _
    ext K x
    exact homOfStrongTrans_app (schemeEtaleObj C v).v K x
  obtain ⟨s, hs, -⟩ := (schemeSectionPair_iff g V U (AlgSpace.ofScheme.map (𝟙 S))).2 (by
    dsimp only [U, V]
    rw [AlgSpace.ofScheme_map_hom, hv, hv]
    exact (congrArg (fun f => f ≫ yoneda.map e) (yoneda.map_id S)).trans
      ((Category.id_comp _).trans (yoneda.map_comp w g)))
  obtain ⟨s₀, _, -⟩ := (schemeSectionPair_iff g V₀ U₀ (AlgSpace.ofScheme.map g)).2 (by
    dsimp only [U₀, V₀]
    rw [AlgSpace.ofScheme_map_hom, hv, hv, yoneda.map_id, yoneda.map_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  have cart := schemeSectionPair_cartesian g V U s (by
    have : IsIso s.1.hom := by
      rw [hs, AlgSpace.ofScheme_map_hom]
      exact inferInstanceAs (IsIso (yoneda.map (𝟙 S)))
    exact IsPullback.of_horiz_isIso_mono ⟨(schemeSectionPair_iff g V U s.1).1 s⟩)
  have hab : ((sectionPairFunctor f ht hy).map a).hom.app (op U) s =
      (sectionPairPresheaf f V₀ ht hy).map b.op s₀ := by
    have unique (q r : (sectionPairPresheaf f V₀ ht hy).obj (op U)) : q = r := by
      have hq := (schemeSectionPair_iff g V₀ U q.1).1 q
      have hr := (schemeSectionPair_iff g V₀ U r.1).1 r
      refine ((schemeSectionPair_iff g V₀ U q.1).2 hq).unique rfl ?_
      apply ObjectProperty.hom_ext
      dsimp only [V₀] at hq hr
      rw [hv, yoneda.map_id] at hq hr
      exact (Category.comp_id _).symm.trans ((hr.trans hq.symm).trans (Category.comp_id _))
    exact unique _ _
  exact ⟨s,s₀,hs,cart,hab⟩

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- A section over the identity object of the small étale site of a scheme extends to a global section with its prescribed restriction to a given object. -/
theorem terminalEtaleSection {Y : Scheme.{0}} (Z : DifferentialStackModules (schemeStack Y))
    (U : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)
    (v : Z.val.obj (op (schemeEtaleObj Y (𝟙 Y)))) :
    ∃ t : Z.sections, t.val (op U) =
      Z.val.map ((schemeEtaleObjIdentityIsTerminal Y).from U).op v := by
  let P := Z.val.presheaf ⋙ forget AddCommGrpCat
  let H := schemeEtaleObjIdentityIsTerminal Y
  let t : Z.sections := ⟨fun C => P.map (H.from C.unop).op v, by
    intro C C' k
    change P.map k (P.map (H.from C.unop).op v) = P.map (H.from C'.unop).op v
    rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop k, ← op_comp,
      H.hom_ext (k.unop ≫ H.from C.unop) (H.from C'.unop)]⟩
  exact ⟨t,rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- On a scheme admitting a quasi-compact open immersion into an affine scheme, global sections of an étale quasi-coherent module span its values on the étale object associated to each affine scheme chart. -/
theorem schemeChartSpanOfOpen {Y T S : Scheme.{0}} [IsAffine T] [hS : IsAffine S]
    (g : Y ⟶ T) [IsOpenImmersion g] [QuasiCompact g]
    (w : S ⟶ Y) [Etale w]
    (Z : DifferentialStackModules (schemeStack Y))
    (hZ : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) Z) :
    let U := schemeEtaleObj Y w
    let A := (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op U)
    Submodule.span A (Set.range (α := ↥(Z.val.obj (op U)))
      (fun t : Z.sections => t.val (op U))) = ⊤ := by
  let e := w ≫ g
  let f := schemeStackMap g
  let ht := schemeStack_isDeligneMumford T
  let hy := schemeStack_isDeligneMumford Y
  let F := inducedEtaleRingedToposMorphism f ht hy
  let D := Sheaf.moduleDirectImage F
  let V := schemeEtaleObj T e
  let U := schemeEtaleObj Y w
  let V₀ := schemeEtaleObj T (𝟙 T)
  let U₀ := schemeEtaleObj Y (𝟙 Y)
  let a : V ⟶ V₀ := (schemeEtaleObjIdentityIsTerminal T).from V
  let b : U ⟶ U₀ := (schemeEtaleObjIdentityIsTerminal Y).from U
  obtain ⟨s,s₀,hs,cart,hab⟩ := openChartSectionPairs g w
  let B := (structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj.obj (op V)
  let A := (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op U)
  let res : (D.obj Z).val.obj (op V₀) → (D.obj Z).val.obj (op V) :=
    fun x => (D.obj Z).val.map a.op x
  have hV : IsAffineEtaleObject V := (isAffineEtaleObject_iff _).mpr ⟨S,hS,⟨Iso.refl _⟩⟩
  have hV₀ : IsAffineEtaleObject V₀ := (isAffineEtaleObject_iff _).mpr ⟨T,inferInstance,⟨Iso.refl _⟩⟩
  have span : Submodule.span B (Set.range res) = ⊤ :=
    affineEtaleRestrictionSpan ht (D.obj Z) (schemeEtaleDirectImageQCZero g Z hZ) hV₀ hV a
  let ev : (D.obj Z).val.obj (op V) → Z.val.obj (op U) :=
    directImageEval f ht hy V U s Z
  let t : Z.sections → Z.val.obj (op U) := fun z => z.val (op U)
  have hsur : Function.Surjective ev := (directImageEval_bijective f ht hy V U s cart Z).2
  have hadd : ∀ x y, ev (x + y) = ev x + ev y :=
    fun x y => directImageEval_add f ht hy V U s Z x y
  have hsmul : ∀ (a : B) x, ∃ b : A, ev (a • x) = b • ev x := by
    intro r x
    obtain ⟨l,hl⟩ := (schemeEtaleRingEquiv T e).surjective r
    rw [← hl]
    exact ⟨schemeEtaleRingEquiv Y w ((𝟙 S : S ⟶ S).appTop l),
      directImageEval_smul_scheme g w e (𝟙 S) s hs Z l x⟩
  have hgen : ∀ m, ∃ y, t y = ev (res m) := by
    intro m
    let v := directImageEval f ht hy V₀ U₀ s₀ Z m
    obtain ⟨z,hz⟩ := terminalEtaleSection Z U v
    exact ⟨z, hz.trans (directImageEval_restrict f ht hy s₀ s a b hab Z m).symm⟩
  exact spanRangeOfSemilinearSurjection (B := ↥B) (A := ↥A)
    res t ev span hsur hadd hsmul hgen

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- On a quasi-affine scheme, the restrictions of global sections of a quasi-coherent module on its small étale site span the section module over every affine étale chart. -/
theorem quasiAffineChartGeneration (Y : Scheme.{0}) (hY : Y.IsQuasiAffine)
    (Z : DifferentialStackModules (schemeStack Y))
    (hZ : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) Z)
    (W : AffineEtaleChart (schemeStack Y)) :
    let A := (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op W.object)
    Submodule.span A (Set.range (α := ↥(Z.val.obj (op W.object))) (fun s : Z.sections => s.val (op W.object))) = ⊤ := by
  classical
  intro A
  let : IsAffine W.U := IsAffine.of_isIso W.specIso.hom
  have hW := (isAffineEtaleObject_iff W.object).mpr ⟨W.U, inferInstance, ⟨W.chart⟩⟩
  obtain ⟨S, hS, w, hw, ⟨i⟩⟩ := exists_schemeEtaleObj_iso_of_isAffineEtaleObject W.object hW
  let U := schemeEtaleObj Y w
  let B := (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op U)
  let r : Z.sections → Z.val.obj (op U) := fun z => z.val (op U)
  let t : Z.sections → Z.val.obj (op W.object) := fun z => z.val (op W.object)
  let E : Z.val.obj (op U) → Z.val.obj (op W.object) := fun z => Z.val.map i.hom.op z
  have span : Submodule.span B (Set.range r) = ⊤ := schemeChartSpanOfOpen Y.toSpecΓ w Z hZ
  have hsur : Function.Surjective E :=
    (ConcreteCategory.bijective_of_isIso (Z.val.presheaf.map i.hom.op)).2
  have hadd : ∀ x y, E (x + y) = E x + E y := fun x y => map_add (Z.val.map i.hom.op).hom x y
  have hsmul : ∀ (a : B) x, ∃ b : A, E (a • x) = b • E x := fun a x =>
    ⟨_, Z.val.map_smul i.hom.op a x⟩
  have hgen : ∀ m, ∃ y, t y = E (r m) := fun m => ⟨m, (m.property i.hom.op).symm⟩
  exact spanRangeOfSemilinearSurjection (B := ↥B) (A := ↥A)
    r t E span hsur hadd hsmul hgen

end HodgeAtoms
