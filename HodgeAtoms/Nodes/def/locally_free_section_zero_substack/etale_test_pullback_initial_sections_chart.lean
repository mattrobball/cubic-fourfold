module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etaleSiteHomToCoGroth
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.zariski_iso_g
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_chart_scheme_stack_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_iso_of_iso_underlying
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.algebraic_space_stack_map
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.zariski_iso_g.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
public import Mathlib.CategoryTheory.Limits.Elements
import StacksFrontier.AlgebraicGeometry.Quot.ComplexesStackLifts

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {Y : StackInGroupoids.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The cell identifying the point map of an initial element `j` of a chart `U` with the
composite of the representing isomorphism of `U` by `j` followed by the chart map of `U`. -/
def initialPointCell
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j) :
    (show (schemeStack (etaleElemToCoGroth U j).base).toSchPseudofunctor ⟶
        Y.toSchPseudofunctor from projectiveBundlePoint (etaleElemToCoGroth U j)) ≅
      (algebraicSpaceStackMap
        (ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj j.1.unop) (Y := U.V)
          (Functor.Elements.representableByOfIsInitial i).toIso).hom).vcomp U.v := by
  let T : Scheme.{u} := j.1.unop
  let y := etaleElemToCoGroth U j
  let repBy := Functor.Elements.representableByOfIsInitial i
  let repIsoP : yoneda.obj T ≅ U.V.obj := repBy.toIso
  let repIso : AlgSpace.ofScheme.obj T ≅ U.V := ObjectProperty.isoMk _ repIsoP
  let repStrong := algebraicSpaceStackMap repIso.hom
  have hid : repIsoP.hom.app (op T) (𝟙 T) = j.2 := by
    have h1 : repIsoP.hom.app (op T) (𝟙 T) = repBy.homEquiv (𝟙 T) := rfl
    rw [h1]
    show U.V.obj.map (𝟙 T).op j.2 = j.2
    simp
  have hEval : (CategoryTheory.Pseudofunctor.yonedaEvaluation
      Y.toSchPseudofunctor T).obj (repStrong.vcomp U.v) = y.fiber := by
    rw [CategoryTheory.Pseudofunctor.yonedaEvaluation_obj]
    show (U.v.app ⟨op T⟩).toFunctor.obj
        (ULift.up (Discrete.mk (repIsoP.hom.app (op T) (𝟙 T)))) = y.fiber
    rw [hid]
    rfl
  exact (CategoryTheory.Pseudofunctor.yonedaPullback
      Y.toSchPseudofunctor T).mapIso (eqToIso hEval.symm) ≪≫
    (CategoryTheory.Pseudofunctor.yonedaUnitIsoApp Y.toSchPseudofunctor T
      (repStrong.vcomp U.v)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The point map of an initial element of a chart is representable with étale projections:
it is isomorphic to the composite of the representing isomorphism (étale) with the chart. -/
theorem initialPoint_etale
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j) :
    IsRepresentableWith (HoldsViaSome @Etale)
      (projectiveBundlePoint (etaleElemToCoGroth U j)) := by
  let repIso : AlgSpace.ofScheme.obj j.1.unop ≅ U.V :=
    ObjectProperty.isoMk _ (Functor.Elements.representableByOfIsInitial i).toIso
  let repStrong := algebraicSpaceStackMap repIso.hom
  have h1 : IsRepresentableWith (HoldsViaSome @Etale) repStrong :=
    isRepresentableWithEtale_ofPresheafMap_iso repIso
  have h2 := compositionRepresentableEtale repStrong U.v h1 U.isEtale
  exact isRepresentableWith_of_iso (initialPointCell U j i).symm h2

/-- The source of the initial chart arrow: the postcomposition of the étale object of the whole
open of the scheme of `j` along the point map. -/
private abbrev initialSrc (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (j : U.V.obj.Elements) (i : IsInitial j) : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
  (etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth U j))
      (initialPoint_etale U j i)).obj
    (schemeEtaleObj (etaleElemToCoGroth U j).base
      (⊤ : ((etaleElemToCoGroth U j).base).Opens).ι)

private theorem initialSrc_underlying (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (j : U.V.obj.Elements) (i : IsInitial j) :
    (initialSrc U j i).V = (schemeEtaleObj (etaleElemToCoGroth U j).base
      (⊤ : ((etaleElemToCoGroth U j).base).Opens).ι).V :=
  etalePostcompFunctor_obj_underlying _ _ _

/-- A chart component transported along an equality of underlying spaces and a heterogeneous
equality of chart maps. -/
theorem chart_obj_eq_of_heq {V₁ V₂ : AlgSpace.{u}} (h : V₁ = V₂)
    {C : SchPseudofunctor.{u}}
    {v₁ : (ofAlgSpace V₁).toSchPseudofunctor ⟶ C} {v₂ : (ofAlgSpace V₂).toSchPseudofunctor ⟶ C}
    (hv : HEq v₁ v₂) (Z : Scheme.{u}ᵒᵖ) (x : V₁.obj.obj Z) :
    (v₁.app ⟨Z⟩).toFunctor.obj (ULift.up (Discrete.mk x)) =
      (v₂.app ⟨Z⟩).toFunctor.obj (ULift.up (Discrete.mk ((eqToHom h).hom.app Z x))) := by
  cases h
  cases hv
  rfl

/-- The underlying map of the initial chart arrow (irreducible, so that statements about it
elaborate without unfolding it). -/
@[irreducible] private def initialChartPhi (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (j : U.V.obj.Elements) (i : IsInitial j) : (initialSrc U j i).V ⟶ U.V :=
  eqToHom (initialSrc_underlying U j i) ≫
    eqToHom (show (schemeEtaleObj (etaleElemToCoGroth U j).base
        (⊤ : ((etaleElemToCoGroth U j).base).Opens).ι).V =
      AlgSpace.ofScheme.obj (⊤ : ((etaleElemToCoGroth U j).base).Opens).toScheme from rfl) ≫
    AlgSpace.ofScheme.map (Scheme.topIso (etaleElemToCoGroth U j).base).hom ≫
    (ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj j.1.unop) (Y := U.V)
      (Functor.Elements.representableByOfIsInitial i).toIso).hom

/-- A point of the source of the initial chart arrow, as a map to the scheme of `j`. -/
private def initialChartPt (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (j : U.V.obj.Elements) (i : IsInitial j) (Z : Scheme.{u}ᵒᵖ)
    (x : (initialSrc U j i).V.obj.obj Z) : Z.unop ⟶ (etaleElemToCoGroth U j).base :=
  (show Z.unop ⟶ (⊤ : ((etaleElemToCoGroth U j).base).Opens).toScheme from
    (eqToHom (initialSrc_underlying U j i)).hom.app Z x) ≫
    (⊤ : ((etaleElemToCoGroth U j).base).Opens).ι

private theorem initialChart_E1 (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (j : U.V.obj.Elements) (i : IsInitial j) (Z : Scheme.{u}ᵒᵖ)
    (x : (initialSrc U j i).V.obj.obj Z) :
    ((initialSrc U j i).v.app ⟨Z⟩).toFunctor.obj (ULift.up (Discrete.mk x)) =
      (Y.toSchPseudofunctor.map (initialChartPt U j i Z x).op.toLoc).toFunctor.obj
        ((U.v.app ⟨op (etaleElemToCoGroth U j).base⟩).toFunctor.obj
          (ULift.up (Discrete.mk j.2))) := by
  refine (chart_obj_eq_of_heq (initialSrc_underlying U j i)
    (etalePostcompFunctor_obj_chartMap _ _ _) Z x).trans ?_
  change ((projectiveBundlePoint (etaleElemToCoGroth U j)).app ⟨Z⟩).toFunctor.obj
      (((schemeEtaleObj (etaleElemToCoGroth U j).base
        (⊤ : ((etaleElemToCoGroth U j).base).Opens).ι).v.app ⟨Z⟩).toFunctor.obj
        (ULift.up (Discrete.mk ((eqToHom (initialSrc_underlying U j i)).hom.app Z x)))) = _
  rw [schemeEtaleComparisonFunctor_obj_v_app_obj]
  rfl

private theorem initialChart_pt_phi (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (j : U.V.obj.Elements) (i : IsInitial j) (Z : Scheme.{u}ᵒᵖ)
    (x : (initialSrc U j i).V.obj.obj Z) :
    U.V.obj.map (initialChartPt U j i Z x).op j.2 = (initialChartPhi U j i).hom.app Z x := by
  unfold initialChartPhi
  rfl

private theorem initialChart_E2 (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (j : U.V.obj.Elements) (i : IsInitial j) (Z : Scheme.{u}ᵒᵖ)
    (x : (initialSrc U j i).V.obj.obj Z) :
    (U.v.app ⟨Z⟩).toFunctor.obj
        (((ofAlgSpace U.V).toSchPseudofunctor.map (initialChartPt U j i Z x).op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk j.2))) =
      (U.v.app ⟨Z⟩).toFunctor.obj
        (ULift.up (Discrete.mk ((initialChartPhi U j i).hom.app Z x))) :=
  congrArg (fun p => (U.v.app ⟨Z⟩).toFunctor.obj (ULift.up (Discrete.mk p)))
    (initialChart_pt_phi U j i Z x)

/-- The pointwise cell of the initial chart arrow: the inverse naturality isomorphism of the
chart map of `U` at the point. -/
private def initialChartα (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (j : U.V.obj.Elements) (i : IsInitial j) (Z : Scheme.{u}ᵒᵖ)
    (x : (initialSrc U j i).V.obj.obj Z) :
    ((initialSrc U j i).v.app ⟨Z⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
      (U.v.app ⟨Z⟩).toFunctor.obj
        (ULift.up (Discrete.mk ((initialChartPhi U j i).hom.app Z x))) :=
  eqToIso (initialChart_E1 U j i Z x) ≪≫
    ((Cat.Hom.toNatIso (U.v.naturality (initialChartPt U j i Z x).op.toLoc)).app
      (ULift.up (Discrete.mk j.2))).symm ≪≫
    eqToIso (initialChart_E2 U j i Z x)

/-- Pulling back a point of the source along `u` precomposes its map to the scheme of `j`. -/
private theorem initialChartPt_map (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (j : U.V.obj.Elements) (i : IsInitial j) {Z Z' : Scheme.{u}ᵒᵖ} (u : Z ⟶ Z')
    (x : (initialSrc U j i).V.obj.obj Z) :
    initialChartPt U j i Z' ((initialSrc U j i).V.obj.map u x) =
      u.unop ≫ initialChartPt U j i Z x := by
  have h := NatTrans.naturality_apply (eqToHom (initialSrc_underlying U j i)).hom u x
  unfold initialChartPt
  rw [h]
  exact Category.assoc _ _ _

private theorem initialChartPt_comp_toLoc (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (j : U.V.obj.Elements) (i : IsInitial j) {Z Z' : Scheme.{u}ᵒᵖ} (u : Z ⟶ Z')
    (x : (initialSrc U j i).V.obj.obj Z) :
    (initialChartPt U j i Z x).op.toLoc ≫ u.toLoc =
      (initialChartPt U j i Z' ((initialSrc U j i).V.obj.map u x)).op.toLoc := by
  rw [initialChartPt_map]
  rfl

/-- Naturality components transported along an equality of underlying spaces and a
heterogeneous equality of chart maps. -/
private theorem chart_naturality_heq {V₁ V₂ : AlgSpace.{u}} (h : V₁ = V₂)
    {C : SchPseudofunctor.{u}}
    {v₁ : (ofAlgSpace V₁).toSchPseudofunctor ⟶ C} {v₂ : (ofAlgSpace V₂).toSchPseudofunctor ⟶ C}
    (hv : HEq v₁ v₂) {Z Z' : Scheme.{u}ᵒᵖ} (u : Z ⟶ Z') (x : V₁.obj.obj Z) :
    HEq ((v₁.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)))
      ((v₂.naturality u.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk ((eqToHom h).hom.app Z x)))) := by
  cases h
  cases hv
  rfl

private theorem heq_map_comp_of_discrete {C D : Type*} [Category C] [IsDiscrete C] [Category D]
    (F : C ⥤ D) {a b : C} (d : a ⟶ b) {W : D} (m : F.obj b ⟶ W) : HEq (F.map d ≫ m) m := by
  obtain rfl := IsDiscrete.eq_of_hom d
  rw [Subsingleton.elim d (𝟙 a), F.map_id, Category.id_comp]

/-- Conjugating a discrete arrow by the naturality isomorphisms of a chart map at `u` gives the
image under `u` of the equality of the two points. -/
private theorem naturality_conj_discrete {V : AlgSpace.{u}} {C : SchPseudofunctor.{u}}
    (v : (ofAlgSpace V).toSchPseudofunctor ⟶ C) {Z Z' : Scheme.{u}ᵒᵖ} (u : Z ⟶ Z')
    {P Q : (ofAlgSpace V).toSchPseudofunctor.obj ⟨Z⟩} (hPQ : P = Q)
    (d : ((ofAlgSpace V).toSchPseudofunctor.map u.toLoc).toFunctor.obj P ⟶
      ((ofAlgSpace V).toSchPseudofunctor.map u.toLoc).toFunctor.obj Q)
    (h : (C.map u.toLoc).toFunctor.obj ((v.app ⟨Z⟩).toFunctor.obj P) =
      (C.map u.toLoc).toFunctor.obj ((v.app ⟨Z⟩).toFunctor.obj Q)) :
    eqToHom h = (v.naturality u.toLoc).inv.toNatTrans.app P ≫ (v.app ⟨Z'⟩).toFunctor.map d ≫
      (v.naturality u.toLoc).hom.toNatTrans.app Q := by
  subst hPQ
  rw [Subsingleton.elim d (𝟙 _), CategoryTheory.Functor.map_id, eqToHom_refl]
  erw [Category.id_comp]
  simp [Cat.Hom.inv_hom_id_toNatTrans_app]

private theorem mapComp'_hom_app_heq (F : SchPseudofunctor.{u})
    {a b c : LocallyDiscrete Scheme.{u}ᵒᵖ} {f f' : a ⟶ b} {g : b ⟶ c} {fg fg' : a ⟶ c}
    (h : f ≫ g = fg) (h' : f' ≫ g = fg') (hf : f = f') (hfg : fg = fg') (X : F.obj a) :
    HEq ((F.mapComp' f g fg h).hom.toNatTrans.app X) ((F.mapComp' f' g fg' h').hom.toNatTrans.app X) := by
  subst hf
  subst hfg
  rfl

private theorem heq_eqToHom_comp {C : Type*} [Category C] {A A' B : C} (h : A = A') (m : A' ⟶ B) :
    HEq (eqToHom h ≫ m) m := by
  cases h
  simp only [eqToHom_refl, Category.id_comp]
  exact HEq.rfl

private theorem eq_conj_eqToHom_of_heq {C : Type*} [Category C] {A B A' B' : C}
    (f : A ⟶ B) (g : A' ⟶ B') (hA : A = A') (hB : B' = B) (h : HEq f g) :
    f = eqToHom hA ≫ g ≫ eqToHom hB := by
  cases hA
  cases hB
  cases h
  simp

/-- The naturality isomorphism of the source chart at `u` is, up to equalities of objects, the
composition comparison of `Y` for the maps to the scheme of `j`. -/
private theorem initialSrc_naturality_heq (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (j : U.V.obj.Elements) (i : IsInitial j) {Z Z' : Scheme.{u}ᵒᵖ} (u : Z ⟶ Z')
    (x : (initialSrc U j i).V.obj.obj Z) :
    HEq (((initialSrc U j i).v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)))
      ((Y.toSchPseudofunctor.mapComp' (initialChartPt U j i Z x).op.toLoc u.toLoc
          (initialChartPt U j i Z' ((initialSrc U j i).V.obj.map u x)).op.toLoc
          (initialChartPt_comp_toLoc U j i u x)).hom.toNatTrans.app
        ((U.v.app ⟨op (etaleElemToCoGroth U j).base⟩).toFunctor.obj
          (ULift.up (Discrete.mk j.2)))) := by
  refine (chart_naturality_heq (initialSrc_underlying U j i)
    (etalePostcompFunctor_obj_chartMap _ _ _) u x).trans ?_
  refine (heq_of_eq (CategoryTheory.Pseudofunctor.StrongTrans.comp_naturality_hom_app _ _ u.toLoc _)).trans ?_
  have hw := schemeEtaleComparisonFunctor_obj_v_app_obj (etaleElemToCoGroth U j).base
    (Scheme.Etale.mk (⊤ : ((etaleElemToCoGroth U j).base).Opens).ι) Z
    ((eqToHom (initialSrc_underlying U j i)).hom.app Z x)
  simp only [projectiveBundlePoint, Pseudofunctor.yonedaPullbackObj_app,
    Pseudofunctor.yonedaPullbackApp_toFunctor_map, Pseudofunctor.yonedaPullbackObj_naturality,
    Pseudofunctor.yonedaPullbackNaturality_hom_toNatTrans_app]
  haveI : ∀ W : Scheme.{u}ᵒᵖ,
      IsDiscrete ((schemeStack (etaleElemToCoGroth U j).base).toSchPseudofunctor.obj ⟨W⟩) :=
    fun W => inferInstanceAs (IsDiscrete ((Pseudofunctor.ofPresheaf.{u + 1}
      (yoneda.obj (etaleElemToCoGroth U j).base)).obj ⟨W⟩))
  refine (heq_map_comp_of_discrete _ _ _).trans ?_
  erw [Pseudofunctor.yonedaPullbackNaturality_hom_toNatTrans_app]
  refine mapComp'_hom_app_heq _ _ _ ?_ ?_ _
  · rw [hw]
    rfl
  · rw [hw, initialChartPt_map]
    rfl

private theorem initialChartα_hom (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (j : U.V.obj.Elements) (i : IsInitial j) (Z : Scheme.{u}ᵒᵖ)
    (x : (initialSrc U j i).V.obj.obj Z) :
    (initialChartα U j i Z x).hom = eqToHom (initialChart_E1 U j i Z x) ≫
      (U.v.naturality (initialChartPt U j i Z x).op.toLoc).inv.toNatTrans.app
        (ULift.up (Discrete.mk j.2)) ≫ eqToHom (initialChart_E2 U j i Z x) :=
  rfl

/-- The composite identity closing the naturality proof of the initial chart cells. -/
private theorem initialChart_chain_eq {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A A' B B₁ X Y₀ : D} {p q r s : C} (e1 e1' : A = A') (M : A' ⟶ B) (e2 : B = B₁)
    (e3 : B₁ = B) (t : B₁ ⟶ B) (ht : t = eqToHom e3) (y : B ⟶ X) (b : X ⟶ F.obj p)
    (d1 : p ⟶ q) (h : q = r) (d3 : r ⟶ s) (Bq : F.obj s ⟶ Y₀) :
    (eqToHom e1 ≫ M ≫ eqToHom e2) ≫ t ≫ y ≫ b ≫ F.map (d1 ≫ eqToHom h ≫ d3) ≫ Bq =
      ((eqToHom e1' ≫ (M ≫ y ≫ b ≫ F.map d1)) ≫ F.map (eqToHom h)) ≫ F.map d3 ≫ Bq := by
  subst ht
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem initialChartα_naturality (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (j : U.V.obj.Elements) (i : IsInitial j) {Z Z' : Scheme.{u}ᵒᵖ} (u : Z ⟶ Z')
    (x : (initialSrc U j i).V.obj.obj Z) :
    ((initialSrc U j i).v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
        (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map (initialChartα U j i Z x).hom =
      (initialChartα U j i Z' ((initialSrc U j i).V.obj.map u x)).hom ≫
        (U.v.app ⟨Z'⟩).toFunctor.map
          (⟨by exact NatTrans.naturality_apply (initialChartPhi U j i).hom u x⟩ :
            (ULift.up (Discrete.mk ((initialChartPhi U j i).hom.app Z'
              ((initialSrc U j i).V.obj.map u x)))) ⟶
              (ULift.up (Discrete.mk (U.V.obj.map u ((initialChartPhi U j i).hom.app Z x))))) ≫
        (U.v.naturality u.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk ((initialChartPhi U j i).hom.app Z x))) := by
  have hN := eq_conj_eqToHom_of_heq _ _
    (initialChart_E1 U j i Z' ((initialSrc U j i).V.obj.map u x))
    (congrArg (Y.toSchPseudofunctor.map u.toLoc).toFunctor.obj
      (initialChart_E1 U j i Z x)).symm
    (initialSrc_naturality_heq U j i u x)
  have hA' := Pseudofunctor.StrongTrans.naturality_comp'_inv_app U.v
      (initialChartPt U j i Z x).op.toLoc u.toLoc
      (initialChartPt U j i Z' ((initialSrc U j i).V.obj.map u x)).op.toLoc
      (initialChartPt_comp_toLoc U j i u x) (ULift.up (Discrete.mk j.2))
  have hE : eqToHom (initialChart_E2 U j i Z' ((initialSrc U j i).V.obj.map u x)) =
      (U.v.app ⟨Z'⟩).toFunctor.map (eqToHom (congrArg (fun p => ULift.up (Discrete.mk p))
        (initialChart_pt_phi U j i Z' ((initialSrc U j i).V.obj.map u x)))) :=
    (eqToHom_map _ _).symm
  have K' : (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map
        (eqToHom (initialChart_E2 U j i Z x)) =
      (U.v.naturality u.toLoc).inv.toNatTrans.app
          (((ofAlgSpace U.V).toSchPseudofunctor.map
            (initialChartPt U j i Z x).op.toLoc).toFunctor.obj (ULift.up (Discrete.mk j.2))) ≫
        (U.v.app ⟨Z'⟩).toFunctor.map
          ((Pseudofunctor.mapComp' (ofAlgSpace U.V).toSchPseudofunctor
              (initialChartPt U j i Z x).op.toLoc u.toLoc
              (initialChartPt U j i Z' ((initialSrc U j i).V.obj.map u x)).op.toLoc
              (initialChartPt_comp_toLoc U j i u x)).inv.toNatTrans.app
              (ULift.up (Discrete.mk j.2)) ≫
            eqToHom (congrArg (fun p => ULift.up (Discrete.mk p))
              (initialChart_pt_phi U j i Z' ((initialSrc U j i).V.obj.map u x))) ≫
            (⟨by exact NatTrans.naturality_apply (initialChartPhi U j i).hom u x⟩ :
              (ULift.up (Discrete.mk ((initialChartPhi U j i).hom.app Z'
                ((initialSrc U j i).V.obj.map u x))) :
                  (ofAlgSpace U.V).toSchPseudofunctor.obj ⟨Z'⟩) ⟶
                (ULift.up (Discrete.mk (U.V.obj.map u ((initialChartPhi U j i).hom.app Z x)))))) ≫
        (U.v.naturality u.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk ((initialChartPhi U j i).hom.app Z x))) :=
    (eqToHom_map _ _).trans (naturality_conj_discrete U.v u
      (congrArg (fun p => ULift.up (Discrete.mk p)) (initialChart_pt_phi U j i Z x)) _ _)
  have hA'' : (U.v.naturality (initialChartPt U j i Z'
        ((initialSrc U j i).V.obj.map u x)).op.toLoc).inv.toNatTrans.app
        (ULift.up (Discrete.mk j.2)) =
      (Y.toSchPseudofunctor.mapComp' (initialChartPt U j i Z x).op.toLoc u.toLoc
          (initialChartPt U j i Z' ((initialSrc U j i).V.obj.map u x)).op.toLoc
          (initialChartPt_comp_toLoc U j i u x)).hom.toNatTrans.app
          ((U.v.app ⟨op (etaleElemToCoGroth U j).base⟩).toFunctor.obj
            (ULift.up (Discrete.mk j.2))) ≫
        (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map
          ((U.v.naturality (initialChartPt U j i Z x).op.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk j.2))) ≫
        (U.v.naturality u.toLoc).inv.toNatTrans.app
          (((ofAlgSpace U.V).toSchPseudofunctor.map
            (initialChartPt U j i Z x).op.toLoc).toFunctor.obj (ULift.up (Discrete.mk j.2))) ≫
        (U.v.app ⟨Z'⟩).toFunctor.map
          ((Pseudofunctor.mapComp' (ofAlgSpace U.V).toSchPseudofunctor
              (initialChartPt U j i Z x).op.toLoc u.toLoc
              (initialChartPt U j i Z' ((initialSrc U j i).V.obj.map u x)).op.toLoc
              (initialChartPt_comp_toLoc U j i u x)).inv.toNatTrans.app
              (ULift.up (Discrete.mk j.2))) :=
    hA'
  rw [hN, initialChartα_hom, initialChartα_hom, hA'']
  rw [hE, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, K']
  convert initialChart_chain_eq (U.v.app ⟨Z'⟩).toFunctor
    (initialChart_E1 U j i Z' ((initialSrc U j i).V.obj.map u x))
    (initialChart_E1 U j i Z' ((initialSrc U j i).V.obj.map u x)) _ _ _ _
    (eqToHom_map (Y.toSchPseudofunctor.map u.toLoc).toFunctor (initialChart_E1 U j i Z x))
    _ _ _ _ _ _ using 1
  all_goals first
    | rfl
    | exact eq_of_heq (HEq.refl _)
    | simp

set_option backward.isDefEq.respectTransparency false in
/-- The chart map at an initial element `j`: from the postcomposition of the étale object of the
whole open of the scheme of `j` along the point map to the chart `U`, given by the representing
isomorphism restricted to the whole open, with pointwise cells the inverse naturality
isomorphisms of the chart map of `U`. -/
def initialChartHom
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j) :
    (etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth U j))
      (initialPoint_etale U j i)).obj
      (schemeEtaleObj (etaleElemToCoGroth U j).base
        (⊤ : ((etaleElemToCoGroth U j).base).Opens).ι) ⟶ U :=
  EtaleSiteHom.ofComponents (initialChartPhi U j i) (initialChartα U j i)
    (fun u x => initialChartα_naturality U j i u x)

/-- The underlying map of `initialChartHom`: the representing isomorphism restricted to the whole
open, after the equalities of underlying spaces. -/
theorem initialChartHom_φ
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j) :
    (initialChartHom U j i).φ =
      eqToHom (etalePostcompFunctor_obj_underlying (projectiveBundlePoint (etaleElemToCoGroth U j))
        (initialPoint_etale U j i)
        (schemeEtaleObj (etaleElemToCoGroth U j).base
          (⊤ : ((etaleElemToCoGroth U j).base).Opens).ι)) ≫
      eqToHom (show (schemeEtaleObj (etaleElemToCoGroth U j).base
          (⊤ : ((etaleElemToCoGroth U j).base).Opens).ι).V =
        AlgSpace.ofScheme.obj (⊤ : ((etaleElemToCoGroth U j).base).Opens).toScheme from rfl) ≫
      AlgSpace.ofScheme.map (Scheme.topIso (etaleElemToCoGroth U j).base).hom ≫
      (ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj j.1.unop) (Y := U.V)
        (Functor.Elements.representableByOfIsInitial i).toIso).hom := by
  show initialChartPhi U j i = _
  unfold initialChartPhi
  rfl

instance initialChartHom_isIso
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j) : IsIso (initialChartHom U j i) :=
  chart_iso_of_iso_underlying _ (by
    rw [initialChartHom_φ]
    exact (eqToIso (etalePostcompFunctor_obj_underlying
        (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i)
        (schemeEtaleObj (etaleElemToCoGroth U j).base
          (⊤ : ((etaleElemToCoGroth U j).base).Opens).ι)) ≪≫
      eqToIso (show (schemeEtaleObj (etaleElemToCoGroth U j).base
          (⊤ : ((etaleElemToCoGroth U j).base).Opens).ι).V =
        AlgSpace.ofScheme.obj (⊤ : ((etaleElemToCoGroth U j).base).Opens).toScheme from rfl) ≪≫
      AlgSpace.ofScheme.mapIso (Scheme.topIso (etaleElemToCoGroth U j).base) ≪≫
      ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj j.1.unop) (Y := U.V)
        (Functor.Elements.representableByOfIsInitial i).toIso).isIso_hom)

private theorem initialChartHom_α_eq (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (j : U.V.obj.Elements) (i : IsInitial j) (Z : Scheme.{u}ᵒᵖ)
    (x : (initialSrc U j i).V.obj.obj Z) :
    ((initialChartHom U j i).α Z x).hom = (initialChartα U j i Z x).hom := by
  change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
    (initialChartHom U j i).iso ⟨Z⟩)).hom.app (ULift.up (Discrete.mk x)) = _
  rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  rfl

private theorem heq_eqToHom_comp_comp_eqToHom {C : Type*} [Category C] {A A' B B' : C}
    (h₁ : A = A') (m : A' ⟶ B') (h₂ : B' = B) : HEq (eqToHom h₁ ≫ m ≫ eqToHom h₂) m := by
  cases h₁
  cases h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact HEq.rfl

/-- The pointwise cell of `initialChartHom` at a point `x` is, up to equalities of objects, the
inverse naturality isomorphism of the chart map of `U` at the map from the scheme of `x` to the
scheme of `j` given by `x`. -/
theorem initialChartHom_α_hom_heq (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (j : U.V.obj.Elements) (i : IsInitial j) (Z : Scheme.{u}ᵒᵖ)
    (x : ((etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth U j))
      (initialPoint_etale U j i)).obj (schemeEtaleObj (etaleElemToCoGroth U j).base
        (⊤ : ((etaleElemToCoGroth U j).base).Opens).ι)).V.obj.obj Z) :
    HEq ((initialChartHom U j i).α Z x).hom
      ((U.v.naturality ((show Z.unop ⟶ (⊤ : ((etaleElemToCoGroth U j).base).Opens).toScheme from
          (eqToHom (etalePostcompFunctor_obj_underlying
            (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i)
            (schemeEtaleObj (etaleElemToCoGroth U j).base
              (⊤ : ((etaleElemToCoGroth U j).base).Opens).ι))).hom.app Z x) ≫
          (⊤ : ((etaleElemToCoGroth U j).base).Opens).ι).op.toLoc).inv.toNatTrans.app
        (ULift.up (Discrete.mk j.2))) := by
  rw [initialChartHom_α_eq, initialChartα_hom]
  exact heq_eqToHom_comp_comp_eqToHom _ _ _

/-- The chart isomorphism at an initial element `j`: postcomposition of the étale object of
the whole open of the scheme of `j` along the point map is isomorphic to the chart `U`, by
the chart map given by the representing isomorphism restricted to the whole open, whiskered
with the point cell. -/
def initialChartIso
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j) :
    (etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth U j))
      (initialPoint_etale U j i)).obj
      (let T := (etaleElemToCoGroth U j).base
       let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
       (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
         chart.v chart.isEtale).obj ⊤) ≅ U :=
  ((etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth U j))
      (initialPoint_etale U j i)).mapIso (zariskiIsoG (etaleElemToCoGroth U j).base ⊤)).symm ≪≫
    asIso (initialChartHom U j i)

private theorem initialChartIso_hom_aux
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j) :
    (initialChartIso U j i).hom =
      (etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth U j))
        (initialPoint_etale U j i)).map (zariskiIsoG (etaleElemToCoGroth U j).base ⊤).inv ≫
        initialChartHom U j i :=
  rfl

/-- The forward map of `initialChartIso` is the postcomposed inverse Zariski comparison followed
by `initialChartHom`. -/
theorem initialChartIso_hom
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j) :
    (initialChartIso U j i).hom =
      (etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth U j))
        (initialPoint_etale U j i)).map (zariskiIsoG (etaleElemToCoGroth U j).base ⊤).inv ≫
        initialChartHom U j i :=
  initialChartIso_hom_aux U j i

/-- A morphism heterogeneously equal to the identity of its target is an `eqToHom`. -/
private theorem eq_eqToHom_of_heq_id {C : Type*} [Category C] {A B : C} (f : A ⟶ B)
    (h : A = B) (hf : HEq f (𝟙 B)) : f = eqToHom h := by
  cases h
  exact eq_of_heq hf

private theorem chartMapInvPhi (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j) :
    HEq ((etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth U j))
        (initialPoint_etale U j i)).map (zariskiIsoG (etaleElemToCoGroth U j).base ⊤).inv).φ
      (𝟙 ((etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth U j))
        (initialPoint_etale U j i)).obj (schemeEtaleObj (etaleElemToCoGroth U j).base
          (⊤ : ((etaleElemToCoGroth U j).base).Opens).ι)).V) := by
  have hsrc : (schemeEtaleObj (etaleElemToCoGroth U j).base
      (⊤ : ((etaleElemToCoGroth U j).base).Opens).ι).V =
      AlgSpace.ofScheme.obj (⊤ : ((etaleElemToCoGroth U j).base).Opens).toScheme := rfl
  have hund := etalePostcompFunctor_obj_underlying
    (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i)
    (schemeEtaleObj (etaleElemToCoGroth U j).base (⊤ : ((etaleElemToCoGroth U j).base).Opens).ι)
  exact (etalePostcompFunctor_map_φ (projectiveBundlePoint (etaleElemToCoGroth U j))
    (initialPoint_etale U j i) (zariskiIsoG (etaleElemToCoGroth U j).base ⊤).inv).trans
      ((zariskiIsoG_inv_φ_heq (etaleElemToCoGroth U j).base ⊤).trans
        (Stacks.CategoryTheory.Functor.heq_id_of_eq (hsrc.symm.trans hund.symm)))

set_option backward.isDefEq.respectTransparency false in
@[blueprint "HodgeAtoms.Stack.initialChartIso_hom_phi"]
theorem initialChartIso_hom_phi (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j) :
    (initialChartIso U j i).hom.φ =
      eqToHom (etalePostcompFunctor_obj_underlying (projectiveBundlePoint (etaleElemToCoGroth U j))
        (initialPoint_etale U j i)
        ((zariskiRestrictionSiteFunctor (schemeStack (etaleElemToCoGroth U j).base).toSchPseudofunctor
          (etaleElemToCoGroth U j).base
          (((schemeEtaleComparisonFunctor (etaleElemToCoGroth U j).base).obj
            (Scheme.Etale.mk (𝟙 (etaleElemToCoGroth U j).base))).object).v
          (((schemeEtaleComparisonFunctor (etaleElemToCoGroth U j).base).obj
            (Scheme.Etale.mk (𝟙 (etaleElemToCoGroth U j).base))).object).isEtale).obj ⊤)) ≫
      eqToHom (show ((zariskiRestrictionSiteFunctor
          (schemeStack (etaleElemToCoGroth U j).base).toSchPseudofunctor
          (etaleElemToCoGroth U j).base
          (((schemeEtaleComparisonFunctor (etaleElemToCoGroth U j).base).obj
            (Scheme.Etale.mk (𝟙 (etaleElemToCoGroth U j).base))).object).v
          (((schemeEtaleComparisonFunctor (etaleElemToCoGroth U j).base).obj
            (Scheme.Etale.mk (𝟙 (etaleElemToCoGroth U j).base))).object).isEtale).obj ⊤).V =
        AlgSpace.ofScheme.obj (⊤ : ((etaleElemToCoGroth U j).base).Opens).toScheme from rfl) ≫
      AlgSpace.ofScheme.map (Scheme.topIso (etaleElemToCoGroth U j).base).hom ≫
      (ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj j.1.unop) (Y := U.V)
        (Functor.Elements.representableByOfIsInitial i).toIso).hom := by
  rw [initialChartIso_hom, EtaleSiteHom.comp_φ, initialChartHom_φ,
    eq_eqToHom_of_heq_id _ _ (chartMapInvPhi U j i)]
  swap
  · exact (etalePostcompFunctor_obj_underlying _ _ _).trans
      (etalePostcompFunctor_obj_underlying _ _ _).symm
  simp only [eqToHom_trans_assoc]

end HodgeAtoms.Stack
