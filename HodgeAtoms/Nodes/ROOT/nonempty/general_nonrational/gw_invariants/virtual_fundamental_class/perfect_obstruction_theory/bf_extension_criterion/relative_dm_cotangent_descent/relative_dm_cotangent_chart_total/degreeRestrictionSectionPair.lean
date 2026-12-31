module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeInclusionCocontinuous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialDegreePullbackFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialDegreePullbackFunctor.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.pullbackFunctorCompIso.api
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import Mathlib.CategoryTheory.Sites.CoverLifting
import HodgeAtoms.Nodes.def.stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- Helper: for a morphism of algebraic spaces, the underlying equality of presheaf
morphisms from a strong transformation isomorphism between `ofPresheafHom` composites. -/
theorem ofPresheafHom_eq_of_iso {W V X_t Y : AlgSpace.{u}}
    (φ : W ⟶ V) (φV : V ⟶ Y) (φW : W ⟶ X_t) (a : X_t ⟶ Y)
    (α : @Iso ((ofAlgSpace W).toSchPseudofunctor ⟶ (ofAlgSpace Y).toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory)
      (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom φ.hom) (ofPresheafHom φV.hom))
      (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom φW.hom) (ofPresheafHom a.hom))) :
    φ ≫ φV = φW ≫ a := by
  apply InducedCategory.hom_ext
  ext T x
  exact Pseudofunctor.ofPresheaf.eq_of_hom (X := T)
    ((α.hom.as.app (LocallyDiscrete.mk T)).toNatTrans.app
      ((Pseudofunctor.ofPresheaf.objEquiv T).symm x))

/-- Helper: every étale object over an algebraic space `D.obj n` has structure map
strictly equal to `ofPresheafHom` of the degree-inclusion structure map. -/
theorem algebraicSpaceEtaleObject_v_eq_degreeInclusion
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (n : SemiSimplexCategoryᵒᵖ)
    (U : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor) :
    U.v = HodgeAtoms.Stack.ofPresheafHom
      (((SimplicialSpaceEtaleSite.degreeInclusion D n).obj U).obj.hom).hom := by
  obtain ⟨φ0, hφ0, e, he⟩ := (algebraicSpace_etaleSite_comparison (D.obj n)).1 U
  have hφ : φ0 = ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj U).obj.hom := by
    apply InducedCategory.hom_ext
    ext T x
    have h := Pseudofunctor.ofPresheaf.eq_of_hom (X := T)
      ((e.hom.iso.hom.as.app (LocallyDiscrete.mk T)).toNatTrans.app
        ((Pseudofunctor.ofPresheaf.objEquiv T).symm x))
    rw [he] at h
    exact h.symm
  subst hφ
  apply strongTrans_ofPresheaf_ext
  intro T x
  have h := Pseudofunctor.ofPresheaf.eq_of_hom (X := T.as)
    ((e.hom.iso.hom.as.app T).toNatTrans.app x)
  rw [he] at h
  exact h

/-- Helper: build the strong-transformation isomorphism of a section pair from a
commuting square of morphisms of algebraic spaces. -/
def mkSectionPairIso
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (X.obj n)).toSchPseudofunctor)
    {φV : V.V ⟶ Y.obj n} (hvV : V.v = ofPresheafHom φV.hom)
    {φW : W.V ⟶ X.obj n} (hvW : W.v = ofPresheafHom φW.hom)
    (φ : W.V ⟶ V.V) (hφ : φ ≫ φV = φW ≫ a.app n) :
    @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory)
      (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom φ.hom) V.v)
      (Pseudofunctor.StrongTrans.vcomp W.v (SpaceMap (a.app n))) := by
  let _ : Category ((ofAlgSpace W.V).toSchPseudofunctor ⟶ (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :=
    Pseudofunctor.StrongTrans.homCategory
  have hL : @Eq ((ofAlgSpace W.V).toSchPseudofunctor ⟶ (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom φ.hom) V.v)
      (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom φ.hom) (ofPresheafHom φV.hom)) :=
    congrArg (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom φ.hom)) hvV
  have hR : @Eq ((ofAlgSpace W.V).toSchPseudofunctor ⟶ (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom φW.hom) (ofPresheafHom (a.app n).hom))
      (Pseudofunctor.StrongTrans.vcomp W.v (SpaceMap (a.app n))) :=
    congrArg (fun t => Pseudofunctor.StrongTrans.vcomp t (ofPresheafHom (a.app n).hom)) hvW.symm
  have hM : @Eq ((ofAlgSpace W.V).toSchPseudofunctor ⟶ (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
      (ofPresheafHom (φ ≫ φV).hom) (ofPresheafHom (φW ≫ a.app n).hom) :=
    congrArg (fun m : W.V ⟶ Y.obj n => ofPresheafHom m.hom) hφ
  exact (eqToIso hL).trans
    (((CategoryTheory.Pseudofunctor.ofPresheafMapComp φ.hom φV.hom).symm).trans
      ((eqToIso hM).trans
        ((CategoryTheory.Pseudofunctor.ofPresheafMapComp φW.hom (a.app n).hom).trans (eqToIso hR))))

/-- Helper: lift a commuting square `(φ : W.V ⟶ V.V, φ ≫ φV = φW ≫ a.app n)` to a
unique étale site morphism `W ⟶ (degreePullbackFunctor a n).obj V`. -/
def liftToDegreePullback
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (X.obj n)).toSchPseudofunctor)
    (φ : W.V ⟶ V.V)
    (hcomm : φ ≫ ((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V).obj.hom =
      ((SimplicialSpaceEtaleSite.degreeInclusion X n).obj W).obj.hom ≫ a.app n) :
    { k : W ⟶ (SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj V //
      EtaleSiteHom.φ k ≫ eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V) ≫
        ObjectProperty.homMk (pullback.snd (a.app n).hom
          (((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V).obj.hom).hom) = φ } := by
  let pV := (SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj V
  let φV : V.V ⟶ Y.obj n := ((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V).obj.hom
  let φW : W.V ⟶ X.obj n := ((SimplicialSpaceEtaleSite.degreeInclusion X n).obj W).obj.hom
  let hPV : pV.V = SimplicialSpaceEtaleSite.pullbackSpace a
      ((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V) :=
    SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V
  let fst0 : SimplicialSpaceEtaleSite.pullbackSpace a
      ((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V) ⟶ X.obj n :=
    ObjectProperty.homMk (pullback.fst (a.app n).hom φV.hom)
  let snd0 : SimplicialSpaceEtaleSite.pullbackSpace a
      ((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V) ⟶ V.V :=
    ObjectProperty.homMk (pullback.snd (a.app n).hom φV.hom)
  let ψ : W.V ⟶ pV.V :=
    (ObjectProperty.homMk (pullback.lift φW.hom φ.hom
      (congrArg InducedCategory.Hom.hom hcomm).symm) :
      W.V ⟶ SimplicialSpaceEtaleSite.pullbackSpace a
        ((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V)) ≫
      eqToHom hPV.symm
  have hψ_fst : ψ ≫ (eqToHom hPV ≫ fst0) = φW := by
    dsimp only [ψ]
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    apply InducedCategory.hom_ext
    exact pullback.lift_fst _ _ _
  have hψ_snd : ψ ≫ (eqToHom hPV ≫ snd0) = φ := by
    dsimp only [ψ]
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    apply InducedCategory.hom_ext
    exact pullback.lift_snd _ _ _
  have hex := ((algebraicSpace_etaleSite_comparison (X.obj n)).2 W pV φW (eqToHom hPV ≫ fst0)
    (algebraicSpaceEtaleObject_v_eq_degreeInclusion n W)
    (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_v a n V)).2 ψ hψ_fst
  refine ⟨Classical.choose hex, ?_⟩
  rw [(Classical.choose_spec hex).1]
  exact hψ_snd

/-- Helper: uniqueness of morphisms into `(degreePullbackFunctor a n).obj V` from their
composition with the second projection. -/
theorem degreePullback_hom_ext
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (X.obj n)).toSchPseudofunctor)
    (k₁ k₂ : W ⟶ (SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj V)
    (h : EtaleSiteHom.φ k₁ ≫ eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V) ≫
        ObjectProperty.homMk (pullback.snd (a.app n).hom
          (((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V).obj.hom).hom) =
      EtaleSiteHom.φ k₂ ≫ eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V) ≫
        ObjectProperty.homMk (pullback.snd (a.app n).hom
          (((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V).obj.hom).hom)) :
    k₁ = k₂ := by
  let pV := (SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj V
  let φV : V.V ⟶ Y.obj n := ((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V).obj.hom
  let φW : W.V ⟶ X.obj n := ((SimplicialSpaceEtaleSite.degreeInclusion X n).obj W).obj.hom
  let hPV : pV.V = SimplicialSpaceEtaleSite.pullbackSpace a
      ((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V) :=
    SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V
  let fst0 : SimplicialSpaceEtaleSite.pullbackSpace a
      ((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V) ⟶ X.obj n :=
    ObjectProperty.homMk (pullback.fst (a.app n).hom φV.hom)
  let hcmp := (algebraicSpace_etaleSite_comparison (X.obj n)).2 W pV φW (eqToHom hPV ≫ fst0)
    (algebraicSpaceEtaleObject_v_eq_degreeInclusion n W)
    (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_v a n V)
  have hf1 : EtaleSiteHom.φ k₁ ≫ (eqToHom hPV ≫ fst0) = φW := hcmp.1 k₁
  have hf2 : EtaleSiteHom.φ k₂ ≫ (eqToHom hPV ≫ fst0) = φW := hcmp.1 k₂
  have hφ : EtaleSiteHom.φ k₁ = EtaleSiteHom.φ k₂ := by
    have h0 : EtaleSiteHom.φ k₁ ≫ eqToHom hPV = EtaleSiteHom.φ k₂ ≫ eqToHom hPV := by
      have h1_hom : (EtaleSiteHom.φ k₁ ≫ eqToHom hPV).hom ≫
            pullback.fst (a.app n).hom φV.hom =
          (EtaleSiteHom.φ k₂ ≫ eqToHom hPV).hom ≫
            pullback.fst (a.app n).hom φV.hom := by
        exact congrArg InducedCategory.Hom.hom (by
          change (EtaleSiteHom.φ k₁ ≫ eqToHom hPV) ≫ fst0 =
            (EtaleSiteHom.φ k₂ ≫ eqToHom hPV) ≫ fst0
          rw [Category.assoc, Category.assoc]
          exact hf1.trans hf2.symm)
      have h2_hom : (EtaleSiteHom.φ k₁ ≫ eqToHom hPV).hom ≫
            pullback.snd (a.app n).hom φV.hom =
          (EtaleSiteHom.φ k₂ ≫ eqToHom hPV).hom ≫
            pullback.snd (a.app n).hom φV.hom := by
        exact congrArg InducedCategory.Hom.hom (by
          change (EtaleSiteHom.φ k₁ ≫ eqToHom hPV) ≫
              ObjectProperty.homMk (pullback.snd (a.app n).hom φV.hom) =
            (EtaleSiteHom.φ k₂ ≫ eqToHom hPV) ≫
              ObjectProperty.homMk (pullback.snd (a.app n).hom φV.hom)
          rw [Category.assoc, Category.assoc]
          exact h)
      apply InducedCategory.hom_ext
      apply pullback.hom_ext
      · exact h1_hom
      · exact h2_hom
    calc EtaleSiteHom.φ k₁ = (EtaleSiteHom.φ k₁ ≫ eqToHom hPV) ≫ eqToHom hPV.symm := by simp
      _ = (EtaleSiteHom.φ k₂ ≫ eqToHom hPV) ≫ eqToHom hPV.symm := by rw [h0]
      _ = EtaleSiteHom.φ k₂ := by simp
  have hu := hcmp.2 (EtaleSiteHom.φ k₂) hf2
  exact ((Classical.choose_spec hu).2 k₁ hφ).trans ((Classical.choose_spec hu).2 k₂ rfl).symm

/-- For a map `a : X ⟶ Y` of semisimplicial algebraic spaces and degree `n`, the
section-pair presheaf of `a_n : X_n ⟶ Y_n` at an étale chart `V` of `Y_n` is
naturally isomorphic to the representable presheaf of the
degreewise pullback `degreePullbackFunctor a n` at `V`. -/
def sectionPairPresheafIsoPullbackYoneda
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :
    sectionPairPresheaf (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n))
      (SpaceMap (a.app n)) V
      (algebraicSpace_isDeligneMumford (Y.obj n))
      (algebraicSpace_isDeligneMumford (X.obj n)) ≅
    yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj V) := by
  let hYn := algebraicSpace_isDeligneMumford (Y.obj n)
  let hXn := algebraicSpace_isDeligneMumford (X.obj n)
  let pV := (SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj V
  let φV : V.V ⟶ Y.obj n := ((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V).obj.hom
  let hPV : pV.V = SimplicialSpaceEtaleSite.pullbackSpace a
      ((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V) :=
    SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V
  let sndP : pV.V ⟶ V.V := eqToHom hPV ≫
    ObjectProperty.homMk (pullback.snd (a.app n).hom φV.hom)
  let fstP : pV.V ⟶ X.obj n := eqToHom hPV ≫
    ObjectProperty.homMk (pullback.fst (a.app n).hom φV.hom)
  have hpb_eq : sndP ≫ φV = fstP ≫ a.app n := by
    dsimp only [sndP, fstP]
    rw [Category.assoc, Category.assoc]
    congr 1
    apply InducedCategory.hom_ext
    exact pullback.condition.symm
  have hcomm : ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace (X.obj n)).toSchPseudofunctor)
      (s : (sectionPairPresheaf (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n))
        (SpaceMap (a.app n)) V hYn hXn).obj (op W)),
      s.1 ≫ φV = ((SimplicialSpaceEtaleSite.degreeInclusion X n).obj W).obj.hom ≫ a.app n := by
    intro W ⟨φ, α⟩
    have hα : @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory)
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom φ.hom) V.v)
        (Pseudofunctor.StrongTrans.vcomp W.v (ofPresheafHom (a.app n).hom)) := α
    rw [algebraicSpaceEtaleObject_v_eq_degreeInclusion n V,
        algebraicSpaceEtaleObject_v_eq_degreeInclusion n W] at hα
    exact ofPresheafHom_eq_of_iso φ φV
      ((SimplicialSpaceEtaleSite.degreeInclusion X n).obj W).obj.hom (a.app n) hα
  let eqvApp : ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace (X.obj n)).toSchPseudofunctor),
      (sectionPairPresheaf (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n))
        (SpaceMap (a.app n)) V hYn hXn).obj (op W) ≃ (W ⟶ pV) := fun W =>
    { toFun := fun s => (liftToDegreePullback a n V W s.1 (hcomm W s)).1
      invFun := fun k =>
        let hk : EtaleSiteHom.φ k ≫ fstP =
            ((SimplicialSpaceEtaleSite.degreeInclusion X n).obj W).obj.hom :=
          ((algebraicSpace_etaleSite_comparison (X.obj n)).2 W pV _ fstP
            (algebraicSpaceEtaleObject_v_eq_degreeInclusion n W)
            (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_v a n V)).1 k
        ⟨EtaleSiteHom.φ k ≫ sndP, mkSectionPairIso a n V W
          (algebraicSpaceEtaleObject_v_eq_degreeInclusion n V)
          (algebraicSpaceEtaleObject_v_eq_degreeInclusion n W)
          (EtaleSiteHom.φ k ≫ sndP) (by
            change (EtaleSiteHom.φ k ≫ sndP) ≫ φV = _
            rw [Category.assoc, hpb_eq, ← Category.assoc, hk])⟩
      left_inv := fun s =>
        spSectionPair_ext (SpaceMap (a.app n)) V W (liftToDegreePullback a n V W s.1 _).2
      right_inv := fun k => by
        apply degreePullback_hom_ext a n V W
        exact (liftToDegreePullback a n V W (EtaleSiteHom.φ k ≫ sndP) _).2 }
  exact NatIso.ofComponents (fun Wop => (eqvApp Wop.unop).toIso) (by
    intro Wop W'op f
    ext s
    apply degreePullback_hom_ext a n V W'op.unop
    let s' := (sectionPairPresheaf (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n))
      (SpaceMap (a.app n)) V hYn hXn).map f s
    have hL : EtaleSiteHom.φ (liftToDegreePullback a n V W'op.unop s'.1
        (hcomm W'op.unop s')).1 ≫ sndP = s'.1 :=
      (liftToDegreePullback a n V W'op.unop s'.1 _).2
    have hR : EtaleSiteHom.φ (f.unop ≫ (liftToDegreePullback a n V Wop.unop s.1
        (hcomm Wop.unop s)).1) ≫ sndP = s'.1 := by
      rw [EtaleSiteHom.comp_φ, Category.assoc]
      have h2 := (liftToDegreePullback a n V Wop.unop s.1 (hcomm Wop.unop s)).2
      exact (congrArg (EtaleSiteHom.φ f.unop ≫ ·) h2).trans rfl
    exact hL.trans hR.symm)

/-- The underlying morphism of `sectionPairPresheafIsoPullbackYoneda.hom` composes with
the second pullback projection to recover the section-pair morphism. -/
theorem sectionPairPresheafIsoPullbackYoneda_hom_app_snd
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (X.obj n)).toSchPseudofunctor)
    (s : (sectionPairPresheaf (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n))
      (SpaceMap (a.app n)) V
      (algebraicSpace_isDeligneMumford (Y.obj n))
      (algebraicSpace_isDeligneMumford (X.obj n))).obj (op W)) :
    EtaleSiteHom.φ ((sectionPairPresheafIsoPullbackYoneda a n V).hom.app (op W) s) ≫
      eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V) ≫
        ObjectProperty.homMk (pullback.snd (a.app n).hom
          (((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V).obj.hom).hom) =
    s.1 := by
  dsimp only [sectionPairPresheafIsoPullbackYoneda, NatIso.ofComponents_hom_app]
  refine (liftToDegreePullback a n V W s.1 ?_).2
  rcases s with ⟨φ, α⟩
  have hα : @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory)
      (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom φ.hom) V.v)
      (Pseudofunctor.StrongTrans.vcomp W.v (ofPresheafHom (a.app n).hom)) := α
  rw [algebraicSpaceEtaleObject_v_eq_degreeInclusion n V,
      algebraicSpaceEtaleObject_v_eq_degreeInclusion n W] at hα
  exact ofPresheafHom_eq_of_iso φ
    ((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V).obj.hom
    ((SimplicialSpaceEtaleSite.degreeInclusion X n).obj W).obj.hom (a.app n) hα

/-- Naturality of `sectionPairPresheafIsoPullbackYoneda` in the chart `V`. -/
theorem sectionPairPresheafIsoPullbackYoneda_naturality
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    {V' V : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor}
    (f : V' ⟶ V) :
    (sectionPairPostcomposition (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n))
      (SpaceMap (a.app n)) f
      (algebraicSpace_isDeligneMumford (Y.obj n))
      (algebraicSpace_isDeligneMumford (X.obj n))).hom ≫
      (sectionPairPresheafIsoPullbackYoneda a n V).hom =
    (sectionPairPresheafIsoPullbackYoneda a n V').hom ≫
      yoneda.map ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).map f) := by
  ext Wop s
  apply degreePullback_hom_ext a n V Wop.unop
  let φV : V.V ⟶ Y.obj n := ((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V).obj.hom
  let φV' : V'.V ⟶ Y.obj n := ((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V').obj.hom
  have hsnd_nat :
      EtaleSiteHom.φ ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).map f) ≫
        eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V) ≫
        ObjectProperty.homMk (pullback.snd (a.app n).hom φV.hom) =
      eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V') ≫
        ObjectProperty.homMk (pullback.snd (a.app n).hom φV'.hom) ≫
        EtaleSiteHom.φ f := by
    rw [SimplicialSpaceEtaleSite.degreePullbackFunctor_map_φ a n f]
    apply InducedCategory.hom_ext
    have hmap : ((SimplicialSpaceEtaleSite.pullbackFunctor a).map
        ((SimplicialSpaceEtaleSite.degreeInclusion Y n).map f)).hom.left.hom =
      pullback.map (a.app n).hom φV'.hom (a.app n).hom φV.hom
        (X.map (𝟙 n)).hom (EtaleSiteHom.φ f).hom (Y.map (𝟙 n)).hom
        (by simp)
        (congrArg InducedCategory.Hom.hom
          (((SimplicialSpaceEtaleSite.degreeInclusion Y n).map f).hom.w).symm) := rfl
    change (eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V')).hom ≫
        ((SimplicialSpaceEtaleSite.pullbackFunctor a).map
          ((SimplicialSpaceEtaleSite.degreeInclusion Y n).map f)).hom.left.hom ≫
        (eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V).symm).hom ≫
        (eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V)).hom ≫
        pullback.snd (a.app n).hom φV.hom =
      (eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V')).hom ≫
        pullback.snd (a.app n).hom φV'.hom ≫ (EtaleSiteHom.φ f).hom
    congr 1
    have h1 : InducedCategory.Hom.hom
          (eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V).symm :
            SimplicialSpaceEtaleSite.pullbackSpace a ((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V) ⟶
              ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj V).V) ≫
        InducedCategory.Hom.hom
          (eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V) :
            ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj V).V ⟶
              SimplicialSpaceEtaleSite.pullbackSpace a ((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V)) =
        𝟙 _ := by
      have hh := congrArg InducedCategory.Hom.hom
        (eqToHom_trans (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V).symm
          (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V))
      exact hh.trans rfl
    have h2 : (eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V).symm).hom ≫
        (eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V)).hom ≫
        pullback.snd (a.app n).hom φV.hom = pullback.snd (a.app n).hom φV.hom := by
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)).trans (Category.id_comp _)
    exact (congrArg (_ ≫ ·) h2).trans
      ((congrArg (· ≫ _) hmap).trans (pullback.lift_snd (f := (a.app n).hom) (g := φV.hom) _ _ _))
  have hLHS := sectionPairPresheafIsoPullbackYoneda_hom_app_snd a n V Wop.unop
    ((sectionPairPostcomposition (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n))
      (SpaceMap (a.app n)) f
      (algebraicSpace_isDeligneMumford (Y.obj n))
      (algebraicSpace_isDeligneMumford (X.obj n))).hom.app Wop s)
  have hRHS : EtaleSiteHom.φ (((sectionPairPresheafIsoPullbackYoneda a n V').hom.app Wop s) ≫
        (SimplicialSpaceEtaleSite.degreePullbackFunctor a n).map f) ≫
      eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V) ≫
        ObjectProperty.homMk (pullback.snd (a.app n).hom φV.hom) =
      s.1 ≫ EtaleSiteHom.φ f := by
    rw [EtaleSiteHom.comp_φ, Category.assoc, hsnd_nat]
    have hV' := sectionPairPresheafIsoPullbackYoneda_hom_app_snd a n V' Wop.unop s
    calc EtaleSiteHom.φ ((sectionPairPresheafIsoPullbackYoneda a n V').hom.app Wop s) ≫
            eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V') ≫
            ObjectProperty.homMk (pullback.snd (a.app n).hom φV'.hom) ≫ EtaleSiteHom.φ f
        = (EtaleSiteHom.φ ((sectionPairPresheafIsoPullbackYoneda a n V').hom.app Wop s) ≫
            eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V') ≫
            ObjectProperty.homMk (pullback.snd (a.app n).hom φV'.hom)) ≫ EtaleSiteHom.φ f := by
            simp only [Category.assoc]
      _ = s.1 ≫ EtaleSiteHom.φ f := congrArg (· ≫ EtaleSiteHom.φ f) hV'
  exact hLHS.trans hRHS.symm

/-- Inverse naturality of `sectionPairPresheafIsoPullbackYoneda` in the chart `V`. -/
theorem sectionPairPresheafIsoPullbackYoneda_inv_naturality
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    {V' V : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor}
    (f : V' ⟶ V) :
    (sectionPairPresheafIsoPullbackYoneda a n V').inv ≫
      (sectionPairPostcomposition (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n))
        (SpaceMap (a.app n)) f
        (algebraicSpace_isDeligneMumford (Y.obj n))
        (algebraicSpace_isDeligneMumford (X.obj n))).hom =
    yoneda.map ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).map f) ≫
      (sectionPairPresheafIsoPullbackYoneda a n V).inv := by
  let eV := sectionPairPresheafIsoPullbackYoneda a n V
  let eV' := sectionPairPresheafIsoPullbackYoneda a n V'
  let pc := (sectionPairPostcomposition (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n))
    (SpaceMap (a.app n)) f
    (algebraicSpace_isDeligneMumford (Y.obj n))
    (algebraicSpace_isDeligneMumford (X.obj n))).hom
  have h : pc ≫ eV.hom = eV'.hom ≫ yoneda.map ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).map f) :=
    sectionPairPresheafIsoPullbackYoneda_naturality a n f
  calc eV'.inv ≫ pc
      = eV'.inv ≫ pc ≫ (eV.hom ≫ eV.inv) := by rw [eV.hom_inv_id, Category.comp_id]
    _ = eV'.inv ≫ (pc ≫ eV.hom) ≫ eV.inv := by simp only [Category.assoc]
    _ = eV'.inv ≫ (eV'.hom ≫ yoneda.map ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).map f)) ≫ eV.inv := by rw [h]
    _ = (eV'.inv ≫ eV'.hom) ≫ yoneda.map ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).map f) ≫ eV.inv := by simp only [Category.assoc]
    _ = yoneda.map ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).map f) ≫ eV.inv := by rw [eV'.inv_hom_id, Category.id_comp]

/-- For a fixed chart `V`, morphisms from the section-pair sheaf at `V` to `H`
correspond by Yoneda to sections of `H` over `degreePullbackFunctor a n V`. -/
def inducedEtaleR_equiv_degreePullback
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (H : Sheaf (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor) (Type (u + 1)))
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :
    (((sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n))
      (SpaceMap (a.app n))
      (algebraicSpace_isDeligneMumford (Y.obj n))
      (algebraicSpace_isDeligneMumford (X.obj n))).obj V) ⟶ H) ≃
    H.obj.obj (op ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj V)) :=
  let e : ((sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n))
      (SpaceMap (a.app n))
      (algebraicSpace_isDeligneMumford (Y.obj n))
      (algebraicSpace_isDeligneMumford (X.obj n))).obj V).obj ≅
    yoneda.obj ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj V) :=
    sectionPairPresheafIsoPullbackYoneda a n V
  { toFun := fun m => yonedaEquiv (e.inv ≫ m.hom)
    invFun := fun x => ⟨e.hom ≫ yonedaEquiv.symm x⟩
    left_inv := fun m => by
      apply Sheaf.hom_ext
      change e.hom ≫ yonedaEquiv.symm (yonedaEquiv (e.inv ≫ m.hom)) = m.hom
      rw [Equiv.symm_apply_apply]
      exact e.hom_inv_id_assoc m.hom
    right_inv := fun x => by
      change yonedaEquiv (e.inv ≫ e.hom ≫ yonedaEquiv.symm x) = x
      rw [e.inv_hom_id_assoc, Equiv.apply_symm_apply] }

/-- For a map `a : X ⟶ Y` of semisimplicial algebraic spaces and degree `n`, the
direct image of the induced degreewise étale geometric morphism agrees with
precomposition by `degreePullbackFunctor a n` on every sheaf of types. -/
def inducedEtaleR_iso_degreePullback_app
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (H : Sheaf (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor) (Type (u + 1))) :
    ((inducedEtaleGeometricMorphism (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n))
      (SpaceMap (a.app n))
      (algebraicSpace_isDeligneMumford (Y.obj n))
      (algebraicSpace_isDeligneMumford (X.obj n))).R.obj H).obj ≅
    (SimplicialSpaceEtaleSite.degreePullbackFunctor a n).op ⋙ H.obj :=
  let hYn := algebraicSpace_isDeligneMumford (Y.obj n)
  let hXn := algebraicSpace_isDeligneMumford (X.obj n)
  let pn := SimplicialSpaceEtaleSite.degreePullbackFunctor a n
  NatIso.ofComponents (fun Vop => (inducedEtaleR_equiv_degreePullback a n H Vop.unop).toIso) (by
    intro Vop V'op f
    ext m
    change yonedaEquiv ((sectionPairPresheafIsoPullbackYoneda a n V'op.unop).inv ≫
        (sectionPairPostcomposition (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n))
          (SpaceMap (a.app n)) f.unop hYn hXn).hom ≫ m.hom) =
      H.obj.map (pn.map f.unop).op
        (yonedaEquiv ((sectionPairPresheafIsoPullbackYoneda a n Vop.unop).inv ≫ m.hom))
    have hcomp :
        (sectionPairPresheafIsoPullbackYoneda a n V'op.unop).inv ≫
          (sectionPairPostcomposition (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n))
            (SpaceMap (a.app n)) f.unop hYn hXn).hom ≫ m.hom =
        yoneda.map (pn.map f.unop) ≫
          ((sectionPairPresheafIsoPullbackYoneda a n Vop.unop).inv ≫ m.hom) :=
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ m.hom) (sectionPairPresheafIsoPullbackYoneda_inv_naturality a n f.unop))).trans
        (Category.assoc _ _ _)
    exact (congrArg yonedaEquiv hcomp).trans (yonedaEquiv_naturality _ _).symm)

/-- Pull back an étale chart `U` of `D` along a morphism `α : n ⟶ U.obj.right` in the
indexing category to get an étale chart over `D.obj n`. -/
def fiberPullback {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (n : SemiSimplexCategoryᵒᵖ) (U : SimplicialSpaceEtaleSite D) (α : n ⟶ U.obj.right) :
    AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor :=
  let P : AlgSpace.{u} :=
    ⟨pullback (D.map α).hom U.obj.hom.hom,
      isAlgebraicSpace_pullback (D.map α).hom U.obj.hom.hom
        (D.obj n).property U.obj.left.property (D.obj U.obj.right).property⟩
  let fst : P ⟶ D.obj n := ObjectProperty.homMk (pullback.fst (D.map α).hom U.obj.hom.hom)
  let snd : P ⟶ U.obj.left := ObjectProperty.homMk (pullback.snd (D.map α).hom U.obj.hom.hom)
  have hpb : IsPullback fst.hom snd.hom (D.map α).hom U.obj.hom.hom :=
    IsPullback.of_hasPullback (D.map α).hom U.obj.hom.hom
  have hfst : IsEtaleSpaceHom fst :=
    isEtaleSpaceHom_of_isPullback_fst fst snd (D.map α) U.obj.hom hpb U.property
  ⟨P, ofPresheafHom fst.hom, (isEtaleSpaceHom_iff fst).1 hfst⟩

/-- The canonical morphism `(degreeInclusion D n).obj (fiberPullback n U α) ⟶ U` in the
total site, with indexing component `α` and space component `pullback.snd`. -/
def fiberPullbackMap {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (n : SemiSimplexCategoryᵒᵖ) (U : SimplicialSpaceEtaleSite D) (α : n ⟶ U.obj.right) :
    (SimplicialSpaceEtaleSite.degreeInclusion D n).obj (fiberPullback n U α) ⟶ U := by
  let φP : (fiberPullback n U α).V ⟶ D.obj n :=
    ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj (fiberPullback n U α)).obj.hom
  have hφP : φP = ObjectProperty.homMk (pullback.fst (D.map α).hom U.obj.hom.hom) := by
    apply InducedCategory.hom_ext
    ext T x
    rfl
  let snd : (fiberPullback n U α).V ⟶ U.obj.left :=
    ObjectProperty.homMk (pullback.snd (D.map α).hom U.obj.hom.hom)
  have hw : snd ≫ U.obj.hom = φP ≫ D.map α := by
    rw [hφP]
    apply InducedCategory.hom_ext
    exact pullback.condition.symm
  exact ObjectProperty.homMk (CommaMorphism.mk snd α hw)

/-- Universal factorization through `fiberPullback`: every total-site morphism
`f : (degreeInclusion D n).obj W ⟶ U` factors uniquely through
`fiberPullbackMap n U f.hom.right`. -/
theorem fiberPullback_existsUnique_factor {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (n : SemiSimplexCategoryᵒᵖ) (U : SimplicialSpaceEtaleSite D)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
    (f : (SimplicialSpaceEtaleSite.degreeInclusion D n).obj W ⟶ U) :
    ∃! k : W ⟶ fiberPullback n U f.hom.right,
      (SimplicialSpaceEtaleSite.degreeInclusion D n).map k ≫
        fiberPullbackMap n U f.hom.right = f := by
  let α : n ⟶ U.obj.right := f.hom.right
  let φW : W.V ⟶ D.obj n := ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj W).obj.hom
  let φP : (fiberPullback n U α).V ⟶ D.obj n :=
    ObjectProperty.homMk (pullback.fst (D.map α).hom U.obj.hom.hom)
  have hw : f.hom.left ≫ U.obj.hom = φW ≫ D.map α := f.hom.w
  let ψ : W.V ⟶ (fiberPullback n U α).V :=
    ObjectProperty.homMk
      (pullback.lift φW.hom f.hom.left.hom (congrArg InducedCategory.Hom.hom hw).symm)
  have hψ_fst : ψ ≫ φP = φW := by
    apply InducedCategory.hom_ext
    exact pullback.lift_fst _ _ _
  have hψ_snd : ψ ≫ ObjectProperty.homMk (pullback.snd (D.map α).hom U.obj.hom.hom) =
      f.hom.left := by
    apply InducedCategory.hom_ext
    exact pullback.lift_snd _ _ _
  have hcmp := (algebraicSpace_etaleSite_comparison (D.obj n)).2 W (fiberPullback n U α) φW φP
    (algebraicSpaceEtaleObject_v_eq_degreeInclusion n W) rfl
  obtain ⟨k, hk, hkuniq⟩ := hcmp.2 ψ hψ_fst
  refine ⟨k, ?_, ?_⟩
  · apply ObjectProperty.hom_ext
    apply CommaMorphism.ext
    · change EtaleSiteHom.φ k ≫ ObjectProperty.homMk (pullback.snd (D.map α).hom U.obj.hom.hom) =
        f.hom.left
      exact (congrArg (· ≫ _) hk).trans hψ_snd
    · exact Category.id_comp α
  · intro k' hk'
    apply hkuniq
    have h1 : EtaleSiteHom.φ k' ≫ φP = φW := hcmp.1 k'
    have h2 : EtaleSiteHom.φ k' ≫ ObjectProperty.homMk (pullback.snd (D.map α).hom U.obj.hom.hom) =
        f.hom.left := congrArg (fun m => m.hom.left) hk'
    apply InducedCategory.hom_ext
    apply pullback.hom_ext
    · exact (congrArg InducedCategory.Hom.hom h1).trans (pullback.lift_fst _ _ _).symm
    · exact (congrArg InducedCategory.Hom.hom h2).trans (pullback.lift_snd _ _ _).symm

/-- Canonical identification of a pointwise right Kan extension along `degreeInclusion D n`
with the product over indexing morphisms `α : n ⟶ U.obj.right` of sections on `fiberPullback`. -/
def degreeInclusion_ran_equiv
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (n : SemiSimplexCategoryᵒᵖ)
    (H : (AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)ᵒᵖ ⥤ Type (u + 1))
    (U : SimplicialSpaceEtaleSite D) :
    (((SimplicialSpaceEtaleSite.degreeInclusion D n).op.ran.obj H).obj (op U)) ≃
    ∀ (α : n ⟶ U.obj.right), H.obj (op (fiberPullback n U α)) :=
  let F := SimplicialSpaceEtaleSite.degreeInclusion D n
  let hlim := F.op.isPointwiseRightKanExtensionRanCounit H (op U)
  let toPt : ∀ (j : StructuredArrow (op U) F.op),
      j.right.unop ⟶ fiberPullback n U j.hom.unop.hom.right := fun j =>
    Classical.choose (fiberPullback_existsUnique_factor n U j.right.unop j.hom.unop)
  let toPt_spec : ∀ (j : StructuredArrow (op U) F.op),
      F.map (toPt j) ≫ fiberPullbackMap n U j.hom.unop.hom.right = j.hom.unop := fun j =>
    (Classical.choose_spec (fiberPullback_existsUnique_factor n U j.right.unop j.hom.unop)).1
  let toPt_uniq : ∀ (j : StructuredArrow (op U) F.op)
      (k : j.right.unop ⟶ fiberPullback n U j.hom.unop.hom.right),
      F.map k ≫ fiberPullbackMap n U j.hom.unop.hom.right = j.hom.unop → k = toPt j := fun j =>
    (Classical.choose_spec (fiberPullback_existsUnique_factor n U j.right.unop j.hom.unop)).2
  let ct : ∀ (t : ∀ (α : n ⟶ U.obj.right), H.obj (op (fiberPullback n U α))),
      Cone (StructuredArrow.proj (op U) F.op ⋙ H) := fun t =>
    { pt := PUnit.{u + 2}
      π := { app := fun j => TypeCat.ofHom fun _ =>
               H.map (toPt j).op (t j.hom.unop.hom.right)
             naturality := fun j₁ j₂ m => by
               ext _
               dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.comp_map,
                 CategoryTheory.types_comp_apply, TypeCat.ofHom_apply]
               have hmw : F.map m.right.unop ≫ j₁.hom.unop = j₂.hom.unop :=
                 congrArg Quiver.Hom.unop m.w
               have hα : j₂.hom.unop.hom.right = j₁.hom.unop.hom.right :=
                 (congrArg (fun q => q.hom.right) hmw).symm.trans (Category.id_comp _)
               have hk : ∀ {α₁ α₂ : n ⟶ U.obj.right} (h : α₂ = α₁)
                   (k₁ : j₁.right.unop ⟶ fiberPullback n U α₁)
                   (k₂ : j₂.right.unop ⟶ fiberPullback n U α₂),
                   F.map k₁ ≫ fiberPullbackMap n U α₁ = j₁.hom.unop →
                   F.map k₂ ≫ fiberPullbackMap n U α₂ = j₂.hom.unop →
                   H.map k₂.op (t α₂) = H.map m.right (H.map k₁.op (t α₁)) := by
                 intro α₁ α₂ h k₁ k₂ h1 h2
                 subst h
                 have hm_eq : m.right.unop ≫ k₁ = k₂ := by
                   have hcomp : F.map (m.right.unop ≫ k₁) ≫ fiberPullbackMap n U α₂ =
                       F.map k₂ ≫ fiberPullbackMap n U α₂ := by
                     rw [F.map_comp, Category.assoc]
                     exact (congrArg (F.map m.right.unop ≫ ·) h1).trans (hmw.trans h2.symm)
                   have hcmp := (algebraicSpace_etaleSite_comparison (D.obj n)).2
                     j₂.right.unop (fiberPullback n U α₂)
                     ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj j₂.right.unop).obj.hom
                     (ObjectProperty.homMk (pullback.fst (D.map α₂).hom U.obj.hom.hom))
                     (algebraicSpaceEtaleObject_v_eq_degreeInclusion n j₂.right.unop) rfl
                   have hf1 : EtaleSiteHom.φ (m.right.unop ≫ k₁) ≫
                       ObjectProperty.homMk (pullback.fst (D.map α₂).hom U.obj.hom.hom) =
                       ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj j₂.right.unop).obj.hom :=
                     hcmp.1 (m.right.unop ≫ k₁)
                   have hf2 : EtaleSiteHom.φ k₂ ≫
                       ObjectProperty.homMk (pullback.fst (D.map α₂).hom U.obj.hom.hom) =
                       ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj j₂.right.unop).obj.hom :=
                     hcmp.1 k₂
                   have hsnd_eq : EtaleSiteHom.φ (m.right.unop ≫ k₁) ≫
                       ObjectProperty.homMk (pullback.snd (D.map α₂).hom U.obj.hom.hom) =
                       EtaleSiteHom.φ k₂ ≫
                       ObjectProperty.homMk (pullback.snd (D.map α₂).hom U.obj.hom.hom) :=
                     congrArg (fun q => q.hom.left) hcomp
                   have hφ_eq : EtaleSiteHom.φ (m.right.unop ≫ k₁) = EtaleSiteHom.φ k₂ := by
                     apply InducedCategory.hom_ext
                     apply pullback.hom_ext
                     · exact congrArg InducedCategory.Hom.hom (hf1.trans hf2.symm)
                     · exact congrArg InducedCategory.Hom.hom hsnd_eq
                   have hu := hcmp.2 (EtaleSiteHom.φ k₂) hf2
                   exact ((Classical.choose_spec hu).2 (m.right.unop ≫ k₁) hφ_eq).trans
                     ((Classical.choose_spec hu).2 k₂ rfl).symm
                 exact (congrArg (fun q => H.map q.op (t α₂)) hm_eq.symm).trans
                   (Functor.map_comp_apply H k₁.op m.right (t α₂))
               exact hk hα (toPt j₁) (toPt j₂) (toPt_spec j₁) (toPt_spec j₂) } }
  { toFun := fun s α =>
      (F.op.ranCounit.app H).app (op (fiberPullback n U α))
        ((F.op.ran.obj H).map (fiberPullbackMap n U α).op s)
    invFun := fun t => hlim.lift (ct t) PUnit.unit
    left_inv := fun s => by
      let c1 : Cone (StructuredArrow.proj (op U) F.op ⋙ H) :=
        { pt := PUnit.{u + 2}
          π := { app := fun j => TypeCat.ofHom fun _ =>
                   (F.op.ranCounit.app H).app j.right ((F.op.ran.obj H).map j.hom s)
                 naturality := fun j₁ j₂ m => by
                   ext _
                   exact congrArg (fun k => k s)
                     (((Functor.RightExtension.mk (F.op.ran.obj H)
                       (F.op.ranCounit.app H)).coneAt (op U)).π.naturality m) } }
      have hfac_s : hlim.lift c1 PUnit.unit = s := by
        have := hlim.uniq c1 (TypeCat.ofHom fun _ => s) (fun j => rfl)
        exact (congrArg (fun k => k PUnit.unit) this).symm
      have heq_cone : ∀ j : StructuredArrow (op U) F.op,
          H.map (toPt j).op
            ((F.op.ranCounit.app H).app (op (fiberPullback n U j.hom.unop.hom.right))
              ((F.op.ran.obj H).map (fiberPullbackMap n U j.hom.unop.hom.right).op s)) =
          (F.op.ranCounit.app H).app j.right ((F.op.ran.obj H).map j.hom s) := by
        intro j
        have hnat := (F.op.ranCounit.app H).naturality (toPt j).op
        have h1 := congrArg (fun k => k ((F.op.ran.obj H).map (fiberPullbackMap n U j.hom.unop.hom.right).op s)) hnat
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
          Functor.whiskeringLeft_obj_obj, CategoryTheory.types_comp_apply] at h1
        rw [← h1]
        have hcomp : (fiberPullbackMap n U j.hom.unop.hom.right).op ≫ (F.op.map (toPt j).op) = j.hom := by
          apply Quiver.Hom.unop_inj
          exact toPt_spec j
        exact congrArg ((F.op.ranCounit.app H).app j.right)
          ((Functor.map_comp_apply (F.op.ran.obj H) _ _ s).symm.trans
            (congrArg (fun q => (F.op.ran.obj H).map q s) hcomp))
      let t_s : ∀ (α : n ⟶ U.obj.right), H.obj (op (fiberPullback n U α)) := fun α =>
        (F.op.ranCounit.app H).app (op (fiberPullback n U α))
          ((F.op.ran.obj H).map (fiberPullbackMap n U α).op s)
      have huniq := hlim.uniq c1 (hlim.lift (ct t_s)) (fun j => by
        ext _
        exact (congrArg (fun k => k PUnit.unit) (hlim.fac (ct t_s) j)).trans (heq_cone j))
      exact (congrArg (fun k => k PUnit.unit) huniq).trans hfac_s
    right_inv := fun t => by
      funext α
      let j₀ : StructuredArrow (op U) F.op := StructuredArrow.mk (fiberPullbackMap n U α).op
      have hfac := congrArg (fun k => k PUnit.unit) (hlim.fac (ct t) j₀)
      have hid : toPt j₀ = 𝟙 (fiberPullback n U α) := by
        symm
        apply toPt_uniq j₀
        exact (congrArg (· ≫ _) (F.map_id _)).trans (Category.id_comp _)
      change (F.op.ranCounit.app H).app j₀.right ((F.op.ran.obj H).map j₀.hom (hlim.lift (ct t) PUnit.unit)) = t α
      have hmid : H.map (toPt j₀).op (t α) = t α :=
        (congrArg (fun q => H.map q.op (t α)) hid).trans
          (congrArg (fun m => m (t α)) (H.map_id (op (fiberPullback n U α))))
      exact hfac.trans hmid }

/-- The natural isomorphism `(degreeInclusion Y n ⋙ pullbackFunctor a) ≅
(degreePullbackFunctor a n ⋙ degreeInclusion X n)` of the degree square: the shared comparison
`SimplicialSpaceEtaleSite.degreeSquareIso`, whose inverse has left component
`eqToHom (degreePullbackFunctor_obj_space a n W)` and right component `𝟙 n`. -/
def degreePullbackSquareIso
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ) :
    (SimplicialSpaceEtaleSite.degreeInclusion Y n ⋙ SimplicialSpaceEtaleSite.pullbackFunctor a) ≅
      (SimplicialSpaceEtaleSite.degreePullbackFunctor a n ⋙ SimplicialSpaceEtaleSite.degreeInclusion X n) :=
  SimplicialSpaceEtaleSite.degreeSquareIso a n

/-- Pullback pasting isomorphism: for `U` in `SimplicialSpaceEtaleSite Y` and `α : n ⟶ U.obj.right`,
pulling back `fiberPullback n U α` along `a_n` agrees with `fiberPullback n ((pullbackFunctor a).obj U) α`. -/
theorem fiberPullback_paste_iso
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (U : SimplicialSpaceEtaleSite Y) (α : n ⟶ U.obj.right) :
    ∃ e : (SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj (fiberPullback n U α) ≅
        fiberPullback n ((SimplicialSpaceEtaleSite.pullbackFunctor a).obj U) α,
      (SimplicialSpaceEtaleSite.degreeInclusion X n).map e.hom ≫
        fiberPullbackMap n ((SimplicialSpaceEtaleSite.pullbackFunctor a).obj U) α =
      (degreePullbackSquareIso a n).inv.app (fiberPullback n U α) ≫
        (SimplicialSpaceEtaleSite.pullbackFunctor a).map (fiberPullbackMap n U α) := by
  let p := SimplicialSpaceEtaleSite.pullbackFunctor a
  let pn := SimplicialSpaceEtaleSite.degreePullbackFunctor a n
  let V₀ := fiberPullback n U α
  let W₀ := fiberPullback n (p.obj U) α
  let hPV : (pn.obj V₀).V = SimplicialSpaceEtaleSite.pullbackSpace a
      ((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V₀) :=
    SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V₀
  let φV₀ : V₀.V ⟶ Y.obj n := ((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V₀).obj.hom
  have hφV₀ : φV₀ = ObjectProperty.homMk (pullback.fst (Y.map α).hom U.obj.hom.hom) := by
    apply InducedCategory.hom_ext
    ext T x
    rfl
  let fstP : (pn.obj V₀).V ⟶ X.obj n := eqToHom hPV ≫ ObjectProperty.homMk (pullback.fst (a.app n).hom φV₀.hom)
  let sndP : (pn.obj V₀).V ⟶ V₀.V := eqToHom hPV ≫ ObjectProperty.homMk (pullback.snd (a.app n).hom φV₀.hom)
  let fstW : W₀.V ⟶ X.obj n := ObjectProperty.homMk (pullback.fst (X.map α).hom (p.obj U).obj.hom.hom)
  let sndW : W₀.V ⟶ (p.obj U).obj.left := ObjectProperty.homMk (pullback.snd (X.map α).hom (p.obj U).obj.hom.hom)
  have hφpV₀ : (pn.obj V₀).v = ofPresheafHom fstP.hom :=
    SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_v a n V₀
  have hφW₀ : W₀.v = ofPresheafHom fstW.hom := rfl
  have hV_cond : sndP ≫ φV₀ = fstP ≫ a.app n := by
    dsimp only [sndP, fstP]; rw [Category.assoc, Category.assoc]; congr 1
    apply InducedCategory.hom_ext; exact pullback.condition.symm
  have hW_cond : sndW ≫ (p.obj U).obj.hom = fstW ≫ X.map α := by
    apply InducedCategory.hom_ext; exact pullback.condition.symm
  have hU_hom : (p.obj U).obj.hom.hom = pullback.fst (a.app U.obj.right).hom U.obj.hom.hom :=
    SimplicialSpaceEtaleSite.pullbackFunctor_obj_hom a U
  have hnat_a : a.app n ≫ Y.map α = X.map α ≫ a.app U.obj.right := (a.naturality α).symm
  -- Forward map: pn.obj V₀ ⟶ W₀
  let sndP_U : (pn.obj V₀).V ⟶ U.obj.left :=
    sndP ≫ ObjectProperty.homMk (pullback.snd (Y.map α).hom U.obj.hom.hom)
  have hf_to_pU_eq : (fstP ≫ X.map α).hom ≫ (a.app U.obj.right).hom = sndP_U.hom ≫ U.obj.hom.hom := by
    have h1 : fstP ≫ X.map α ≫ a.app U.obj.right = fstP ≫ a.app n ≫ Y.map α :=
      congrArg (fstP ≫ ·) hnat_a.symm
    have h2 : fstP ≫ a.app n ≫ Y.map α = sndP ≫ φV₀ ≫ Y.map α := by
      exact (congrArg (· ≫ Y.map α) hV_cond.symm).trans (Category.assoc sndP φV₀ (Y.map α))
    have h3 : φV₀ ≫ Y.map α = ObjectProperty.homMk (pullback.snd (Y.map α).hom U.obj.hom.hom) ≫ U.obj.hom := by
      rw [hφV₀]; apply InducedCategory.hom_ext; exact pullback.condition
    exact congrArg InducedCategory.Hom.hom (by
      exact (Category.assoc fstP (X.map α) (a.app U.obj.right)).trans
        (h1.trans (h2.trans (congrArg (sndP ≫ ·) h3))))
  let fwd_to_pU : (pn.obj V₀).V ⟶ (p.obj U).obj.left :=
    ObjectProperty.homMk (pullback.lift (fstP ≫ X.map α).hom sndP_U.hom hf_to_pU_eq)
  have hfwd_eq : fstP.hom ≫ (X.map α).hom = fwd_to_pU.hom ≫ (p.obj U).obj.hom.hom := by
    rw [hU_hom]; exact (pullback.lift_fst _ _ _).symm
  let fwd_space : (pn.obj V₀).V ⟶ W₀.V :=
    ObjectProperty.homMk (pullback.lift fstP.hom fwd_to_pU.hom hfwd_eq)
  have hfwd_fst : fwd_space ≫ fstW = fstP := by
    apply InducedCategory.hom_ext; exact pullback.lift_fst _ _ _
  -- Inverse map: W₀ ⟶ pn.obj V₀
  let sndW_U : W₀.V ⟶ U.obj.left :=
    sndW ≫ ObjectProperty.homMk (pullback.snd (a.app U.obj.right).hom U.obj.hom.hom)
  have hi_to_V0_eq : (fstW ≫ a.app n).hom ≫ (Y.map α).hom = sndW_U.hom ≫ U.obj.hom.hom := by
    have h1 : fstW ≫ a.app n ≫ Y.map α = fstW ≫ X.map α ≫ a.app U.obj.right :=
      congrArg (fstW ≫ ·) hnat_a
    have h2 : fstW ≫ X.map α ≫ a.app U.obj.right = sndW ≫ (p.obj U).obj.hom ≫ a.app U.obj.right := by
      exact (congrArg (· ≫ a.app U.obj.right) hW_cond.symm).trans
        (Category.assoc sndW (p.obj U).obj.hom (a.app U.obj.right))
    have h3 : (p.obj U).obj.hom.hom ≫ (a.app U.obj.right).hom =
        pullback.snd (a.app U.obj.right).hom U.obj.hom.hom ≫ U.obj.hom.hom := by
      rw [hU_hom]; exact pullback.condition
    exact (congrArg InducedCategory.Hom.hom (by
      exact (Category.assoc fstW (a.app n) (Y.map α)).trans (h1.trans h2))).trans (by
      change sndW.hom ≫ ((p.obj U).obj.hom.hom ≫ (a.app U.obj.right).hom) = _
      rw [h3]; rfl)
  let inv_to_V0 : W₀.V ⟶ V₀.V :=
    ObjectProperty.homMk (pullback.lift (fstW ≫ a.app n).hom sndW_U.hom hi_to_V0_eq)
  have hinv_eq : fstW.hom ≫ (a.app n).hom = inv_to_V0.hom ≫ φV₀.hom := by
    rw [hφV₀]; exact (pullback.lift_fst _ _ _).symm
  let inv_space : W₀.V ⟶ (pn.obj V₀).V :=
    (ObjectProperty.homMk (pullback.lift fstW.hom inv_to_V0.hom hinv_eq) :
      W₀.V ⟶ SimplicialSpaceEtaleSite.pullbackSpace a
        ((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V₀)) ≫ eqToHom hPV.symm
  have hinv_fst : inv_space ≫ fstP = fstW := by
    dsimp only [inv_space, fstP]
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    apply InducedCategory.hom_ext; exact pullback.lift_fst _ _ _
  -- Lift both maps to the étale site and verify mutual inverses
  let hcmp1 := (algebraicSpace_etaleSite_comparison (X.obj n)).2 (pn.obj V₀) W₀ fstP fstW hφpV₀ hφW₀
  let hcmp2 := (algebraicSpace_etaleSite_comparison (X.obj n)).2 W₀ (pn.obj V₀) fstW fstP hφW₀ hφpV₀
  obtain ⟨fwd, hfwd_φ, -⟩ := hcmp1.2 fwd_space hfwd_fst
  obtain ⟨inv, hinv_φ, -⟩ := hcmp2.2 inv_space hinv_fst
  refine ⟨⟨fwd, inv, ?_, ?_⟩, ?_⟩
  · have hcmp_id := (algebraicSpace_etaleSite_comparison (X.obj n)).2 (pn.obj V₀) (pn.obj V₀) fstP fstP hφpV₀ hφpV₀
    have hsp : fwd_space ≫ inv_space = 𝟙 (pn.obj V₀).V := by
      have h0 : (fwd_space ≫ inv_space) ≫ eqToHom hPV = eqToHom hPV := by
        have hinv_eq' : inv_space ≫ eqToHom hPV =
            ObjectProperty.homMk (pullback.lift fstW.hom inv_to_V0.hom hinv_eq) := by
          dsimp only [inv_space]
          rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          rfl
        rw [Category.assoc, hinv_eq']
        apply InducedCategory.hom_ext
        apply pullback.hom_ext
        · change fwd_space.hom ≫ pullback.lift fstW.hom inv_to_V0.hom hinv_eq ≫
              pullback.fst (a.app n).hom φV₀.hom =
            InducedCategory.Hom.hom (eqToHom hPV) ≫ pullback.fst (a.app n).hom φV₀.hom
          exact (congrArg (fwd_space.hom ≫ ·)
            (pullback.lift_fst (f := (a.app n).hom) (g := φV₀.hom) fstW.hom inv_to_V0.hom hinv_eq)).trans
            (congrArg InducedCategory.Hom.hom hfwd_fst)
        · change fwd_space.hom ≫ pullback.lift fstW.hom inv_to_V0.hom hinv_eq ≫
              pullback.snd (a.app n).hom φV₀.hom =
            InducedCategory.Hom.hom (eqToHom hPV) ≫ pullback.snd (a.app n).hom φV₀.hom
          rw [pullback.lift_snd]
          apply pullback.hom_ext
          · change fwd_space.hom ≫ (pullback.lift (fstW ≫ a.app n).hom sndW_U.hom hi_to_V0_eq ≫
                pullback.fst (Y.map α).hom U.obj.hom.hom) = _
            rw [pullback.lift_fst]
            exact congrArg InducedCategory.Hom.hom (by
              calc fwd_space ≫ fstW ≫ a.app n = (fwd_space ≫ fstW) ≫ a.app n :=
                      (Category.assoc _ _ _).symm
                _ = fstP ≫ a.app n := congrArg (· ≫ a.app n) hfwd_fst
                _ = sndP ≫ φV₀ := hV_cond.symm)
          · change fwd_space.hom ≫ (pullback.lift (fstW ≫ a.app n).hom sndW_U.hom hi_to_V0_eq ≫
                pullback.snd (Y.map α).hom U.obj.hom.hom) = _
            rw [pullback.lift_snd]
            change fwd_space.hom ≫ (sndW.hom ≫ pullback.snd (a.app U.obj.right).hom U.obj.hom.hom) = _
            exact (Category.assoc fwd_space.hom sndW.hom _).symm.trans (by
              have h1 : fwd_space.hom ≫ sndW.hom = fwd_to_pU.hom :=
                pullback.lift_snd fstP.hom fwd_to_pU.hom hfwd_eq
              exact (congrArg (· ≫ _) h1).trans (pullback.lift_snd (fstP ≫ X.map α).hom sndP_U.hom hf_to_pU_eq))
      calc fwd_space ≫ inv_space = ((fwd_space ≫ inv_space) ≫ eqToHom hPV) ≫ eqToHom hPV.symm := by simp
        _ = eqToHom hPV ≫ eqToHom hPV.symm := by rw [h0]
        _ = 𝟙 _ := by simp
    have hu := hcmp_id.2 (𝟙 (pn.obj V₀).V) (Category.id_comp fstP)
    exact ((Classical.choose_spec hu).2 (fwd ≫ inv)
      ((EtaleSiteHom.comp_φ fwd inv).trans ((congrArg₂ (· ≫ ·) hfwd_φ hinv_φ).trans hsp))).trans
      ((Classical.choose_spec hu).2 (𝟙 (pn.obj V₀)) rfl).symm
  · have hcmp_id := (algebraicSpace_etaleSite_comparison (X.obj n)).2 W₀ W₀ fstW fstW hφW₀ hφW₀
    have hsp : inv_space ≫ fwd_space = 𝟙 W₀.V := by
      apply InducedCategory.hom_ext
      apply pullback.hom_ext
      · change inv_space.hom ≫ (pullback.lift fstP.hom fwd_to_pU.hom hfwd_eq ≫
            pullback.fst (X.map α).hom (p.obj U).obj.hom.hom) = 𝟙 _ ≫ pullback.fst _ _
        exact (congrArg (inv_space.hom ≫ ·)
          (pullback.lift_fst (f := (X.map α).hom) (g := (p.obj U).obj.hom.hom) fstP.hom fwd_to_pU.hom hfwd_eq)).trans
          ((congrArg InducedCategory.Hom.hom hinv_fst).trans (Category.id_comp _).symm)
      · change inv_space.hom ≫ (pullback.lift fstP.hom fwd_to_pU.hom hfwd_eq ≫
            pullback.snd (X.map α).hom (p.obj U).obj.hom.hom) = 𝟙 _ ≫ pullback.snd _ _
        rw [pullback.lift_snd (f := (X.map α).hom) (g := (p.obj U).obj.hom.hom) fstP.hom fwd_to_pU.hom hfwd_eq,
          Category.id_comp]
        apply pullback.hom_ext
        · change inv_space.hom ≫ (pullback.lift (fstP ≫ X.map α).hom sndP_U.hom hf_to_pU_eq ≫
              pullback.fst (a.app U.obj.right).hom U.obj.hom.hom) = _
          rw [pullback.lift_fst]
          exact (congrArg InducedCategory.Hom.hom
            ((Category.assoc inv_space fstP (X.map α)).symm.trans
              ((congrArg (· ≫ X.map α) hinv_fst).trans hW_cond.symm))).trans
            (congrArg (sndW.hom ≫ ·) hU_hom)
        · change inv_space.hom ≫ (pullback.lift (fstP ≫ X.map α).hom sndP_U.hom hf_to_pU_eq ≫
              pullback.snd (a.app U.obj.right).hom U.obj.hom.hom) = _
          rw [pullback.lift_snd]
          have hinv_snd : inv_space ≫ sndP = inv_to_V0 := by
            dsimp only [inv_space, sndP]
            rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            apply InducedCategory.hom_ext
            exact pullback.lift_snd _ _ _
          have : inv_space ≫ sndP_U = sndW_U := by
            dsimp only [sndP_U]
            rw [← Category.assoc, hinv_snd]
            apply InducedCategory.hom_ext
            exact pullback.lift_snd _ _ _
          exact congrArg InducedCategory.Hom.hom this
    have hu := hcmp_id.2 (𝟙 W₀.V) (Category.id_comp fstW)
    exact ((Classical.choose_spec hu).2 (inv ≫ fwd)
      ((EtaleSiteHom.comp_φ inv fwd).trans ((congrArg₂ (· ≫ ·) hinv_φ hfwd_φ).trans hsp))).trans
      ((Classical.choose_spec hu).2 (𝟙 W₀) rfl).symm
  · apply ObjectProperty.hom_ext
    apply CommaMorphism.ext
    · have hf_eq : fwd_space.hom ≫ pullback.snd (X.map α).hom (p.obj U).obj.hom.hom = fwd_to_pU.hom :=
        pullback.lift_snd fstP.hom fwd_to_pU.hom hfwd_eq
      apply InducedCategory.hom_ext
      refine (by rfl : _ = (EtaleSiteHom.φ fwd).hom ≫ pullback.snd (X.map α).hom (p.obj U).obj.hom.hom).trans ?_
      refine Eq.trans ?_ ((congrArg (fun m => InducedCategory.Hom.hom m ≫
            (p.map (fiberPullbackMap n U α)).hom.left.hom)
            (SimplicialSpaceEtaleSite.degreeSquareIso_inv_app_left a n V₀).symm).trans (by rfl))
      rw [hfwd_φ, hf_eq]
      apply pullback.hom_ext
      · change pullback.lift (fstP ≫ X.map α).hom sndP_U.hom hf_to_pU_eq ≫
            pullback.fst (a.app U.obj.right).hom U.obj.hom.hom = _
        rw [pullback.lift_fst]
        exact (Category.assoc _ _ _).trans
          (congrArg (InducedCategory.Hom.hom (eqToHom hPV) ≫ ·) (pullback.lift_fst _ _ _).symm)
      · change pullback.lift (fstP ≫ X.map α).hom sndP_U.hom hf_to_pU_eq ≫
            pullback.snd (a.app U.obj.right).hom U.obj.hom.hom = _
        rw [pullback.lift_snd]
        exact (Category.assoc _ _ _).trans
          (congrArg (InducedCategory.Hom.hom (eqToHom hPV) ≫ ·) (pullback.lift_snd _ _ _).symm)
    · have hr : ((degreePullbackSquareIso a n).inv.app V₀).hom.right = 𝟙 n :=
        SimplicialSpaceEtaleSite.degreeSquareIso_inv_app_right a n V₀
      change _ = ((degreePullbackSquareIso a n).inv.app V₀).hom.right ≫ _
      rw [hr]
      exact (Category.id_comp _).trans (Category.id_comp _).symm


/-- The right-Kan-extension equivalence evaluates by restricting to the chosen fiber. -/
theorem degreeInclusion_ran_equiv_apply
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (n : SemiSimplexCategoryᵒᵖ)
    (H : (AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)ᵒᵖ ⥤ Type (u + 1))
    (U : SimplicialSpaceEtaleSite D)
    (s : (((SimplicialSpaceEtaleSite.degreeInclusion D n).op.ran.obj H).obj (op U)))
    (α : n ⟶ U.obj.right) :
    degreeInclusion_ran_equiv n H U s α =
      ((SimplicialSpaceEtaleSite.degreeInclusion D n).op.ranCounit.app H).app
        (op (fiberPullback n U α))
        (((SimplicialSpaceEtaleSite.degreeInclusion D n).op.ran.obj H).map
          (fiberPullbackMap n U α).op s) := by
  rfl

/-- The inverse degreewise direct-image comparison is the inverse section equivalence. -/
theorem inducedEtaleR_iso_degreePullback_inv_apply
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (H : Sheaf (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor) (Type (u + 1)))
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
    (x : H.obj.obj (op ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj V))) :
    (inducedEtaleR_iso_degreePullback_app a n H).inv.app (op V) x =
      (inducedEtaleR_equiv_degreePullback a n H V).symm x := by
  rfl

/-- The section equivalence is natural in the target sheaf. -/
theorem inducedEtaleR_equiv_degreePullback_natural
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    {H H' : Sheaf (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor) (Type (u + 1))}
    (f : H ⟶ H') (V : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
    (m : (((sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n))
      (SpaceMap (a.app n)) (algebraicSpace_isDeligneMumford (Y.obj n))
      (algebraicSpace_isDeligneMumford (X.obj n))).obj V) ⟶ H)) :
    inducedEtaleR_equiv_degreePullback a n H' V (m ≫ f) =
      f.hom.app (op ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj V))
        (inducedEtaleR_equiv_degreePullback a n H V m) := by
  rfl

/-- The inverse section equivalence commutes with maps of target sheaves. -/
theorem inducedEtaleR_equiv_degreePullback_symm_natural
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    {H H' : Sheaf (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor) (Type (u + 1))}
    (f : H ⟶ H') (V : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
    (x : H.obj.obj (op ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj V))) :
    (inducedEtaleR_equiv_degreePullback a n H V).symm x ≫ f =
      (inducedEtaleR_equiv_degreePullback a n H' V).symm
        (f.hom.app (op ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj V)) x) := by
  apply (inducedEtaleR_equiv_degreePullback a n H' V).injective
  rw [inducedEtaleR_equiv_degreePullback_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The degree-inclusion Kan counit commutes with restriction along a level-site map. -/
theorem degreeInclusion_ranCounit_naturality
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (n : SemiSimplexCategoryᵒᵖ)
    (H : (AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)ᵒᵖ ⥤ Type (u + 1))
    {V W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor}
    (g : V ⟶ W)
    (s : ((SimplicialSpaceEtaleSite.degreeInclusion D n).op.ran.obj H).obj
      (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj W))) :
    ((SimplicialSpaceEtaleSite.degreeInclusion D n).op.ranCounit.app H).app (op V)
      (((SimplicialSpaceEtaleSite.degreeInclusion D n).op.ran.obj H).map
        ((SimplicialSpaceEtaleSite.degreeInclusion D n).map g).op s) =
      H.map g.op (((SimplicialSpaceEtaleSite.degreeInclusion D n).op.ranCounit.app H).app
        (op W) s) := by
  exact NatTrans.naturality_apply
    ((SimplicialSpaceEtaleSite.degreeInclusion D n).op.ranCounit.app H) g.op s

/-- The inverse square comparison has the canonical equality map on its chart. -/
theorem degreePullbackSquareIso_inv_left
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :
    ((degreePullbackSquareIso a n).inv.app V).hom.left =
      eqToHom (SimplicialSpaceEtaleSite.degreePullbackFunctor_obj_space a n V) :=
  SimplicialSpaceEtaleSite.degreeSquareIso_inv_app_left a n V

/-- The inverse section equivalence evaluates by restriction along the represented section pair. -/
theorem inducedEtaleR_equiv_degreePullback_symm_apply
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (H : Sheaf (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor) (Type (u + 1)))
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
    (x : H.obj.obj (op ((SimplicialSpaceEtaleSite.degreePullbackFunctor a n).obj V)))
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (X.obj n)).toSchPseudofunctor)
    (q : (((sectionPairFunctor (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n))
      (SpaceMap (a.app n)) (algebraicSpace_isDeligneMumford (Y.obj n))
      (algebraicSpace_isDeligneMumford (X.obj n))).obj V).obj.obj (op W))) :
    ((inducedEtaleR_equiv_degreePullback a n H V).symm x).hom.app (op W) q =
      H.obj.map ((sectionPairPresheafIsoPullbackYoneda a n V).hom.app (op W) q).op x := by
  rfl

/-- Pullback of global functions agrees with the section-pair chart map. -/
theorem sectionPair_globalFunctionsMap_comp
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (X.obj n)).toSchPseudofunctor)
    (q : (sectionPairPresheaf (X := ofAlgSpace (Y.obj n)) (X' := ofAlgSpace (X.obj n))
      (SpaceMap (a.app n)) V (algebraicSpace_isDeligneMumford (Y.obj n))
      (algebraicSpace_isDeligneMumford (X.obj n))).obj (op W))
    (s : globalFunctions V.V.obj) :
    globalFunctionsMap
      (((sectionPairPresheafIsoPullbackYoneda a n V).hom.app (op W) q).φ.hom ≫
        ((degreePullbackSquareIso a n).inv.app V).hom.left.hom)
      (globalFunctionsMap (pullback.snd (a.app n).hom
        (((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V).obj.hom).hom) s) =
      globalFunctionsMap q.1.hom s := by
  have hpair := sectionPairPresheafIsoPullbackYoneda_hom_app_snd a n V W q
  have hcomp :
      ((sectionPairPresheafIsoPullbackYoneda a n V).hom.app (op W) q).φ ≫
        ((degreePullbackSquareIso a n).inv.app V).hom.left ≫
        ObjectProperty.homMk (pullback.snd (a.app n).hom
          (((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V).obj.hom).hom) = q.1 := by
    rw [degreePullbackSquareIso_inv_left]
    exact hpair
  have hhom := congrArg InducedCategory.Hom.hom hcomp
  have h := globalFunctionsMap_comp_apply
    (((sectionPairPresheafIsoPullbackYoneda a n V).hom.app (op W) q).φ.hom ≫
      ((degreePullbackSquareIso a n).inv.app V).hom.left.hom)
    (pullback.snd (a.app n).hom
      (((SimplicialSpaceEtaleSite.degreeInclusion Y n).obj V).obj.hom).hom) s
  exact h.trans (congrArg (fun k => globalFunctionsMap k s) hhom)

end HodgeAtoms.Stack
