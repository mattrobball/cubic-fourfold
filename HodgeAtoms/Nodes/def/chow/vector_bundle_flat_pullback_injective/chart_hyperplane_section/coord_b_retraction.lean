module

public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.scheme_retraction
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.taut_retraction
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.section_pullback
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.section_iso_compat
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.coord_b_section

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- At a test-scheme point `y` of `P = P_X(E ⊕ 𝒪_X)` where the coordinate `a_y` vanishes, the
coordinate `b_y : L_y ⟶ q^*E_y` induces a local retraction of the pulled-back section
`sectionOfFLFHom b_y` around every point `p ∈ y.base`. -/
theorem projectiveCompletion_coordB_local_retraction
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (hX : IsDeligneMumford X.X)
    {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)
    (y : (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor.CoGrothendieck)
    (ha_zero : projectiveCompletionCoordAAtPoint X hX E hE y = 0)
    (p : y.base) :
    let P := (projectiveCompletionProjPair X hX E hE).1
    let q := (projectiveCompletionProjPair X hX E hE).2
    let taut := projectiveCompletionTaut X hX E hE
    let qMap := Pseudofunctor.CoGrothendieck.map q.left
    let b_y : (taut.line.pullback y).obj ⟶
        ((stackFiniteLocallyFree_pullback q.left E).pullback y).obj :=
      tautologicalInclAtPoint X hX (projectiveCompletionBundle X E)
          (stackFiniteLocallyFree_biprod_unit_rank E hE) y ≫
        (biprod.fst :
          (projectiveCompletionBundle X E).pullback (qMap.obj y) ⟶
            E.pullback (qMap.obj y)).hom
    ∃ (W : TopologicalSpace.OpenNhds p)
      (ρ_W : (Scheme.Modules.pullback (Scheme.Opens.ι (W.val : y.base.Opens))).obj
        ((stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q.left E)
          taut.twisting).pullback y).obj ⟶
        𝟙_ (Scheme.Opens.toScheme (W.val : y.base.Opens)).Modules),
      (Scheme.Modules.pullbackObjUnitIso (Scheme.Opens.ι (W.val : y.base.Opens))).inv ≫
        (Scheme.Modules.pullback (Scheme.Opens.ι (W.val : y.base.Opens))).map
          (sectionOfFLFHom b_y) ≫ ρ_W = 𝟙 _ := by
  intro P q taut qMap b_y
  obtain ⟨W, ⟨eL⟩, ret, hret⟩ :=
    projectiveCompletion_tautIncl_local_retraction X hX r E hE y p
  let ιW : (Scheme.Opens.toScheme (W.val : y.base.Opens)) ⟶ y.base :=
    Scheme.Opens.ι (W.val : y.base.Opens)
  let r_b : (Scheme.Modules.pullback ιW).obj (E.pullback (qMap.obj y)).obj ⟶
      (Scheme.Modules.pullback ιW).obj (taut.line.pullback y).obj :=
    (Scheme.Modules.pullback ιW).map
      (biprod.inl : E.pullback (qMap.obj y) ⟶
        (projectiveCompletionBundle X E).pullback (qMap.obj y)).hom ≫ ret
  have hr_b : (Scheme.Modules.pullback ιW).map b_y ≫ r_b = 𝟙 _ := by
    let incl := tautologicalInclAtPoint X hX (projectiveCompletionBundle X E)
      (stackFiniteLocallyFree_biprod_unit_rank E hE) y
    have hcomp_eq : b_y ≫ (biprod.inl : E.pullback (qMap.obj y) ⟶
          (projectiveCompletionBundle X E).pullback (qMap.obj y)).hom = incl := by
      let inclF : taut.line.pullback y ⟶
          (projectiveCompletionBundle X E).pullback (qMap.obj y) :=
        ObjectProperty.homMk incl
      have key : ∀ {C : Type (u + 1)} [Category.{u} C] [Preadditive C]
          {T A B : C} [HasBinaryBiproduct A B] (f : T ⟶ A ⊞ B),
          f ≫ biprod.snd = 0 → (f ≫ biprod.fst) ≫ biprod.inl = f := by
        intro C _ _ T A B _ f hf
        have h := congrArg (f ≫ ·) (biprod.total (X := A) (Y := B))
        rw [Preadditive.comp_add, Category.comp_id, ← Category.assoc, ← Category.assoc,
          hf, zero_comp, add_zero] at h
        exact h
      exact congrArg (fun φ => φ.hom)
        (key (A := E.pullback (qMap.obj y))
          (B := (stackFiniteLocallyFree_unit X.X).pullback (qMap.obj y))
          inclF (ObjectProperty.hom_ext _ ha_zero))
    have hpb_comp :
        (Scheme.Modules.pullback ιW).map b_y ≫
          (Scheme.Modules.pullback ιW).map
            (biprod.inl : E.pullback (qMap.obj y) ⟶
              (projectiveCompletionBundle X E).pullback (qMap.obj y)).hom =
        (Scheme.Modules.pullback ιW).map incl :=
      ((Scheme.Modules.pullback ιW).map_comp b_y _).symm.trans
        (congrArg (Scheme.Modules.pullback ιW).map hcomp_eq)
    exact (Category.assoc _ _ ret).symm.trans ((congrArg (· ≫ ret) hpb_comp).trans hret)
  let eL' : ((FiniteLocallyFreeSheaf.pullback ιW).obj (taut.line.pullback y)).obj ≅
      𝟙_ (Scheme.Opens.toScheme (W.val : y.base.Opens)).Modules :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ιW (taut.line.pullback y)) ≪≫ eL
  let eM := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ιW
    (E.pullback (qMap.obj y))).symm
  let eL_obj := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ιW
    (taut.line.pullback y)).symm
  let bW := eL_obj.inv ≫ (Scheme.Modules.pullback ιW).map b_y ≫ eM.hom
  let rW := eM.inv ≫ r_b ≫ eL_obj.hom
  have hbW_rW : bW ≫ rW = 𝟙 _ := by
    have h1 := Category.assoc eL_obj.inv ((Scheme.Modules.pullback ιW).map b_y ≫ eM.hom)
      (eM.inv ≫ r_b ≫ eL_obj.hom)
    have h2 := Category.assoc ((Scheme.Modules.pullback ιW).map b_y) eM.hom
      (eM.inv ≫ r_b ≫ eL_obj.hom)
    have hmid : eM.hom ≫ eM.inv ≫ r_b ≫ eL_obj.hom = r_b ≫ eL_obj.hom :=
      (Category.assoc eM.hom eM.inv (r_b ≫ eL_obj.hom)).symm.trans
        ((congrArg (· ≫ (r_b ≫ eL_obj.hom)) eM.hom_inv_id).trans (Category.id_comp _))
    refine h1.trans ((congrArg (eL_obj.inv ≫ ·) (h2.trans ?_)).trans eL_obj.inv_hom_id)
    refine (congrArg ((Scheme.Modules.pullback ιW).map b_y ≫ ·) hmid).trans ?_
    refine (Category.assoc _ r_b eL_obj.hom).symm.trans ?_
    exact (congrArg (· ≫ eL_obj.hom) hr_b).trans (Category.id_comp eL_obj.hom)
  obtain ⟨ρ₀, hρ₀⟩ := sectionOfFLFHom_exists_retraction eL' hbW_rW
  let FM := (FiniteLocallyFreeSheaf.pullback ιW).obj
    ((stackFiniteLocallyFree_pullback q.left E).pullback y)
  let FL := (FiniteLocallyFreeSheaf.pullback ιW).obj (taut.line.pullback y)
  let eD : (Scheme.Modules.pullback ιW).obj (taut.line.pullback y).dual.obj ≅ FL.dual.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ιW (taut.line.pullback y).dual).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree (Scheme.Opens.toScheme (W.val : y.base.Opens))).ι.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso ιW (taut.line.pullback y))
  have : ((stackFiniteLocallyFree_pullback q.left E).pullback y).obj.IsLocallyFree :=
    ((stackFiniteLocallyFree_pullback q.left E).pullback y).property.1
  have : ((stackFiniteLocallyFree_pullback q.left E).pullback y).obj.IsQuasicoherent :=
    inferInstance
  have hδ : IsIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ιW)
      ((stackFiniteLocallyFree_pullback q.left E).pullback y).obj
      (taut.line.pullback y).dual.obj) :=
    inferInstance
  let cmp : (Scheme.Modules.pullback ιW).obj
      ((stackFiniteLocallyFree_pullback q.left E).pullback y ⊗ (taut.line.pullback y).dual).obj ≅
      (FM ⊗ FL.dual).obj :=
    (Scheme.Modules.pullback ιW).mapIso
        (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree y.base).ι
          ((stackFiniteLocallyFree_pullback q.left E).pullback y)
          (taut.line.pullback y).dual).symm ≪≫
      asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ιW)
        ((stackFiniteLocallyFree_pullback q.left E).pullback y).obj
        (taut.line.pullback y).dual.obj) ≪≫
      MonoidalCategory.tensorIso eM eD ≪≫
      Functor.Monoidal.μIso
        (Scheme.Modules.isFiniteLocallyFree (Scheme.Opens.toScheme (W.val : y.base.Opens))).ι
        FM FL.dual
  refine ⟨W, cmp.hom ≫ ρ₀, ?_⟩
  have hpb := sectionOfFLFHom_pullback ιW b_y
  have hassoc1 := (Category.assoc (Scheme.Modules.pullbackObjUnitIso ιW).inv
    ((Scheme.Modules.pullback ιW).map (sectionOfFLFHom b_y)) (cmp.hom ≫ ρ₀)).symm
  have hassoc2 := (Category.assoc ((Scheme.Modules.pullback ιW).map (sectionOfFLFHom b_y))
    cmp.hom ρ₀).symm
  have hassoc3 := Category.assoc (Scheme.Modules.pullbackObjUnitIso ιW).inv
    ((Scheme.Modules.pullback ιW).map (sectionOfFLFHom b_y) ≫ cmp.hom) ρ₀
  have h1 : (Scheme.Modules.pullbackObjUnitIso ιW).inv ≫
        (Scheme.Modules.pullback ιW).map (sectionOfFLFHom b_y) ≫ cmp.hom ≫ ρ₀ =
      ((Scheme.Modules.pullbackObjUnitIso ιW).inv ≫
        (Scheme.Modules.pullback ιW).map (sectionOfFLFHom b_y) ≫ cmp.hom) ≫ ρ₀ :=
    hassoc1.trans ((congrArg ((Scheme.Modules.pullbackObjUnitIso ιW).inv ≫ ·) hassoc2).trans
      hassoc3.symm)
  exact h1.trans ((congrArg (· ≫ ρ₀) hpb).trans hρ₀)

end HodgeAtoms.Stack
