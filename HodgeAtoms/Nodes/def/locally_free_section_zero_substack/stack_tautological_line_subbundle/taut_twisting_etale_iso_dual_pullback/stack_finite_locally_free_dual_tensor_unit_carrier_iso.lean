module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a rank-one Cartesian finite locally free module `N` on a stack `Z`, the carrier of
`N^∨ ⊗ N` is isomorphic to the carrier of the trivial rank-one module `𝒪_Z` on the big fppf site. -/
theorem stackFiniteLocallyFree_dual_tensor_unit_carrierIso
    {Z : StackInGroupoids.{u}} (N : StackFiniteLocallyFreeModule Z)
    (hN : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (t : y.base), (N.pullback y).rank t = 1) :
    Nonempty ((stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_dual N) N).carrier ≅
      (stackFiniteLocallyFree_unit Z).carrier) := by
  let M₀ := stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_dual N) N
  let M₁ := stackFiniteLocallyFree_unit Z
  let flfIso {T : Scheme.{u}} (E : FiniteLocallyFreeSheaf T) (hE : ∀ t, E.rank t = 1) :
      E.dual ⊗ E ≅ (InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T) := by
    haveI : TauCeti.SheafOfModules.IsInvertible
        (R := TauCeti.SheafOfModules.ringCatSheaf T.sheaf) E.obj :=
      (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one E).2 hE
    have hε : (ε_ (FiniteLocallyFreeSheaf.dual E) E).hom =
        (ihom.ev E.obj).app (𝟙_ T.Modules) :=
      FiniteLocallyFreeSheaf.evaluation_leftDual_hom E
    haveI : IsIso (ε_ (FiniteLocallyFreeSheaf.dual E) E).hom := by
      rw [hε]
      exact SheafOfModules.isIso_evaluation_dual_of_isInvertible (R := T.sheaf) E.obj
    haveI : IsIso (ε_ (FiniteLocallyFreeSheaf.dual E) E) :=
      (ObjectProperty.isIso_hom_iff (ε_ (FiniteLocallyFreeSheaf.dual E) E)).1 inferInstance
    exact β_ (FiniteLocallyFreeSheaf.dual E) E ≪≫
      asIso (ε_ (FiniteLocallyFreeSheaf.dual E) E) ≪≫
      ObjectProperty.isoMk _ (InvertibleSheaf.trivialObjIsoUnit T).symm
  have hflf_hom : ∀ {T : Scheme.{u}} (E : FiniteLocallyFreeSheaf T) (hE : ∀ t, E.rank t = 1),
      (flfIso E hE).hom.hom =
        (β_ E.dual.obj E.obj).hom ≫ (ihom.ev E.obj).app (𝟙_ T.Modules) ≫
          (InvertibleSheaf.trivialObjIsoUnit T).inv := by
    intro T E hE
    dsimp only [flfIso]
    simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, asIso_hom,
      ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, Iso.symm_hom]
    rw [show (ε_ E.dual E).hom = (ihom.ev E.obj).app (𝟙_ T.Modules) from
      FiniteLocallyFreeSheaf.evaluation_leftDual_hom E]
    rfl
  let φ : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, M₀.pullback y ≅ M₁.pullback y :=
    fun y => flfIso (N.pullback y) (hN y)
  let pbTensor : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj ((N.pullback y).dual ⊗ N.pullback y) ≅
        (FiniteLocallyFreeSheaf.pullback f.base).obj (N.pullback y).dual ⊗
          (FiniteLocallyFreeSheaf.pullback f.base).obj (N.pullback y) :=
    fun {y' y} f =>
      letI : (N.pullback y).dual.obj.IsQuasicoherent :=
        letI : (N.pullback y).dual.obj.IsLocallyFree := (N.pullback y).dual.property.1
        inferInstance
      ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree y'.base)
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            ((N.pullback y).dual ⊗ N.pullback y)) ≪≫
          (Scheme.Modules.pullback f.base).mapIso (Functor.Monoidal.μIso
            (Scheme.Modules.isFiniteLocallyFree y.base).ι
            (N.pullback y).dual (N.pullback y)).symm ≪≫
          asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f.base)
            (N.pullback y).dual.obj (N.pullback y).obj) ≪≫
          MonoidalCategory.tensorIso
            (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (N.pullback y).dual).symm)
            (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (N.pullback y)).symm) ≪≫
          Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree y'.base).ι
            ((FiniteLocallyFreeSheaf.pullback f.base).obj (N.pullback y).dual)
            ((FiniteLocallyFreeSheaf.pullback f.base).obj (N.pullback y)))
  have htrans₀ : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      stackFiniteLocallyFree_trans M₀ f =
        pbTensor f ≪≫
          MonoidalCategory.tensorIso
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_dual N) f)
            (stackFiniteLocallyFree_trans N f) :=
    fun f => stackFiniteLocallyFree_trans_ofTrans _ _
      (stackFiniteLocallyFree_tensor_coherence (stackFiniteLocallyFree_dual N) N).1
      (fun a b => (stackFiniteLocallyFree_tensor_coherence (stackFiniteLocallyFree_dual N) N).2 a b) f
  have htrans₁ : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      stackFiniteLocallyFree_trans M₁ f = finiteLocallyFree_trivialPullbackIso f.base :=
    fun f => stackFiniteLocallyFree_trans_ofTrans _ _
      (fun y => finiteLocallyFree_trivialPullbackIso_id y.base)
      (fun a b => finiteLocallyFree_trivialPullbackIso_comp a.base b.base) f
  have hBaseChange : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (α : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback α.base).mapIso (φ y) ≪≫
          stackFiniteLocallyFree_trans M₁ α =
        stackFiniteLocallyFree_trans M₀ α ≪≫ φ y' := by
    intro y' y α
    let f := α.base
    let E := N.pullback y
    let E' := N.pullback y'
    let t := stackFiniteLocallyFree_trans N α
    let F := Scheme.Modules.pullback f
    have htransDual : stackFiniteLocallyFree_trans (stackFiniteLocallyFree_dual N) α =
        FiniteLocallyFreeSheaf.pullbackDualIso f E ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso t.op).symm :=
      stackFiniteLocallyFree_trans_ofTrans _ _
        (stackFiniteLocallyFree_dual_trans_id N)
        (fun a b => stackFiniteLocallyFree_dual_trans_comp N a b) α
    have hpbTensor_hom :
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f (E.dual ⊗ E)).symm ≫
            (pbTensor α).hom.hom =
          Functor.OplaxMonoidal.δ F E.dual.obj E.obj ≫
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E.dual).symm ⊗ₘ
              eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E).symm) := by
      have hpb : (pbTensor α).hom.hom =
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f (E.dual ⊗ E)) ≫
            F.map (Functor.OplaxMonoidal.δ (Scheme.Modules.isFiniteLocallyFree y.base).ι E.dual E) ≫
            Functor.OplaxMonoidal.δ F E.dual.obj E.obj ≫
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E.dual).symm ⊗ₘ
              eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E).symm) ≫
            Functor.LaxMonoidal.μ (Scheme.Modules.isFiniteLocallyFree y'.base).ι
              ((FiniteLocallyFreeSheaf.pullback f).obj E.dual)
              ((FiniteLocallyFreeSheaf.pullback f).obj E) := rfl
      rw [hpb, ObjectProperty.ι_δ, ObjectProperty.ι_μ]
      erw [F.map_id, Category.id_comp, Category.comp_id]
      rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    apply Iso.ext
    apply ObjectProperty.hom_ext
    rw [htrans₁ α, htrans₀ α, htransDual]
    apply (cancel_mono (InvertibleSheaf.trivialObjIsoUnit y'.base).hom).mp
    apply (cancel_epi (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f (E.dual ⊗ E)).symm)).mp
    have hLHS :
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f (E.dual ⊗ E)).symm ≫
          (((FiniteLocallyFreeSheaf.pullback f).mapIso (flfIso E (hN y)) ≪≫
            finiteLocallyFree_trivialPullbackIso f).hom.hom) ≫
          (InvertibleSheaf.trivialObjIsoUnit y'.base).hom =
        F.map (β_ E.dual.obj E.obj).hom ≫
          F.map ((ihom.ev E.obj).app (𝟙_ y.base.Modules)) ≫
          (Scheme.Modules.pullbackObjUnitIso f).hom := by
      have htriv :
          (finiteLocallyFree_trivialPullbackIso f).hom.hom =
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f _) ≫
              F.map (InvertibleSheaf.trivialObjIsoUnit y.base).hom ≫
              (Scheme.Modules.pullbackObjUnitIso f).hom ≫
              (InvertibleSheaf.trivialObjIsoUnit y'.base).inv := by
        simp only [finiteLocallyFree_trivialPullbackIso, ObjectProperty.isoMk_hom,
          ObjectProperty.homMk_hom, Iso.trans_hom, eqToIso.hom,
          InvertibleSheaf.pullbackTrivialObjIso_def, Functor.mapIso_hom, Iso.symm_hom]
        rfl
      have hstep1 :
          (((FiniteLocallyFreeSheaf.pullback f).mapIso (flfIso E (hN y)) ≪≫
              finiteLocallyFree_trivialPullbackIso f).hom.hom) =
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f (E.dual ⊗ E)) ≫
              F.map (flfIso E (hN y)).hom.hom ≫
              eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f _).symm ≫
              (finiteLocallyFree_trivialPullbackIso f).hom.hom := by
        simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, Functor.mapIso_hom,
          FiniteLocallyFreeSheaf.pullback_map_hom, Category.assoc]
        rfl
      rw [hstep1, htriv, hflf_hom E (hN y)]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        Iso.inv_hom_id, Category.comp_id, F.map_comp]
      rw [← F.map_comp_assoc (InvertibleSheaf.trivialObjIsoUnit y.base).inv
        (InvertibleSheaf.trivialObjIsoUnit y.base).hom, Iso.inv_hom_id, F.map_id, Category.id_comp]
    let u_hom : F.obj E.obj ⟶ E'.obj :=
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E).symm ≫ t.hom.hom
    let u_inv : E'.obj ⟶ F.obj E.obj :=
      t.inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E)
    have hu_hom_inv : u_hom ≫ u_inv = 𝟙 (F.obj E.obj) := by
      dsimp only [u_hom, u_inv]
      rw [Category.assoc, ← Category.assoc t.hom.hom t.inv.hom,
        show t.hom.hom ≫ t.inv.hom = 𝟙 _ from congrArg (fun η => η.hom) t.hom_inv_id,
        Category.id_comp, eqToHom_trans, eqToHom_refl]
    have hpre : ((FiniteLocallyFreeSheaf.dualFunctor.mapIso t.op).symm).hom.hom =
        (MonoidalClosed.pre t.inv.hom).app (𝟙_ y'.base.Modules) := rfl
    have hdual_part :
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E.dual).symm ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso f E).hom.hom ≫
          (MonoidalClosed.pre t.inv.hom).app (𝟙_ y'.base.Modules) =
        (F.ihomComparison E.obj).app (𝟙_ y.base.Modules) ≫
          (ihom (F.obj E.obj)).map (Scheme.Modules.pullbackObjUnitIso f).hom ≫
          (MonoidalClosed.pre u_inv).app (𝟙_ y'.base.Modules) := by
      rw [FiniteLocallyFreeSheaf.pullbackDualIso_hom_hom]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      congr 2
      rw [← MonoidalClosed.pre_eqToHom_app (FiniteLocallyFreeSheaf.pullback_obj_obj f E),
        ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    have hδβ :
        Functor.OplaxMonoidal.δ F E.dual.obj E.obj ≫ (β_ (F.obj E.dual.obj) (F.obj E.obj)).hom =
          F.map (β_ E.dual.obj E.obj).hom ≫ Functor.OplaxMonoidal.δ F E.obj E.dual.obj := by
      rw [Functor.map_braiding, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ,
        Category.comp_id]
    have hRHS :
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f (E.dual ⊗ E)).symm ≫
          (((pbTensor α ≪≫
            MonoidalCategory.tensorIso
              (FiniteLocallyFreeSheaf.pullbackDualIso f E ≪≫
                (FiniteLocallyFreeSheaf.dualFunctor.mapIso t.op).symm) t) ≪≫
            flfIso E' (hN y')).hom.hom) ≫
          (InvertibleSheaf.trivialObjIsoUnit y'.base).hom =
        F.map (β_ E.dual.obj E.obj).hom ≫
          F.map ((ihom.ev E.obj).app (𝟙_ y.base.Modules)) ≫
          (Scheme.Modules.pullbackObjUnitIso f).hom := by
      have hstep :
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f (E.dual ⊗ E)).symm ≫
            (((pbTensor α ≪≫
              MonoidalCategory.tensorIso
                (FiniteLocallyFreeSheaf.pullbackDualIso f E ≪≫
                  (FiniteLocallyFreeSheaf.dualFunctor.mapIso t.op).symm) t) ≪≫
              flfIso E' (hN y')).hom.hom) ≫
            (InvertibleSheaf.trivialObjIsoUnit y'.base).hom =
          Functor.OplaxMonoidal.δ F E.dual.obj E.obj ≫
            ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E.dual).symm ⊗ₘ
                eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E).symm) ≫
              (((FiniteLocallyFreeSheaf.pullbackDualIso f E).hom.hom ≫
                  (MonoidalClosed.pre t.inv.hom).app (𝟙_ y'.base.Modules)) ⊗ₘ t.hom.hom)) ≫
            (β_ E'.dual.obj E'.obj).hom ≫ (ihom.ev E'.obj).app (𝟙_ y'.base.Modules) := by
        change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f (E.dual ⊗ E)).symm ≫
            (((pbTensor α).hom.hom ≫
              (((FiniteLocallyFreeSheaf.pullbackDualIso f E).hom.hom ≫
                  (MonoidalClosed.pre t.inv.hom).app (𝟙_ y'.base.Modules)) ⊗ₘ t.hom.hom)) ≫
              (flfIso E' (hN y')).hom.hom) ≫
            (InvertibleSheaf.trivialObjIsoUnit y'.base).hom = _
        rw [hflf_hom E' (hN y')]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [← Category.assoc (eqToHom _), hpbTensor_hom]
        simp only [Category.assoc]
      rw [hstep, MonoidalCategory.tensorHom_comp_tensorHom, hdual_part]
      change Functor.OplaxMonoidal.δ F E.dual.obj E.obj ≫
          (((F.ihomComparison E.obj).app (𝟙_ y.base.Modules) ≫
              (ihom (F.obj E.obj)).map (Scheme.Modules.pullbackObjUnitIso f).hom ≫
              (MonoidalClosed.pre u_inv).app (𝟙_ y'.base.Modules)) ⊗ₘ u_hom) ≫
          (β_ E'.dual.obj E'.obj).hom ≫ (ihom.ev E'.obj).app (𝟙_ y'.base.Modules) = _
      rw [BraidedCategory.braiding_naturality_assoc, ← Category.assoc (Functor.OplaxMonoidal.δ _ _ _),
        hδβ, Category.assoc]
      congr 1
      rw [MonoidalCategory.tensorHom_def', Category.assoc,
        MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, Category.assoc,
        MonoidalCategory.whisker_exchange_assoc,
        MonoidalClosed.id_tensor_pre_app_comp_ev,
        ← MonoidalCategory.comp_whiskerRight_assoc, hu_hom_inv,
        MonoidalCategory.id_whiskerRight, Category.id_comp,
        ihom.ev_naturality, Functor.ihomComparison_ev_assoc,
        Functor.Monoidal.δ_μ_assoc]
    exact hLHS.trans hRHS.symm
  have hφm : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M₀.pullback y)).symm ≫
            (stackFiniteLocallyFree_trans M₀ f).hom.hom).app ⊤) ≫
          ((φ y').hom.hom.app ⊤) =
        (((Scheme.Modules.pullback f.base).map (φ y).hom.hom).app ⊤) ≫
          ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M₁.pullback y)).symm ≫
              (stackFiniteLocallyFree_trans M₁ f).hom.hom).app ⊤) := by
    intro y' y f
    have h1 := congrArg (fun η => η.hom.hom) (hBaseChange f)
    simp only [Iso.trans_hom, Functor.mapIso_hom, ObjectProperty.FullSubcategory.comp_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom] at h1
    have h2 := congrArg (fun η =>
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M₀.pullback y)).symm ≫ η).app ⊤) h1
    simp only [Scheme.Modules.Hom.comp_app, Category.assoc] at h2 ⊢
    have hcancel : (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            (M₀.pullback y)).symm).app ⊤ ≫
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            (M₀.pullback y))).app ⊤ = 𝟙 _ :=
      congrArg (fun η => η.app ⊤)
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M₀.pullback y))).inv_hom_id
    rw [← Category.assoc, hcancel, Category.id_comp] at h2
    exact h2.symm
  let φm : ∀ X : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ,
      M₀.carrier.val.obj X ≅ M₁.carrier.val.obj X :=
    fun X =>
      { hom := (φ X.unop).hom.hom.val.app (op ⊤)
        inv := (φ X.unop).inv.hom.val.app (op ⊤)
        hom_inv_id := congrArg
          (fun η : ((N.pullback X.unop).dual ⊗ N.pullback X.unop) ⟶
              ((N.pullback X.unop).dual ⊗ N.pullback X.unop) =>
            η.hom.val.app (op ⊤))
          (φ X.unop).hom_inv_id
        inv_hom_id := congrArg
          (fun η : (InvertibleSheaf.toFiniteLocallyFree X.unop.base).obj
                (InvertibleSheaf.trivial X.unop.base) ⟶
              (InvertibleSheaf.toFiniteLocallyFree X.unop.base).obj
                (InvertibleSheaf.trivial X.unop.base) =>
            η.hom.val.app (op ⊤))
          (φ X.unop).inv_hom_id }
  have hpres : M₀.carrier.val ≅ M₁.carrier.val :=
    PresheafOfModules.isoMk φm (by
      intro X Y α
      apply ModuleCat.hom_ext
      ext s
      let t : Γ((Scheme.Modules.pullback α.unop.base).obj
          ((N.pullback X.unop).dual ⊗ N.pullback X.unop).obj, ⊤) :=
        α.unop.base.pullbackSections ((N.pullback X.unop).dual ⊗ N.pullback X.unop).obj ⊤ s
      have hnatsec := Scheme.Hom.pullbackSections_naturality α.unop.base
        ((N.pullback X.unop).dual ⊗ N.pullback X.unop).obj ⊤ (φ X.unop).hom.hom s
      have key1 := congrArg (fun μ => μ t) (hφm α.unop)
      have key2 := congrArg (fun w =>
        ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj α.unop.base
            ((InvertibleSheaf.toFiniteLocallyFree X.unop.base).obj
              (InvertibleSheaf.trivial X.unop.base))).symm ≫
          (stackFiniteLocallyFree_trans M₁ α.unop).hom.hom).app ⊤) w) hnatsec
      change ((φ Y.unop).hom.hom.app ⊤)
          (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj α.unop.base
              ((N.pullback X.unop).dual ⊗ N.pullback X.unop)).symm ≫
            (pbTensor α.unop ≪≫ MonoidalCategory.tensorIso
              (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_dual N) α.unop)
              (stackFiniteLocallyFree_trans N α.unop)).hom.hom).app ⊤) t) =
        ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj α.unop.base
              ((InvertibleSheaf.toFiniteLocallyFree X.unop.base).obj
                (InvertibleSheaf.trivial X.unop.base))).symm ≫
            (finiteLocallyFree_trivialPullbackIso α.unop.base).hom.hom).app ⊤)
          (α.unop.base.pullbackSections _ ⊤ ((φ X.unop).hom.hom.app ⊤ s))
      rw [← htrans₀ α.unop, ← htrans₁ α.unop]
      exact key1.trans key2)
  exact ⟨{ hom := ⟨hpres.hom⟩
           inv := ⟨hpres.inv⟩
           hom_inv_id := SheafOfModules.hom_ext hpres.hom_inv_id
           inv_hom_id := SheafOfModules.hom_ext hpres.inv_hom_id }⟩

end HodgeAtoms.Stack
