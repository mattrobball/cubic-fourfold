module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_native_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_native_comparison.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_module_lift_pullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.zariski_base_change_top_sections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.module_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import StacksFrontier.CategoryTheory.Adjunction.MateSheafSections
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeTrivialisationSections

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

open CategoryTheory.Sheaf

universe w

/-- Transposing the comparison of the lifted maps intertwines the model isomorphisms. -/
private theorem nativeTestModule_adjoint
    {C D E B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} E] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {H : GrothendieckTopology E} {I : GrothendieckTopology B}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf H CommRingCat.{w}} {W : Sheaf I CommRingCat.{w}}
    (z : RingedToposMorphism R S) (q : RingedToposMorphism S W)
    (p : RingedToposMorphism R T)
    {L : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S)}
    {L' : SheafOfModules.{w} (ringCatSheaf T) ⥤ SheafOfModules.{w} (ringCatSheaf W)}
    (az : L ⊣ moduleDirectImage z)
    (α : moduleDirectImage p ⋙ L ⟶ L' ⋙ moduleDirectImage q)
    (M : SheafOfModules.{w} (ringCatSheaf T)) (N : SheafOfModules.{w} (ringCatSheaf W))
    (c : L'.obj M ⟶ N)
    {A : SheafOfModules.{w} (ringCatSheaf R)} {B' : SheafOfModules.{w} (ringCatSheaf S)}
    {A' : SheafOfModules.{w} (ringCatSheaf S)}
    (i : L.obj A ≅ A') (j : A ≅ (moduleDirectImage p).obj M)
    (k : B' ≅ (moduleDirectImage q).obj N)
    (f : A' ⟶ B')
    (hf : f = i.inv ≫ L.map j.hom ≫ α.app M ≫ (moduleDirectImage q).map c ≫ k.inv) :
    az.homEquiv A B' (i.hom ≫ f) ≫ (moduleDirectImage z).map k.hom =
      j.hom ≫ az.homEquiv ((moduleDirectImage p).obj M) ((moduleDirectImage q).obj N)
        (α.app M ≫ (moduleDirectImage q).map c) := by
  let d := α.app M ≫ (moduleDirectImage q).map c
  have he : (i.hom ≫ f) ≫ k.hom = L.map j.hom ≫ d := by
    rw [hf]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
    rfl
  exact (az.homEquiv_naturality_right (i.hom ≫ f) k.hom).symm.trans
    ((congrArg (az.homEquiv _ _) he).trans (az.homEquiv_naturality_left j.hom d))

/-- Evaluate the mate on sections after changing the modules by a commutative
square, using geometric direct images for the two maps of underlying sheaves. -/
private theorem nativeTestModule_sectionSquare
    {C D E B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} E] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {H : GrothendieckTopology E} {I : GrothendieckTopology B}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf H CommRingCat.{w}} {W : Sheaf I CommRingCat.{w}}
    (z : RingedToposMorphism R S) (q : RingedToposMorphism S W)
    (p : RingedToposMorphism R T) (e : RingedToposMorphism T W)
    (sq : RingedToposMorphism.Iso (z.comp q) (p.comp e))
    {L : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S)}
    {L' : SheafOfModules.{w} (ringCatSheaf T) ⥤ SheafOfModules.{w} (ringCatSheaf W)}
    (az : L ⊣ moduleDirectImage z) (ae : L' ⊣ moduleDirectImage e)
    (α : moduleDirectImage p ⋙ L ⟶ L' ⋙ moduleDirectImage q)
    (h : mateEquiv ae az (TwoSquare.mk _ _ _ _ α) =
      (moduleDirectImageCompIso p e).hom ≫ (moduleDirectImageTwoIso sq).hom ≫
        (moduleDirectImageCompIso z q).inv)
    (M : SheafOfModules.{w} (ringCatSheaf T)) (N : SheafOfModules.{w} (ringCatSheaf W))
    (c : L'.obj M ⟶ N)
    {A : SheafOfModules.{w} (ringCatSheaf R)} {B' : SheafOfModules.{w} (ringCatSheaf S)}
    {A' : SheafOfModules.{w} (ringCatSheaf S)}
    (i : L.obj A ≅ A') (j : A ≅ (moduleDirectImage p).obj M)
    (k : B' ≅ (moduleDirectImage q).obj N)
    (f : A' ⟶ B')
    (hf : f = i.inv ≫ L.map j.hom ≫ α.app M ≫ (moduleDirectImage q).map c ≫ k.inv)
    (U : Cᵒᵖ) (s : A.val.obj U) :
    let F := (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{w})).obj N
    let G := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    let D' := SheafOfModules.toSheaf (ringCatSheaf T) ⋙ sheafCompose H (forget AddCommGrpCat.{w})
    let v := az.homEquiv A B' (i.hom ≫ f)
    let uE := ae.homEquiv M N c
    (sq.toGeometricIso.beta.hom.app F).hom.app U
        ((z.geometric.R.map (G.map k.hom)).hom.app U (v.val.app U s)) =
      (p.geometric.R.map (D'.map uE)).hom.app U (j.hom.val.app U s) := by
  intro F G D' v uE
  have hv := nativeTestModule_adjoint z q p az α M N c i j k f hf
  have h₁ := Stacks.CategoryTheory.SheafOfModules.comp_val_app_eq hv U s
  have h₂ := moduleDirectImage_map_app z k.hom U (v.val.app U s)
  have h₃ := zariskiBaseChange_mateSections z q p e sq az ae α h M N c U (j.hom.val.app U s)
  have h₄ := moduleDirectImage_map_app p uE U (j.hom.val.app U s)
  exact (congrArg (fun y => (sq.toGeometricIso.beta.hom.app F).hom.app U y)
    (h₂.symm.trans h₁)).trans (h₃.trans h₄)

attribute [local irreducible] Sheaf.modulePullback Sheaf.modulePullbackDirectImageAdjunction
  CategoryTheory.Functor.sheafPullback

set_option cleanup.letToHave false in
/-- Evaluating a geometric comparison between two maps of underlying sheaves
amounts to evaluating the étale map at a section pair. -/
private theorem nativeTestModule_evalMaps {S T : Scheme.{u}} (g : S ⟶ T) :
    let V := fun T : Scheme.{u} => op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : T.Opens))
    let K := fun T : Scheme.{u} =>
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        chart.v chart.isEtale).obj ⊤
    let z := zariskiLiftedRingedToposMorphism.{u,u+1} g
    let e := inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
    let p := etaleZariskiRingedToposMorphism T
    let q := etaleZariskiRingedToposMorphism S
    let P := sectionPairFunctor (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
    ∃ (sq : RingedToposMorphism.Iso (z.comp q) (p.comp e))
      (t : (P.obj (K T)).obj.obj (op (K S))),
      ∀ (M : SheafOfModules.{u+1} (ringCatSheaf
          (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
        (N : SheafOfModules.{u+1} (ringCatSheaf
          (structureSheafCommRing (schemeStack S).toSchPseudofunctor)))
        (B : SheafOfModules.{u+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} S).1))
        (k : B ⟶ (moduleDirectImage q).obj N) (d : M ⟶ (moduleDirectImage e).obj N)
        (s : M.val.obj (op (K T))) (y : B.val.obj (V S)),
        let F := (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u+1})).obj N
        let G := SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} S).1) ⋙
          sheafCompose _ (forget AddCommGrpCat.{u+1})
        let D' := SheafOfModules.toSheaf (ringCatSheaf
          (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) ⋙
          sheafCompose _ (forget AddCommGrpCat.{u+1})
        (sq.toGeometricIso.beta.hom.app F).hom.app (V T)
            ((z.geometric.R.map (G.map k)).hom.app (V T) y) =
          (p.geometric.R.map (D'.map d)).hom.app (V T) s →
        k.val.app (V S) y = (show P.obj (K T) ⟶ F from d.val.app (op (K T)) s).hom.app (op (K S)) t := by
  intro V K z e p q P
  apply Exists.elim (zariskiBaseChange_evalPair g)
  intro sq h
  refine ⟨sq, Exists.imp ?_ h⟩
  intro t ht M N B k d s y F G D' he
  exact ht F (k.val.app (V S) y) (d.val.app (op (K T)) s) he

set_option cleanup.letToHave false in
/-- Transporting a base change to two isomorphic Zariski models preserves
the evaluation formula on the lifted whole open. -/
private theorem nativeTestModule_schemeSquare {S T : Scheme.{u}} (g : S ⟶ T) :
    let V := fun T : Scheme.{u} => op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : T.Opens))
    let K := fun T : Scheme.{u} =>
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        chart.v chart.isEtale).obj ⊤
    let z := zariskiLiftedRingedToposMorphism.{u,u+1} g
    let e := inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
    let p := etaleZariskiRingedToposMorphism T
    let q := etaleZariskiRingedToposMorphism S
    let P := sectionPairFunctor (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
    ∃ (sq : RingedToposMorphism.Iso (z.comp q) (p.comp e))
      (t : (P.obj (K T)).obj.obj (op (K S))),
      ∀ {L : SheafOfModules.{u+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} T).1) ⥤
          SheafOfModules.{u+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} S).1)}
        {L' : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing
            (schemeStack T).toSchPseudofunctor)) ⥤
          SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing
            (schemeStack S).toSchPseudofunctor))}
        (az : L ⊣ moduleDirectImage z) (ae : L' ⊣ moduleDirectImage e)
        (α : moduleDirectImage p ⋙ L ⟶ L' ⋙ moduleDirectImage q)
        (_ : mateEquiv ae az (TwoSquare.mk _ _ _ _ α) =
          (moduleDirectImageCompIso p e).hom ≫ (moduleDirectImageTwoIso sq).hom ≫
            (moduleDirectImageCompIso z q).inv)
        (M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing
          (schemeStack T).toSchPseudofunctor)))
        (N : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing
          (schemeStack S).toSchPseudofunctor)))
        (c : L'.obj M ⟶ N)
        {A : SheafOfModules.{u+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} T).1)}
        {A' B : SheafOfModules.{u+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} S).1)}
        (m : L.obj A ⟶ A') (n : A' ⟶ L.obj A)
        (_ : m ≫ n = 𝟙 _) (_ : n ≫ m = 𝟙 _)
        (j : A ≅ (moduleDirectImage p).obj M)
        (k : B ≅ (moduleDirectImage q).obj N) (f : A' ⟶ B)
        (_ : f = n ≫ L.map j.hom ≫ α.app M ≫ (moduleDirectImage q).map c ≫ k.inv)
        (u₀ : L.obj A ⟶ B) (_ : u₀ = m ≫ f)
        (s : A.val.obj (V T)),
        let F := (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u+1})).obj N
        let v := az.homEquiv A B u₀
        let d := ae.homEquiv M N c
        let w : P.obj (K T) ⟶ F := d.val.app (op (K T)) (j.hom.val.app (V T) s)
        k.hom.val.app (V S) (v.val.app (V T) s) = w.hom.app (op (K S)) t := by
  intro V K z e p q P
  apply Exists.elim (nativeTestModule_evalMaps g)
  intro sq h
  refine ⟨sq, Exists.imp ?_ h⟩
  intro t ht L L' az ae α hα M N c A A' B m n hmn hnm j k f hf u₀ hu
  subst u₀
  intro s F v d w
  exact ht M N B k.hom d (j.hom.val.app (V T) s) (v.val.app (V T) s)
    (nativeTestModule_sectionSquare z q p e sq az ae α hα M N c ⟨m, n, hmn, hnm⟩ j k f hf (V T) s)

set_option cleanup.letToHave false in
/-- On the lifted site the native adjoint acts by the étale adjoint at a section pair,
under the two model isomorphisms. -/
private theorem nativeTestModule_liftedSections {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u+1} (structureSheaf Y.toSchPseudofunctor))
    {r : ℕ} (hL : EtaleModuleHasRank L r)
    {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x) :
    let M := fun y : Y.toSchPseudofunctor.CoGrothendieck =>
      projectiveBundleTestEtalePullback hY L (projectiveBundlePoint y)
    let A := fun y : Y.toSchPseudofunctor.CoGrothendieck =>
      (projectiveBundleTestModule hY L hL (projectiveBundlePoint y)).obj
    let η : ∀ y : Y.toSchPseudofunctor.CoGrothendieck,
        (nativeZariskiModuleLift y.base).obj (A y) ≅
          (moduleDirectImage (etaleZariskiRingedToposMorphism y.base)).obj (M y) :=
      fun y => projectiveBundleTestModule_liftIso hY L hL (projectiveBundlePoint y)
    let c : (Scheme.Modules.pullback a.base).obj (A x) ⟶ A x' :=
      (projectiveBundleNativeComparison hY L hL a).hom
    let d₀ := (nativeZariskiLift_pullback a.base).app (A x) ≫ (nativeZariskiModuleLift x'.base).map c
    let V := fun T : Scheme.{u} => op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : T.Opens))
    let K := fun T : Scheme.{u} =>
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        chart.v chart.isEtale).obj ⊤
    let P := sectionPairFunctor (schemeStackMap a.base)
      (schemeStack_isDeligneMumford x.base) (schemeStack_isDeligneMumford x'.base)
    ∃ t : (P.obj (K x.base)).obj.obj (op (K x'.base)),
      ∀ s : ((nativeZariskiModuleLift x.base).obj (A x)).val.obj (V x.base),
        let F := (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u+1})).obj (M x')
        let v := (modulePullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u,u+1} a.base)).homEquiv
            ((nativeZariskiModuleLift x.base).obj (A x))
            ((nativeZariskiModuleLift x'.base).obj (A x')) d₀
        let d := (modulePullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
            (schemeStack_isDeligneMumford x.base) (schemeStack_isDeligneMumford x'.base))).homEquiv
              (M x) (M x') (projectiveBundleEtaleBaseChange hY L a).inv
        let w : P.obj (K x.base) ⟶ F :=
          d.val.app (op (K x.base)) ((η x).hom.val.app (V x.base) s)
        (η x').hom.val.app (V x'.base) (v.val.app (V x.base) s) = w.hom.app (op (K x'.base)) t := by
  intro M A η c d₀
  apply Exists.elim (nativeTestModule_schemeSquare a.base)
  intro sq h
  refine Exists.imp ?_ h
  intro t ht
  let i := asIso (nativeZariskiLift_pullback a.base)
  exact ht (A := (nativeZariskiModuleLift x.base).obj (A x))
    (B := (nativeZariskiModuleLift x'.base).obj (A x'))
    (modulePullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} a.base))
    (modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
      (schemeStack_isDeligneMumford x.base) (schemeStack_isDeligneMumford x'.base)))
    (projectiveBundleZariskiBaseChange a.base sq) (zariskiBaseChange_secondMate a.base sq)
    (M x) (M x') (projectiveBundleEtaleBaseChange hY L a).inv
    ((nativeZariskiLift_pullback a.base).app (A x)) (i.inv.app (A x))
    (i.hom_inv_id_app (A x)) (i.inv_hom_id_app (A x)) (η x) (η x')
    ((nativeZariskiModuleLift x'.base).map c)
    ((projectiveBundleNativeComparison_map hY L hL a sq).trans
      (projectiveBundleLiftedComparison_eq hY L hL a sq)) d₀ (Eq.refl _)

section

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u+1} (structureSheaf Y.toSchPseudofunctor))
    {r : ℕ} (hL : EtaleModuleHasRank L r)

-- Keep the same expressions for evaluation in both transition formulas. This
-- avoids unfolding the pullback adjunction when comparing section values.
set_option quotPrecheck false in
local notation "sectionK" => (fun T : Scheme =>
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        chart.v chart.isEtale).obj ⊤)
local notation "sectionM" => (fun y : Y.toSchPseudofunctor.CoGrothendieck =>
      projectiveBundleTestEtalePullback hY L (projectiveBundlePoint y))
set_option quotPrecheck false in
local notation "sectionA" => (fun y : Y.toSchPseudofunctor.CoGrothendieck =>
      (projectiveBundleTestModule hY L hL (projectiveBundlePoint y)).obj)
set_option quotPrecheck false in
local notation "sectionV" =>
  (fun T : Scheme => op (AsSmall.equiv.functor.obj (⊤ : T.Opens)))

local notation "sectionIso" => (fun y : Y.toSchPseudofunctor.CoGrothendieck =>
  projectiveBundleTestModule_liftIso hY L hL (projectiveBundlePoint y))

set_option cleanup.letToHave false in
/-- Global sections of the native model in terms of the ordinary étale test pullback.
A native transition corresponds to evaluating the étale transpose at a section pair. -/
theorem nativeTestModule_topSections :
    let K := fun T : Scheme.{u} =>
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        chart.v chart.isEtale).obj ⊤
    let M := fun y : Y.toSchPseudofunctor.CoGrothendieck =>
      projectiveBundleTestEtalePullback hY L (projectiveBundlePoint y)
    let A := fun y : Y.toSchPseudofunctor.CoGrothendieck =>
      (projectiveBundleTestModule hY L hL (projectiveBundlePoint y)).obj
    ∃ b : ∀ y, Γ(A y, ⊤) ≃+ (M y).val.obj (op (K y.base)),
      (∀ (y : Y.toSchPseudofunctor.CoGrothendieck) (ρ : Γ(y.base, ⊤)) (s : Γ(A y, ⊤)),
        let X := (schemeStack y.base).toSchPseudofunctor
        let σ : (ringCatSheaf (structureSheafCommRing X)).obj.obj (op (K y.base)) :=
          (toSheafify (etaleTopology X) (structurePresheaf X)).app (op (K y.base))
            ((representedGlobalSectionsEvaluation (⊤ : y.base.Opens).toScheme).symm
              (y.base.restrictFunctorΓ.inv.app (op ⊤) ρ))
        b y (ρ • s) = σ • b y s) ∧
      (∀ {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x),
        let c : (Scheme.Modules.pullback a.base).obj (A x) ⟶ A x' :=
          (projectiveBundleNativeComparison hY L hL a).hom
        let hS := schemeStack_isDeligneMumford x'.base
        let hT := schemeStack_isDeligneMumford x.base
        let P := sectionPairFunctor (schemeStackMap a.base) hT hS
        let g := inducedEtaleRingedToposMorphism (schemeStackMap a.base) hT hS
        let d := (modulePullbackDirectImageAdjunction _ _ g).homEquiv (M x) (M x')
          (projectiveBundleEtaleBaseChange hY L a).inv
        ∃ t : (P.obj (K x.base)).obj.obj (op (K x'.base)), ∀ s : Γ(A x, ⊤),
          let w : P.obj (K x.base) ⟶
              (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u+1})).obj (M x') :=
            d.val.app (op (K x.base)) (b x s)
          b x' (c.app ⊤
            (a.base.pullbackSections (A x) ⊤ s)) = w.hom.app (op (K x'.base)) t) := by
  refine (nativeZariskiLift_topSections.{u}).elim fun lift hl => ?_
  have hsc := hl.1
  let η (y : Y.toSchPseudofunctor.CoGrothendieck) :
      (nativeZariskiModuleLift y.base).obj (sectionA y) ≅
        (moduleDirectImage (etaleZariskiRingedToposMorphism y.base)).obj (sectionM y) :=
    projectiveBundleTestModule_liftIso hY L hL (projectiveBundlePoint y)
  let b (y : Y.toSchPseudofunctor.CoGrothendieck) :
      Γ(sectionA y, ⊤) ≃+ (sectionM y).val.obj (op (sectionK y.base)) :=
    AddEquiv.mk' ((lift y.base (sectionA y)).toEquiv.trans (Equiv.ofBijective _
      (Stacks.SheafOfModules.bijective_val_app_of_isIso (η y).hom (sectionV y.base)))) (by
        intro s t
        let f := (η y).hom.val.app (sectionV y.base)
        let l := lift y.base (sectionA y)
        exact (congrArg (fun v => f v) (l.map_add s t)).trans
          ((f.hom.map_add (l s) (l t)).trans
            (etaleZariskiDirectImage_add y.base (sectionM y) (sectionV y.base) (f (l s)) (f (l t)))))
  have hb (y : Y.toSchPseudofunctor.CoGrothendieck) (s : Γ(sectionA y, ⊤)) :
      b y s = (Iso.hom (X := (nativeZariskiModuleLift y.base).obj (sectionA y))
        (Y := (moduleDirectImage (etaleZariskiRingedToposMorphism y.base)).obj (sectionM y))
        (sectionIso y)).val.app (sectionV y.base) (lift y.base (sectionA y) s) := Eq.refl _
  refine ⟨b, ?_, ?_⟩
  · intro y ρ s X σ
    let f := (η y).hom.val.app (sectionV y.base)
    let l := lift y.base (sectionA y)
    exact (congrArg (fun v => f v) (hsc y.base (sectionA y) ρ s)).trans
      ((f.hom.map_smul (ULift.up ρ) (l s)).trans
        (etaleZariskiDirectImage_smul y.base (sectionM y) (sectionV y.base) (ULift.up ρ) (f (l s))))
  intro x' x a
  refine Exists.imp ?_ (nativeTestModule_liftedSections hY L hL a)
  intro t ht s w
  unfold w
  rw [hb, hb]
  exact (congrArg (β := (sectionM x').val.obj (op (sectionK x'.base)))
    ⇑((Iso.hom (X := (nativeZariskiModuleLift x'.base).obj (sectionA x'))
      (Y := (moduleDirectImage (etaleZariskiRingedToposMorphism x'.base)).obj (sectionM x'))
      (sectionIso x')).val.app (sectionV x'.base))
    (hl.2 a.base (sectionA x) (sectionA x') (projectiveBundleNativeComparison hY L hL a).hom s).symm).trans
      (ht (lift x.base (sectionA x) s))

end

end HodgeAtoms.Stack
