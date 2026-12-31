module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_native_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.represent_models
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.represent_transpose
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_native_comparison.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_module_lift_pullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.zariski_base_change_top_sections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.module_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scheme_curve_index_comparison_public.curveIndexDirectImageCommShift.api
import StacksFrontier.CategoryTheory.Adjunction.MateSheafSections
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeTrivialisationSections

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

universe u

universe w

/-- Transposing the comparison of the lifted maps intertwines the model isomorphisms. -/
theorem represent_adjoint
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
theorem represent_sectionSquare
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
  have hv := represent_adjoint z q p az α M N c i j k f hf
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
theorem represent_evalMaps {S T : Scheme.{w}} (g : S ⟶ T) :
    let V := fun T : Scheme.{w} => op (AsSmall.equiv.{w,w,w+1}.functor.obj (⊤ : T.Opens))
    let K := fun T : Scheme.{w} =>
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        chart.v chart.isEtale).obj ⊤
    let z := zariskiLiftedRingedToposMorphism.{w,w+1} g
    let e := inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
    let p := etaleZariskiRingedToposMorphism T
    let q := etaleZariskiRingedToposMorphism S
    let P := sectionPairFunctor (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
    ∃ (sq : RingedToposMorphism.Iso (z.comp q) (p.comp e))
      (t : (P.obj (K T)).obj.obj (op (K S))),
      ∀ (M : SheafOfModules.{w+1} (ringCatSheaf
          (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
        (N : SheafOfModules.{w+1} (ringCatSheaf
          (structureSheafCommRing (schemeStack S).toSchPseudofunctor)))
        (B : SheafOfModules.{w+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{w,w+1} S).1))
        (k : B ⟶ (moduleDirectImage q).obj N) (d : M ⟶ (moduleDirectImage e).obj N)
        (s : M.val.obj (op (K T))) (y : B.val.obj (V S)),
        let F := (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{w+1})).obj N
        let G := SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{w,w+1} S).1) ⋙
          sheafCompose _ (forget AddCommGrpCat.{w+1})
        let D' := SheafOfModules.toSheaf (ringCatSheaf
          (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) ⋙
          sheafCompose _ (forget AddCommGrpCat.{w+1})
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
theorem represent_schemeSquare {S T : Scheme.{w}} (g : S ⟶ T) :
    let V := fun T : Scheme.{w} => op (AsSmall.equiv.{w,w,w+1}.functor.obj (⊤ : T.Opens))
    let K := fun T : Scheme.{w} =>
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        chart.v chart.isEtale).obj ⊤
    let z := zariskiLiftedRingedToposMorphism.{w,w+1} g
    let e := inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
    let p := etaleZariskiRingedToposMorphism T
    let q := etaleZariskiRingedToposMorphism S
    let P := sectionPairFunctor (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
    ∃ (sq : RingedToposMorphism.Iso (z.comp q) (p.comp e))
      (t : (P.obj (K T)).obj.obj (op (K S))),
      ∀ {L : SheafOfModules.{w+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{w,w+1} T).1) ⥤
          SheafOfModules.{w+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{w,w+1} S).1)}
        {L' : SheafOfModules.{w+1} (ringCatSheaf (structureSheafCommRing
            (schemeStack T).toSchPseudofunctor)) ⥤
          SheafOfModules.{w+1} (ringCatSheaf (structureSheafCommRing
            (schemeStack S).toSchPseudofunctor))}
        (az : L ⊣ moduleDirectImage z) (ae : L' ⊣ moduleDirectImage e)
        (α : moduleDirectImage p ⋙ L ⟶ L' ⋙ moduleDirectImage q)
        (_ : mateEquiv ae az (TwoSquare.mk _ _ _ _ α) =
          (moduleDirectImageCompIso p e).hom ≫ (moduleDirectImageTwoIso sq).hom ≫
            (moduleDirectImageCompIso z q).inv)
        (M : SheafOfModules.{w+1} (ringCatSheaf (structureSheafCommRing
          (schemeStack T).toSchPseudofunctor)))
        (N : SheafOfModules.{w+1} (ringCatSheaf (structureSheafCommRing
          (schemeStack S).toSchPseudofunctor)))
        (c : L'.obj M ⟶ N)
        {A : SheafOfModules.{w+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{w,w+1} T).1)}
        {A' B : SheafOfModules.{w+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{w,w+1} S).1)}
        (m : L.obj A ⟶ A') (n : A' ⟶ L.obj A)
        (_ : m ≫ n = 𝟙 _) (_ : n ≫ m = 𝟙 _)
        (j : A ≅ (moduleDirectImage p).obj M)
        (k : B ≅ (moduleDirectImage q).obj N) (f : A' ⟶ B)
        (_ : f = n ≫ L.map j.hom ≫ α.app M ≫ (moduleDirectImage q).map c ≫ k.inv)
        (u₀ : L.obj A ⟶ B) (_ : u₀ = m ≫ f)
        (s : A.val.obj (V T)),
        k.hom.val.app (V S) ((az.homEquiv A B u₀).val.app (V T) s) =
          (((ae.homEquiv M N c).val.app (op (K T))
            (j.hom.val.app (V T) s)).hom.app (op (K S))) t := by
  intro V K z e p q P
  apply Exists.elim (represent_evalMaps g)
  intro sq h
  refine ⟨sq, Exists.imp ?_ h⟩
  intro t ht L L' az ae α hα M N c A A' B m n hmn hnm j k f hf u₀ hu
  subst u₀
  intro s
  exact ht M N B k.hom (ae.homEquiv M N c) (j.hom.val.app (V T) s)
    ((az.homEquiv A B (m ≫ f)).val.app (V T) s)
    (represent_sectionSquare z q p e sq az ae α hα M N c ⟨m, n, hmn, hnm⟩ j k f hf (V T) s)

set_option cleanup.letToHave false in
/-- On the lifted site the native adjoint acts by the étale adjoint at a section pair,
under the two model isomorphisms. -/
theorem represent_liftedSections {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (L0 : SheafOfModules (structureSheaf X.toSchPseudofunctor))
    (M0 : SheafOfModules.{u+1} (ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))
    (hM0 : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) M0)
    (θ : M0 ≅ (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj L0)
    (R : RepresentModels hX M0 hM0)
    {x' x : X.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x) :
    let M := fun y : X.toSchPseudofunctor.CoGrothendieck =>
      projectiveBundleTestEtalePullback hX L0 (projectiveBundlePoint y)
    let A := fun y : X.toSchPseudofunctor.CoGrothendieck => R.F0 y
    let η : ∀ y : X.toSchPseudofunctor.CoGrothendieck,
        (nativeZariskiModuleLift y.base).obj (A y) ≅
          (moduleDirectImage (etaleZariskiRingedToposMorphism y.base)).obj (M y) :=
      fun y => representEtaP hX L0 M0 hM0 θ R y
    let c : (Scheme.Modules.pullback a.base).obj (A x) ⟶ A x' := R.phi a
    let d₀ := (nativeZariskiLift_pullback a.base).app (A x) ≫
      (nativeZariskiModuleLift x'.base).map c
    let V := fun T : Scheme.{u} =>
      op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : T.Opens))
    let K := fun T : Scheme.{u} =>
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        chart.v chart.isEtale).obj ⊤
    let P := sectionPairFunctor (schemeStackMap a.base)
      (schemeStack_isDeligneMumford x.base) (schemeStack_isDeligneMumford x'.base)
    ∃ t : (P.obj (K x.base)).obj.obj (op (K x'.base)),
      ∀ s : ((nativeZariskiModuleLift x.base).obj (A x)).val.obj (V x.base),
        (η x').hom.val.app (V x'.base)
            (((modulePullbackDirectImageAdjunction _ _
              (zariskiLiftedRingedToposMorphism.{u, u+1} a.base)).homEquiv
                ((nativeZariskiModuleLift x.base).obj (A x))
                ((nativeZariskiModuleLift x'.base).obj (A x')) d₀).val.app
                (V x.base) s) =
          (((modulePullbackDirectImageAdjunction _ _
              (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
                (schemeStack_isDeligneMumford x.base)
                (schemeStack_isDeligneMumford x'.base))).homEquiv
                (M x) (M x') (projectiveBundleEtaleBaseChange hX L0 a).inv).val.app
              (op (K x.base)) ((η x).hom.val.app (V x.base) s)).hom.app
            (op (K x'.base)) t := by
  intro M A η c d₀
  apply Exists.elim (represent_schemeSquare a.base)
  intro sq h
  refine Exists.imp ?_ h
  intro t ht
  let i := asIso (nativeZariskiLift_pullback a.base)
  exact ht (A := (nativeZariskiModuleLift x.base).obj (A x))
    (B := (nativeZariskiModuleLift x'.base).obj (A x'))
    (modulePullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{u, u+1} a.base))
    (modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
      (schemeStack_isDeligneMumford x.base) (schemeStack_isDeligneMumford x'.base)))
    (projectiveBundleZariskiBaseChange a.base sq) (zariskiBaseChange_secondMate a.base sq)
    (M x) (M x') (projectiveBundleEtaleBaseChange hX L0 a).inv
    ((nativeZariskiLift_pullback a.base).app (A x)) (i.inv.app (A x))
    (i.hom_inv_id_app (A x)) (i.inv_hom_id_app (A x)) (η x) (η x')
    ((nativeZariskiModuleLift x'.base).map c)
    (represent_transpose_of_representModels hX L0 M0 hM0 θ R a sq) d₀ (Eq.refl _)

end HodgeAtoms.Stack
