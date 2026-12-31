module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The small étale restriction of the trivial Cartesian rank-one module is the unit sheaf of
modules on the small étale site. -/
@[blueprint "stack_finite_locally_free_to_etale_unit_iso"]
theorem stackFiniteLocallyFree_toEtale_unit_iso {Y : StackInGroupoids.{u}} :
    Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit Y) ≅
      SheafOfModules.unit (structureSheaf Y.toSchPseudofunctor)) := by
  -- The rings and functors on the small étale site.
  let φ : (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat) ⟶
      (structureSheaf Y.toSchPseudofunctor).obj :=
    toSheafify (etaleTopology Y.toSchPseudofunctor) _
  let P := stackFiniteLocallyFree_etalePresheaf (stackFiniteLocallyFree_unit Y).carrier
  have hInj : Presheaf.IsLocallyInjective (etaleTopology Y.toSchPseudofunctor)
      (𝟙 (structureSheaf Y.toSchPseudofunctor).obj) :=
    ⟨fun x y h => by
      have hxy : x = y := h
      subst hxy
      have htop : Presheaf.equalizerSieve
          (F := (structureSheaf Y.toSchPseudofunctor).obj) x x = ⊤ := by
        ext W g; simp [Presheaf.equalizerSieve]
      rw [htop]; exact GrothendieckTopology.top_mem _ _⟩
  have hSurj : Presheaf.IsLocallySurjective (etaleTopology Y.toSchPseudofunctor)
      (𝟙 (structureSheaf Y.toSchPseudofunctor).obj) :=
    ⟨fun s => by
      have htop : Presheaf.imageSieve (𝟙 (structureSheaf Y.toSchPseudofunctor).obj) s = ⊤ := by
        ext W g; simp [Presheaf.imageSieve]
      rw [htop]; exact GrothendieckTopology.top_mem _ _⟩
  let adjSh := @PresheafOfModules.sheafificationAdjunction.{u + 1} _ _
    (etaleTopology Y.toSchPseudofunctor) (structureSheaf Y.toSchPseudofunctor).obj
    (structureSheaf Y.toSchPseudofunctor) (𝟙 _) hInj hSurj inferInstance inferInstance
  let adjPull := PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 _) φ
  -- Core: the étale presheaf of the unit is the free rank-one presheaf.
  obtain ⟨eP⟩ : Nonempty (P ≅ PresheafOfModules.unit
      (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)) := by
    let M := (stackFiniteLocallyFree_unit Y).carrier
    -- The base scheme map of `etaleElemHomToCoGroth` is the underlying element map.
    have hbase : ∀ {U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
        {j j' : U.V.obj.Elements} (g : j ⟶ j'),
        (etaleElemHomToCoGroth U g).base = g.1.unop := by
      intro U j j' g
      rfl
    -- Key computation: `trivialObjIsoUnit` intertwines the trivial transition map
    -- (as in `stackFiniteLocallyFree_restrictOfTrans` for the unit) with pullback of functions.
    have keyR : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T)
        (x : (((InvertibleSheaf.toFiniteLocallyFree T).obj
          (InvertibleSheaf.trivial T)).obj).val.obj (op ⊤)),
        (InvertibleSheaf.trivialObjIsoUnit T').hom.app ⊤
            ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
                ((InvertibleSheaf.toFiniteLocallyFree T).obj
                  (InvertibleSheaf.trivial T))).symm ≫
              (finiteLocallyFree_trivialPullbackIso f).hom.hom).app ⊤
              (f.pullbackSections _ ⊤ x)) =
          (Scheme.Γ.map f.op) ((InvertibleSheaf.trivialObjIsoUnit T).hom.app ⊤ x) := by
      intro T' T f x
      have hmorph : (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
              ((InvertibleSheaf.toFiniteLocallyFree T).obj
                (InvertibleSheaf.trivial T))).symm ≫
            (finiteLocallyFree_trivialPullbackIso f).hom.hom) ≫
            (InvertibleSheaf.trivialObjIsoUnit T').hom =
          (Scheme.Modules.pullback f).map
              (InvertibleSheaf.trivialObjIsoUnit T).hom ≫
            (Scheme.Modules.pullbackObjUnitIso f).hom := by
        simp only [finiteLocallyFree_trivialPullbackIso, ObjectProperty.isoMk_hom,
          Iso.trans_hom, eqToIso.hom, ObjectProperty.homMk_hom,
          InvertibleSheaf.pullbackTrivialObjIso_def, Functor.mapIso_hom, Iso.symm_hom,
          Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Iso.inv_hom_id,
          Category.id_comp, Category.comp_id]
      have happ := congrArg
        (fun φ => φ.app (f ⁻¹ᵁ ⊤) (f.pullbackSections _ ⊤ x)) hmorph
      simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at happ
      refine happ.trans ?_
      rw [Scheme.Hom.pullbackSections_naturality f
        (((InvertibleSheaf.toFiniteLocallyFree T).obj
          (InvertibleSheaf.trivial T)).obj) ⊤
        (InvertibleSheaf.trivialObjIsoUnit T).hom x]
      have hε := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε f ⊤
        ((InvertibleSheaf.trivialObjIsoUnit T).hom.app ⊤ x :
          (Scheme.Γ.obj (op T)))
      rw [Scheme.Modules.sectionsFunctor_ε, Scheme.Modules.sectionsFunctor_ε] at hε
      exact hε
    -- Compatibility of the elementwise trivializations along elements-category arrows.
    have key : ∀ {U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
        {j j' : U.V.obj.Elements} (g : j ⟶ j')
        (x : (etaleSectionsFunctor M U).obj j),
        (InvertibleSheaf.trivialObjIsoUnit j'.1.unop).hom.app ⊤
            ((etaleSectionsFunctor M U).map g x) =
          (Scheme.Γ.map g.1)
            ((InvertibleSheaf.trivialObjIsoUnit j.1.unop).hom.app ⊤ x) := by
      intro U j j' g x
      have hk := keyR (etaleElemHomToCoGroth U g).base x
      rw [hbase g] at hk
      exact hk
    -- Restriction along a site morphism commutes with the trivializations.
    have hrestr : ∀ {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (a : W ⟶ U)
        (j : W.V.obj.Elements)
        (x : M.val.obj (op (etaleElemToCoGroth U
          ((NatTrans.mapElements a.φ.hom).obj j)))),
        (InvertibleSheaf.trivialObjIsoUnit j.1.unop).hom.app ⊤
            (M.val.presheaf.map (etaleSiteHomToCoGroth a j).op x) =
          (InvertibleSheaf.trivialObjIsoUnit
            ((NatTrans.mapElements a.φ.hom).obj j).1.unop).hom.app ⊤ x := by
      intro W U a j x
      refine (keyR (𝟙 j.1.unop) x).trans ?_
      show (Scheme.Γ.map (𝟙 j.1.unop).op)
          ((InvertibleSheaf.trivialObjIsoUnit j.1.unop).hom.app ⊤ x) =
        (InvertibleSheaf.trivialObjIsoUnit j.1.unop).hom.app ⊤ x
      simp only [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply,
        RingHom.id_apply]
      rfl
    -- The presheaf restriction, componentwise.
    have hmap : ∀ {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (a : W ⟶ U)
        (s : P.obj (op U)) (j : W.V.obj.Elements),
        ((P.map a.op) s).1 j =
          M.val.presheaf.map (etaleSiteHomToCoGroth a j).op
            (s.1 ((NatTrans.mapElements a.φ.hom).obj j)) :=
      fun a s j => rfl
    -- The unit presheaf restriction, componentwise.
    have hunit : ∀ {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (a : W ⟶ U)
        (t : globalFunctions U.V.obj) (j : W.V.obj.Elements),
        (((PresheafOfModules.unit
          (structurePresheaf Y.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).map a.op) t).1 j =
          t.1 ((NatTrans.mapElements a.φ.hom).obj j) := by
      intro W U a t j
      show (((structurePresheaf Y.toSchPseudofunctor).map a.op).hom t).1 j = _
      rw [structurePresheaf_map_hom]
      exact globalFunctionsMap_apply_val a.φ.hom t j
    -- The elementwise trivializations are inverse to each other.
    have hτinv : ∀ {U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
        {j : U.V.obj.Elements} (x : (etaleSectionsFunctor M U).obj j),
        (InvertibleSheaf.trivialObjIsoUnit j.1.unop).inv.app ⊤
            ((InvertibleSheaf.trivialObjIsoUnit j.1.unop).hom.app ⊤ x) = x := by
      intro U j x
      have h := congrArg (fun φ => φ.app ⊤ x)
        (Iso.hom_inv_id (InvertibleSheaf.trivialObjIsoUnit j.1.unop))
      simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
        ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h
      exact h
    have hτ : ∀ {U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
        {j : U.V.obj.Elements} (y : (Scheme.Γ.obj j.1)),
        (InvertibleSheaf.trivialObjIsoUnit j.1.unop).hom.app ⊤
            ((InvertibleSheaf.trivialObjIsoUnit j.1.unop).inv.app ⊤ y) = y := by
      intro U j y
      have h := congrArg (fun φ => φ.app ⊤ y)
        (Iso.inv_hom_id (InvertibleSheaf.trivialObjIsoUnit j.1.unop))
      simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
        ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h
      exact h
    -- The componentwise linear equivalence: compatible sections are global functions.
    let Φ : ∀ U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
        (ModuleCat.sectionsSubmodule (etaleSectionsFunctor M U)) ≃ₗ[globalFunctions U.V.obj]
          globalFunctions U.V.obj := fun U =>
      { toFun := fun s => ⟨fun j => (InvertibleSheaf.trivialObjIsoUnit j.1.unop).hom.app ⊤ (s.1 j),
          fun {j j'} g => (key g (s.1 j)).symm.trans (congrArg _ (s.2 g))⟩
        map_add' := fun s t => by
          apply Subtype.ext
          funext j
          exact map_add _ _ _
        map_smul' := fun r s => by
          apply Subtype.ext
          funext j
          simp only [Submodule.coe_smul, Pi.smul_apply]
          refine ((InvertibleSheaf.trivialObjIsoUnit j.1.unop).hom.app_smul
            (etaleGlobalEval U j r) (s.1 j)).trans ?_
          rfl
        invFun := fun t => ⟨fun j => (InvertibleSheaf.trivialObjIsoUnit j.1.unop).inv.app ⊤ (t.1 j), by
          intro j j' g
          apply (Function.LeftInverse.injective (hτinv (j := j')))
          show (InvertibleSheaf.trivialObjIsoUnit j'.1.unop).hom.app ⊤
              ((etaleSectionsFunctor M U).map g
                ((InvertibleSheaf.trivialObjIsoUnit j.1.unop).inv.app ⊤ (t.1 j))) =
            (InvertibleSheaf.trivialObjIsoUnit j'.1.unop).hom.app ⊤
              ((InvertibleSheaf.trivialObjIsoUnit j'.1.unop).inv.app ⊤ (t.1 j'))
          refine (key g _).trans ?_
          rw [hτ, hτ]
          exact t.2 g⟩
        left_inv := fun s => by
          apply Subtype.ext
          funext j
          exact hτinv (s.1 j)
        right_inv := fun t => by
          apply Subtype.ext
          funext j
          exact hτ (t.1 j) }
    have hΦapp : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M U))
        (j : U.V.obj.Elements),
        ((Φ U) t).1 j =
          (InvertibleSheaf.trivialObjIsoUnit j.1.unop).hom.app ⊤ (t.1 j) :=
      fun U t j => rfl
    have hΦinv : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (t : globalFunctions U.V.obj) (j : U.V.obj.Elements),
        (((Φ U).symm) t).1 j =
          (InvertibleSheaf.trivialObjIsoUnit j.1.unop).inv.app ⊤ (t.1 j) :=
      fun U t j => rfl
    -- The component isomorphisms of presheaves of modules.
    let compIso : ∀ U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
        P.obj (op U) ≅ (PresheafOfModules.unit
          (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).obj (op U) :=
      fun U =>
        { hom := ModuleCat.ofHom (R := globalFunctions U.V.obj)
            (X := ModuleCat.sectionsSubmodule (etaleSectionsFunctor M U))
            (Y := globalFunctions U.V.obj) (Φ U).toLinearMap
          inv := ModuleCat.ofHom (R := globalFunctions U.V.obj)
            (X := globalFunctions U.V.obj)
            (Y := ModuleCat.sectionsSubmodule (etaleSectionsFunctor M U))
            (Φ U).symm.toLinearMap
          hom_inv_id := by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro x
            exact (Φ U).symm_apply_apply x
          inv_hom_id := by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro x
            exact (Φ U).apply_symm_apply x }
    refine ⟨{ hom := { app := fun W => (compIso W.unop).hom, naturality := ?_ }
              inv := { app := fun W => (compIso W.unop).inv, naturality := ?_ }
              hom_inv_id := ?_
              inv_hom_id := ?_ }⟩
    · intro Xo Yo f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      apply Subtype.ext
      funext j
      refine Eq.trans (hΦapp Yo.unop ((P.map f.unop.op) s) j) ?_
      refine Eq.trans (congrArg
        (fun y => (InvertibleSheaf.trivialObjIsoUnit j.1.unop).hom.app ⊤ y)
        (hmap f.unop s j)) ?_
      refine Eq.trans (hrestr f.unop j _) ?_
      refine Eq.trans ?_ (hunit f.unop ((Φ Xo.unop) s) j).symm
      exact (hΦapp Xo.unop s _).symm
    · intro Xo Yo f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro t
      apply Subtype.ext
      funext j
      refine Eq.trans (hΦinv Yo.unop
        (((PresheafOfModules.unit
          (structurePresheaf Y.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).map f.unop.op) t) j) ?_
      refine Eq.trans (congrArg
        (fun y => (InvertibleSheaf.trivialObjIsoUnit j.1.unop).inv.app ⊤ y)
        (hunit f.unop t j)) ?_
      refine Eq.trans ?_ (hmap f.unop (((Φ Xo.unop).symm) t) j).symm
      apply (Function.LeftInverse.injective (hτinv (j := j)))
      rw [hτ]
      refine Eq.trans ?_ (hrestr f.unop j _).symm
      exact (hτ (j := ((NatTrans.mapElements f.unop.φ.hom).obj j)) _).symm
    · ext W : 1
      simp only [PresheafOfModules.comp_app, PresheafOfModules.id_app]
      exact (compIso W.unop).hom_inv_id
    · ext W : 1
      simp only [PresheafOfModules.comp_app, PresheafOfModules.id_app]
      exact (compIso W.unop).inv_hom_id
  -- Sections of the pushed-forward restricted presheaf are sections of the sheaf:
  -- the underlying presheaves of abelian groups are the same.
  obtain ⟨secE, hsec⟩ : ∃ secE : ∀ X : SheafOfModules (structureSheaf Y.toSchPseudofunctor),
        ((PresheafOfModules.pushforward (F := 𝟭 _) φ).obj
          ((SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars
            (𝟙 (structureSheaf Y.toSchPseudofunctor).obj)).obj X)).sections ≃ X.sections,
      ∀ {X Z : SheafOfModules (structureSheaf Y.toSchPseudofunctor)} (k : X ⟶ Z)
        (s : ((PresheafOfModules.pushforward (F := 𝟭 _) φ).obj
          ((SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars
            (𝟙 (structureSheaf Y.toSchPseudofunctor).obj)).obj X)).sections),
        secE Z (PresheafOfModules.sectionsMap
          ((PresheafOfModules.pushforward (F := 𝟭 _) φ).map
            ((SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars
              (𝟙 (structureSheaf Y.toSchPseudofunctor).obj)).map k)) s) =
          SheafOfModules.sectionsMap k (secE X s) := by
    refine ⟨fun X => Equiv.refl _, ?_⟩
    intro X Z k s
    apply Subtype.ext
    funext W
    rfl
  -- Postcomposition behaviour of the presheaf-of-modules unit hom-equiv.
  have hU : ∀ {Q Q' : PresheafOfModules
        (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)}
      (ψ : Q ⟶ Q') (f : PresheafOfModules.unit _ ⟶ Q),
      PresheafOfModules.unitHomEquiv Q' (f ≫ ψ) =
        PresheafOfModules.sectionsMap ψ (PresheafOfModules.unitHomEquiv Q f) := by
    intro Q Q' ψ f
    apply PresheafOfModules.sections_ext
    intro W
    simp
    rfl
  -- The chain of equivs corepresenting both sides by sections, natural in the test sheaf.
  obtain ⟨E, hnat⟩ : ∃ E : ∀ X : SheafOfModules (structureSheaf Y.toSchPseudofunctor),
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit Y) ⟶ X) ≃
          (SheafOfModules.unit (structureSheaf Y.toSchPseudofunctor) ⟶ X),
      ∀ {X Z : SheafOfModules (structureSheaf Y.toSchPseudofunctor)} (k : X ⟶ Z)
        (h : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit Y) ⟶ X),
        E Z (h ≫ k) = E X h ≫ k := by
    refine ⟨fun X =>
      (adjSh.homEquiv ((PresheafOfModules.pullback (F := 𝟭 _) φ).obj P) X).trans
        ((adjPull.homEquiv P
          ((SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars
            (𝟙 (structureSheaf Y.toSchPseudofunctor).obj)).obj X)).trans
          ((Equiv.trans
            { toFun := fun h => eP.inv ≫ h
              invFun := fun h => eP.hom ≫ h
              left_inv := fun h => by
                show eP.hom ≫ eP.inv ≫ h = h
                rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
              right_inv := fun h => by
                show eP.inv ≫ eP.hom ≫ h = h
                rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] }
            (PresheafOfModules.unitHomEquiv _)).trans
            ((secE X).trans (SheafOfModules.unitHomEquiv X).symm))), ?_⟩
    intro X Z k h
    show (SheafOfModules.unitHomEquiv Z).symm
        (secE Z (PresheafOfModules.unitHomEquiv
          ((PresheafOfModules.pushforward (F := 𝟭 _) φ).obj
            ((SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars
              (𝟙 (structureSheaf Y.toSchPseudofunctor).obj)).obj Z))
          (eP.inv ≫ adjPull.homEquiv _
            ((SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars
              (𝟙 (structureSheaf Y.toSchPseudofunctor).obj)).obj Z)
            (adjSh.homEquiv _ _ (h ≫ k))))) =
      (SheafOfModules.unitHomEquiv X).symm
        (secE X (PresheafOfModules.unitHomEquiv
          ((PresheafOfModules.pushforward (F := 𝟭 _) φ).obj
            ((SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars
              (𝟙 (structureSheaf Y.toSchPseudofunctor).obj)).obj X))
          (eP.inv ≫ adjPull.homEquiv _
            ((SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars
              (𝟙 (structureSheaf Y.toSchPseudofunctor).obj)).obj X)
            (adjSh.homEquiv _ _ h)))) ≫ k
    rw [adjSh.homEquiv_naturality_right
        (X := (PresheafOfModules.pullback (F := 𝟭 _) φ).obj P) h k,
      adjPull.homEquiv_naturality_right _ _]
    conv_lhs => rw [hU, PresheafOfModules.sectionsMap_comp]
    rw [hsec k, ← SheafOfModules.unitHomEquiv_symm_comp]
    conv_rhs => rw [hU]
  have hnatSymm : ∀ {X Z : SheafOfModules (structureSheaf Y.toSchPseudofunctor)}
      (k : X ⟶ Z) (m : SheafOfModules.unit (structureSheaf Y.toSchPseudofunctor) ⟶ X),
      (E Z).symm (m ≫ k) = (E X).symm m ≫ k := by
    intro X Z k m
    apply (E Z).injective
    rw [Equiv.apply_symm_apply]
    rw [hnat k ((E X).symm m), Equiv.apply_symm_apply]
  -- The two maps from the equiv at the two objects, and their inverse laws.
  let f : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit Y) ⟶
      SheafOfModules.unit (structureSheaf Y.toSchPseudofunctor) :=
    (E _).symm (𝟙 _)
  let g : SheafOfModules.unit (structureSheaf Y.toSchPseudofunctor) ⟶
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit Y) :=
    (E _) (𝟙 _)
  have hfg : f ≫ g = 𝟙 _ := by
    apply (E _).injective
    show E _ (f ≫ g) = E _ (𝟙 _)
    rw [hnat g f]
    show (E _ f) ≫ g = g
    rw [show E _ f = 𝟙 _ from Equiv.apply_symm_apply _ _]
    exact Category.id_comp g
  have hgf : g ≫ f = 𝟙 _ := by
    apply (E _).symm.injective
    show (E _).symm (g ≫ f) = (E _).symm (𝟙 _)
    rw [hnatSymm f g]
    show (E _).symm g ≫ f = f
    rw [show (E _).symm g = 𝟙 _ from Equiv.symm_apply_apply _ _]
    exact Category.id_comp f
  exact ⟨⟨f, g, hfg, hgf⟩⟩

end HodgeAtoms.Stack
