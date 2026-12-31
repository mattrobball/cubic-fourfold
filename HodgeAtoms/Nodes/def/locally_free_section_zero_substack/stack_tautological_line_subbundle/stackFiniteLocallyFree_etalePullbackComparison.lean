module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.presheafOfModules_mkHom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.smul_app
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
section EtaleRestriction

variable {Y : StackInGroupoids.{u}}

/-- Universal property of `stackFiniteLocallyFree_toEtale F`: a morphism out of it into a sheaf
of modules `N` on `Y_et` is induced by a presheaf morphism from `stackFiniteLocallyFree_etalePresheaf F.carrier`. -/
def stackFiniteLocallyFree_toEtaleDesc (F : StackFiniteLocallyFreeModule Y)
    (N : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (f : stackFiniteLocallyFree_etalePresheaf F.carrier ⟶
      (PresheafOfModules.pushforward (F := 𝟭 _)
        (toSheafify (etaleTopology Y.toSchPseudofunctor)
          (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat))).obj
        ((PresheafOfModules.restrictScalars (𝟙 (structureSheaf Y.toSchPseudofunctor).obj)).obj N.val)) :
    stackFiniteLocallyFree_toEtale F ⟶ N :=
  let R := structureSheaf Y.toSchPseudofunctor
  let φ := toSheafify (etaleTopology Y.toSchPseudofunctor)
    (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
  let hInj : Presheaf.IsLocallyInjective (etaleTopology Y.toSchPseudofunctor) (𝟙 R.obj) :=
    ⟨fun a b h => by
      have hab : a = b := h
      subst hab
      have htop : Presheaf.equalizerSieve (F := R.obj) a a = ⊤ := by
        ext W g; simp [Presheaf.equalizerSieve]
      rw [htop]; exact GrothendieckTopology.top_mem _ _⟩
  let hSurj : Presheaf.IsLocallySurjective (etaleTopology Y.toSchPseudofunctor) (𝟙 R.obj) :=
    ⟨fun s => by
      have htop : Presheaf.imageSieve (𝟙 R.obj) s = ⊤ := by
        ext W g; simp [Presheaf.imageSieve]
      rw [htop]; exact GrothendieckTopology.top_mem _ _⟩
  (@PresheafOfModules.sheafificationAdjunction.{u + 1} _ _ (etaleTopology Y.toSchPseudofunctor)
    R.obj R (𝟙 R.obj) hInj hSurj _ _).homEquiv _ _ |>.symm
    ((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 _) φ).homEquiv _ _ |>.symm f)

end EtaleRestriction

section StackTautological

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)

/-- Restricting scalars along `e.inv` and then along `e.hom` for an isomorphism `e : R ≅ R'` of
sheaves of rings returns canonically to the original sheaf of modules. -/
def sheafOfModules_restrictScalarsCancel {C : Type (u + 1)} [Category.{u + 1} C]
    {J : GrothendieckTopology C} {R R' : Sheaf J RingCat.{u + 1}} (e : R ≅ R')
    (M : SheafOfModules.{u + 1} R) :
    (SheafOfModules.restrictScalars e.hom).obj ((SheafOfModules.restrictScalars e.inv).obj M) ⟶ M where
  val :=
    { app := fun V =>
        let eV := (((sheafSections J RingCat).obj V).mapIso e).ringCatIsoToRingEquiv
        (ModuleCat.restrictScalarsEquivalenceOfRingEquiv eV).counitIso.hom.app (M.val.obj V)
      naturality := fun {_ _} f => by
        apply ModuleCat.hom_ext
        ext m
        rfl }

end StackTautological

section StackTautological

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)

theorem inducedEtaleDirectImage_obj_eq {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M' : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))
    (V : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ) :
    let g_et := inducedEtaleRingedToposMorphism g hX hX'
    let N : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars (structureSheafComparison X).inv).obj
        ((Sheaf.moduleDirectImage g_et).obj M')
    let tgtPre := (PresheafOfModules.pushforward (F := 𝟭 _)
      (toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat))).obj
      ((PresheafOfModules.restrictScalars (𝟙 (structureSheaf X.toSchPseudofunctor).obj)).obj N.val)
    (tgtPre.obj V : Type (u + 1)) =
      ((sectionPairFunctor g hX hX').obj V.unop ⟶
        (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj M') := by
  rfl

end StackTautological

section StackTautological

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)

theorem restrictScalars_etale_obj_eq {X' : StackInGroupoids.{u}} (hX' : IsDeligneMumford X')
    (F' : StackFiniteLocallyFreeModule X')
    (W : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ) :
    let M' : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)) :=
      (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
        (stackFiniteLocallyFree_toEtale F')
    (((SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj M').obj.obj W :
        Type (u + 1)) =
      ((stackFiniteLocallyFree_toEtale F').val.obj W : Type (u + 1)) := by
  rfl

end StackTautological

section StackTautological

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)

/-- Compatibility of pulled-back sections of `F` along a section pair `p` on `W`. -/
theorem stackFiniteLocallyFree_etalePullbackSection_compat {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V))
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)) :
    (fun j : W.V.obj.Elements =>
      let a_j : (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth W j) ⟶
          etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj j) :=
        { base := 𝟙 j.1.unop
          fiber := (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
            (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }
      (F.carrier.val.presheaf.map a_j.op (s.1 ((NatTrans.mapElements p.1.hom).obj j)) :
        (etaleSectionsFunctor (stackFiniteLocallyFree_pullback g F).carrier W).obj j)) ∈
      ModuleCat.sectionsSubmodule (etaleSectionsFunctor (stackFiniteLocallyFree_pullback g F).carrier W) := by
  -- Membership reduces to naturality: for k : j ⟶ j' in W.V.obj.Elements,
  -- F.map k (t j) = t j', with F.map k = P.map E'.op (modulo scalar factors) where
  -- E' := (map g).map (etaleElemHomToCoGroth W k), t j = P.map a_j.op (s.1 (p1 j)).
  -- By functoriality of P = F.carrier.val.presheaf.map and s.2, this reduces to the
  -- CoGrothendieck square hsq: E' ≫ a_j = a_{j'} ≫ E with E := etaleElemHomToCoGroth V
  -- (p1.map k); its fiber component is p.2.inv.as naturality.
  intro j j' k
  have hsq : (Pseudofunctor.CoGrothendieck.map g).map (etaleElemHomToCoGroth W k) ≫
      (show (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth W j) ⟶
          etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj j) from
        { base := 𝟙 j.1.unop
          fiber := (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
            (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }) =
    (show (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth W j') ⟶
          etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj j') from
        { base := 𝟙 j'.1.unop
          fiber := (p.2.inv.as.app ⟨j'.1⟩).toNatTrans.app (ULift.up (Discrete.mk j'.2)) ≫
            (X.toSchPseudofunctor.mapId ⟨j'.1⟩).inv.toNatTrans.app _ }) ≫
      etaleElemHomToCoGroth V ((NatTrans.mapElements p.1.hom).map k) := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
    · show (etaleElemHomToCoGroth W k).base ≫ 𝟙 (unop j.obj) =
          𝟙 (unop j'.obj) ≫ (etaleElemHomToCoGroth V ((NatTrans.mapElements p.1.hom).map k)).base
      have hb : (etaleElemHomToCoGroth W k).base = k.1.unop := rfl
      have hbV : (etaleElemHomToCoGroth V ((NatTrans.mapElements p.1.hom).map k)).base =
          k.1.unop := rfl
      rw [hb, hbV]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · cases j with | @mk T x =>
      cases j' with | @mk T' x' =>
      cases k with | mk u' hu' =>
      change T ⟶ T' at u'
      change W.V.obj.map u' x = x' at hu'
      subst hu'
      let F := X.toSchPseudofunctor
      let zT : F.obj ⟨T⟩ := (V.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (p.1.hom.app T x)))
      have hL0 := Pseudofunctor.CoGrothendieck.Hom.congr (Category.comp_id
        (show (⟨unop T', (F.map u'.toLoc).toFunctor.obj zT⟩ : F.CoGrothendieck) ⟶ ⟨unop T, zT⟩ from
          ⟨u'.unop, 𝟙 _⟩))
      have hL : (F.map u'.toLoc).toFunctor.map ((F.mapId ⟨T⟩).inv.toNatTrans.app zT) ≫
          (F.mapComp (𝟙 T).toLoc u'.toLoc).inv.toNatTrans.app zT = eqToHom (by simp) :=
        (Category.id_comp _).symm.trans (hL0.trans (Category.id_comp _))
      let zT' : F.obj ⟨T'⟩ := (V.v.app ⟨T'⟩).toFunctor.obj
        (ULift.up (Discrete.mk (p.1.hom.app T' (W.V.obj.map u' x))))
      let B : zT' ⟶ (F.map u'.toLoc).toFunctor.obj zT :=
        (etaleElemHomToCoGroth V ((NatTrans.mapElements p.1.hom).map
          (⟨u', rfl⟩ : (⟨x⟩ : W.V.obj.Elements) ⟶ ⟨W.V.obj.map u' x⟩))).fiber
      have hR0 := Pseudofunctor.CoGrothendieck.Hom.congr (Category.id_comp
        (show (⟨unop T', zT'⟩ : F.CoGrothendieck) ⟶ ⟨unop T, zT⟩ from ⟨u'.unop, B⟩))
      have hR : (F.mapId ⟨T'⟩).inv.toNatTrans.app zT' ≫
          (F.map (𝟙 T').toLoc).toFunctor.map B ≫
            (F.mapComp u'.toLoc (𝟙 T').toLoc).inv.toNatTrans.app zT = B ≫ eqToHom (by simp) :=
        hR0
      let A' := ((Pseudofunctor.CoGrothendieck.map g).map (etaleElemHomToCoGroth W
        (⟨u', rfl⟩ : (⟨x⟩ : W.V.obj.Elements) ⟶ ⟨W.V.obj.map u' x⟩))).fiber
      have hAW : (etaleElemHomToCoGroth W
            (⟨u', rfl⟩ : (⟨x⟩ : W.V.obj.Elements) ⟶ ⟨W.V.obj.map u' x⟩)).fiber =
          (W.v.naturality u'.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) :=
        (congrArg (· ≫ (W.v.naturality u'.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)))
          (CategoryTheory.Functor.map_id (W.v.app ⟨T'⟩).toFunctor _)).trans (Category.id_comp _)
      have hA'0 : A' = (g.app ⟨T'⟩).toFunctor.map
            ((W.v.naturality u'.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))) ≫
          (g.naturality u'.toLoc).hom.toNatTrans.app
            ((W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) := by
        show (g.app ⟨T'⟩).toFunctor.map ((etaleElemHomToCoGroth W
            (⟨u', rfl⟩ : (⟨x⟩ : W.V.obj.Elements) ⟶ ⟨W.V.obj.map u' x⟩)).fiber) ≫ _ = _
        rw [hAW]
        rfl
      have hA' : A' = ((Pseudofunctor.StrongTrans.vcomp W.v g).naturality u'.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk x)) := by
        rw [hA'0]
        erw [CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.comp_app,
          CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.comp_app]
        erw [CategoryTheory.Category.id_comp, CategoryTheory.Category.id_comp,
          CategoryTheory.Category.comp_id]
        rfl
      have hηnat' : ((Pseudofunctor.StrongTrans.vcomp W.v g).naturality u'.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk x)) ≫
          (F.map u'.toLoc).toFunctor.map
            ((p.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) =
        (p.2.inv.as.app ⟨T'⟩).toNatTrans.app
            (ULift.up (Discrete.mk (W.V.obj.map u' x))) ≫ B := by
        have h := congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
          (p.2.inv.as.naturality u'.toLoc).symm
        change ((Pseudofunctor.StrongTrans.vcomp W.v g).naturality u'.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk x)) ≫
            (F.map u'.toLoc).toFunctor.map
              ((p.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) =
          (p.2.inv.as.app ⟨T'⟩).toNatTrans.app
              (ULift.up (Discrete.mk (W.V.obj.map u' x))) ≫
            (((Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom p.1.hom) V.v).naturality u'.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk x))) at h
        refine h.trans ?_
        congr 1
        erw [CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.comp_app,
          CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.comp_app]
        erw [CategoryTheory.Category.id_comp, CategoryTheory.Category.id_comp,
          CategoryTheory.Category.comp_id]
        rfl
      change A' ≫ (F.map u'.toLoc).toFunctor.map
            (((p.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) ≫
              (F.mapId ⟨T⟩).inv.toNatTrans.app zT) ≫
          (F.mapComp (𝟙 T).toLoc u'.toLoc).inv.toNatTrans.app zT =
        ((((p.2.inv.as.app ⟨T'⟩).toNatTrans.app
              (ULift.up (Discrete.mk (W.V.obj.map u' x)))) ≫
            (F.mapId ⟨T'⟩).inv.toNatTrans.app zT') ≫
          (F.map (𝟙 T').toLoc).toFunctor.map B ≫
            (F.mapComp u'.toLoc (𝟙 T').toLoc).inv.toNatTrans.app zT) ≫ eqToHom _
      have hRHS : (((p.2.inv.as.app ⟨T'⟩).toNatTrans.app
              (ULift.up (Discrete.mk (W.V.obj.map u' x)))) ≫
            (F.mapId ⟨T'⟩).inv.toNatTrans.app zT') ≫
          (F.map (𝟙 T').toLoc).toFunctor.map B ≫
            (F.mapComp u'.toLoc (𝟙 T').toLoc).inv.toNatTrans.app zT =
        (p.2.inv.as.app ⟨T'⟩).toNatTrans.app
            (ULift.up (Discrete.mk (W.V.obj.map u' x))) ≫ B ≫ eqToHom (by simp) :=
        (Category.assoc _ _ _).trans (congrArg
          ((p.2.inv.as.app ⟨T'⟩).toNatTrans.app
            (ULift.up (Discrete.mk (W.V.obj.map u' x))) ≫ ·) hR)
      have hmap : (F.map u'.toLoc).toFunctor.map
            (((p.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) ≫
              (F.mapId ⟨T⟩).inv.toNatTrans.app zT) =
          (F.map u'.toLoc).toFunctor.map
              ((p.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) ≫
            (F.map u'.toLoc).toFunctor.map ((F.mapId ⟨T⟩).inv.toNatTrans.app zT) :=
        CategoryTheory.Functor.map_comp _ _ _
      have hLHS : A' ≫ (F.map u'.toLoc).toFunctor.map
              (((p.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) ≫
                (F.mapId ⟨T⟩).inv.toNatTrans.app zT) ≫
            (F.mapComp (𝟙 T).toLoc u'.toLoc).inv.toNatTrans.app zT =
          ((p.2.inv.as.app ⟨T'⟩).toNatTrans.app
              (ULift.up (Discrete.mk (W.V.obj.map u' x))) ≫ B) ≫ eqToHom (by simp) := by
        refine (congrArg (A' ≫ ·) ((congrArg (· ≫ _) hmap).trans
          ((Category.assoc _ _ _).trans
            (congrArg ((F.map u'.toLoc).toFunctor.map
              ((p.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) ≫ ·) hL)))).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        exact congrArg (· ≫ eqToHom _) ((congrArg (· ≫ _) hA').trans hηnat')
      refine hLHS.trans (Eq.trans ?_ (congrArg (· ≫ eqToHom _) hRHS).symm)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine congrArg ((p.2.inv.as.app ⟨T'⟩).toNatTrans.app
        (ULift.up (Discrete.mk (W.V.obj.map u' x))) ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (B ≫ ·) (eqToHom_trans _ _).symm

  -- Change the goal (defeq: etaleSectionsFunctor map + scalar factors + pushforward map)
  -- to the presheaf-map form.
  change F.carrier.val.presheaf.map ((Pseudofunctor.CoGrothendieck.map g).map
        (etaleElemHomToCoGroth W k)).op
      (F.carrier.val.presheaf.map (show (Pseudofunctor.CoGrothendieck.map g).obj
          (etaleElemToCoGroth W j) ⟶
          etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj j) from
        { base := 𝟙 j.1.unop
          fiber := (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
            (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }).op
        (s.1 ((NatTrans.mapElements p.1.hom).obj j))) =
    F.carrier.val.presheaf.map (show (Pseudofunctor.CoGrothendieck.map g).obj
        (etaleElemToCoGroth W j') ⟶
        etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj j') from
      { base := 𝟙 j'.1.unop
        fiber := (p.2.inv.as.app ⟨j'.1⟩).toNatTrans.app (ULift.up (Discrete.mk j'.2)) ≫
          (X.toSchPseudofunctor.mapId ⟨j'.1⟩).inv.toNatTrans.app _ }).op
      (s.1 ((NatTrans.mapElements p.1.hom).obj j'))
  -- Rewrite s.1 (p1 j') via s.2 as the V-site restriction of s.1 (p1 j).
  have hs : (ConcreteCategory.hom ((etaleSectionsFunctor F.carrier V ⋙ CategoryTheory.forget _).map
        ((NatTrans.mapElements p.1.hom).map k))) (s.1 ((NatTrans.mapElements p.1.hom).obj j)) =
      s.1 ((NatTrans.mapElements p.1.hom).obj j') := s.2 _
  rw [← hs]
  change F.carrier.val.presheaf.map ((Pseudofunctor.CoGrothendieck.map g).map
        (etaleElemHomToCoGroth W k)).op
      (F.carrier.val.presheaf.map (show (Pseudofunctor.CoGrothendieck.map g).obj
          (etaleElemToCoGroth W j) ⟶
          etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj j) from
        { base := 𝟙 j.1.unop
          fiber := (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
            (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }).op
        (s.1 ((NatTrans.mapElements p.1.hom).obj j))) =
    F.carrier.val.presheaf.map (show (Pseudofunctor.CoGrothendieck.map g).obj
        (etaleElemToCoGroth W j') ⟶
        etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj j') from
      { base := 𝟙 j'.1.unop
        fiber := (p.2.inv.as.app ⟨j'.1⟩).toNatTrans.app (ULift.up (Discrete.mk j'.2)) ≫
          (X.toSchPseudofunctor.mapId ⟨j'.1⟩).inv.toNatTrans.app _ }).op
      (F.carrier.val.presheaf.map (etaleElemHomToCoGroth V ((NatTrans.mapElements p.1.hom).map k)).op
        (s.1 ((NatTrans.mapElements p.1.hom).obj j)))
  -- Both sides are nested presheaf maps at s.1 (p1 j); convert each to a single map of a
  -- composite, then close by hsq.
  have hL : ∀ (y : F.carrier.val.obj (op (etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj j)))),
      F.carrier.val.presheaf.map ((Pseudofunctor.CoGrothendieck.map g).map
          (etaleElemHomToCoGroth W k)).op
        (F.carrier.val.presheaf.map (show (Pseudofunctor.CoGrothendieck.map g).obj
            (etaleElemToCoGroth W j) ⟶
            etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj j) from
          { base := 𝟙 j.1.unop
            fiber := (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
              (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }).op y) =
      F.carrier.val.presheaf.map (((Pseudofunctor.CoGrothendieck.map g).map
          (etaleElemHomToCoGroth W k) ≫
          (show (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth W j) ⟶
              etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj j) from
            { base := 𝟙 j.1.unop
              fiber := (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
                (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ })).op) y := by
    intro y
    rw [CategoryTheory.op_comp, CategoryTheory.Functor.map_comp, CategoryTheory.hom_comp]
    rfl
  have hR : ∀ (y : F.carrier.val.obj (op (etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj j)))),
      F.carrier.val.presheaf.map (show (Pseudofunctor.CoGrothendieck.map g).obj
          (etaleElemToCoGroth W j') ⟶
          etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj j') from
        { base := 𝟙 j'.1.unop
          fiber := (p.2.inv.as.app ⟨j'.1⟩).toNatTrans.app (ULift.up (Discrete.mk j'.2)) ≫
            (X.toSchPseudofunctor.mapId ⟨j'.1⟩).inv.toNatTrans.app _ }).op
        (F.carrier.val.presheaf.map (etaleElemHomToCoGroth V ((NatTrans.mapElements p.1.hom).map k)).op y) =
      F.carrier.val.presheaf.map (((show (Pseudofunctor.CoGrothendieck.map g).obj
            (etaleElemToCoGroth W j') ⟶
            etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj j') from
          { base := 𝟙 j'.1.unop
            fiber := (p.2.inv.as.app ⟨j'.1⟩).toNatTrans.app (ULift.up (Discrete.mk j'.2)) ≫
              (X.toSchPseudofunctor.mapId ⟨j'.1⟩).inv.toNatTrans.app _ }) ≫
          etaleElemHomToCoGroth V ((NatTrans.mapElements p.1.hom).map k)).op) y := by
    intro y
    rw [CategoryTheory.op_comp, CategoryTheory.Functor.map_comp, CategoryTheory.hom_comp]
    rfl
  exact (hL _).trans ((congrArg
    (F.carrier.val.presheaf.map · (s.1 ((NatTrans.mapElements p.1.hom).obj j)))
    (congrArg Quiver.Hom.op hsq)).trans (hR _).symm)

end StackTautological

section StackTautological

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)

/-- Pullback of an étale global section `s` of `F` on `V` along a section pair `p` on `W`,
landing in `ModuleCat.sectionsSubmodule (etaleSectionsFunctor (stackFiniteLocallyFree_pullback g F).carrier W)`. -/
def stackFiniteLocallyFree_etalePullbackSection {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V))
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)) :
    ModuleCat.sectionsSubmodule (etaleSectionsFunctor (stackFiniteLocallyFree_pullback g F).carrier W) :=
  ⟨fun j =>
      let a_j : (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth W j) ⟶
          etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj j) :=
        { base := 𝟙 j.1.unop
          fiber := (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
            (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }
      F.carrier.val.presheaf.map a_j.op (s.1 ((NatTrans.mapElements p.1.hom).obj j)),
    fun {_ _} a => stackFiniteLocallyFree_etalePullbackSection_compat g hX hX' F V s W p a⟩

/-- The value of a pulled-back compatible section at a scheme point is the pullback of the
original section along the big-site arrow induced by the section pair. -/
theorem stackFiniteLocallyFree_etalePullbackSection_apply {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V))
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)) (j : W.V.obj.Elements) :
    (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V s W p).1 j =
      F.carrier.val.presheaf.map
        (show (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth W j) ⟶
            etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj j) from
          { base := 𝟙 j.1.unop
            fiber := (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
              (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }).op
        (s.1 ((NatTrans.mapElements p.1.hom).obj j)) := by
  show F.carrier.val.presheaf.map
      (show (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth W j) ⟶
          etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj j) from
        { base := 𝟙 j.1.unop
          fiber := (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
            (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }).op
      (s.1 ((NatTrans.mapElements p.1.hom).obj j)) =
    F.carrier.val.presheaf.map
      (show (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth W j) ⟶
          etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj j) from
        { base := 𝟙 j.1.unop
          fiber := (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
            (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }).op
      (s.1 ((NatTrans.mapElements p.1.hom).obj j))
  rfl

end StackTautological

section StackTautological

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)

/-- Naturality in `W` of the section-pair sheaf morphism induced by `stackFiniteLocallyFree_etalePullbackSection`. -/
theorem stackFiniteLocallyFree_etalePullbackDirImg_naturality {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V))
    {W W' : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ} (f : W ⟶ W') :
    let F' := stackFiniteLocallyFree_pullback g F
    let M' : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)) :=
      (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
        (stackFiniteLocallyFree_toEtale F')
    ((sectionPairFunctor g hX hX').obj V).obj.map f ≫
        TypeCat.ofHom (fun p =>
          cast (restrictScalars_etale_obj_eq hX' F' W').symm
            (stackFiniteLocallyFree_toEtaleSection F' W'
              (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V s W'.unop p))) =
      TypeCat.ofHom (fun p =>
          cast (restrictScalars_etale_obj_eq hX' F' W).symm
            (stackFiniteLocallyFree_toEtaleSection F' W
              (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V s W.unop p))) ≫
        ((SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj M').obj.map f := by
  have hsec : ∀ p : ((sectionPairFunctor g hX hX').obj V).obj.obj W,
      stackFiniteLocallyFree_etalePullbackSection g hX hX' F V s W'.unop
          (((sectionPairFunctor g hX hX').obj V).obj.map f p) =
        (stackFiniteLocallyFree_etalePresheaf
          (stackFiniteLocallyFree_pullback g F).carrier).map f
          (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V s W.unop p) := by
    intro p
    apply Subtype.ext
    funext j
    set a' : (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth W'.unop j) ⟶
        etaleElemToCoGroth V ((NatTrans.mapElements
          (((sectionPairFunctor g hX hX').obj V).obj.map f p).1.hom).obj j) :=
      { base := 𝟙 j.1.unop
        fiber := ((((sectionPairFunctor g hX hX').obj V).obj.map f p).2.inv.as.app ⟨j.1⟩).toNatTrans.app
            (ULift.up (Discrete.mk j.2)) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ } with ha'
    set ak : (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth W.unop
          ((NatTrans.mapElements f.unop.φ.hom).obj j)) ⟶
        etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
          ((NatTrans.mapElements f.unop.φ.hom).obj j)) :=
      { base := 𝟙 ((NatTrans.mapElements f.unop.φ.hom).obj j).1.unop
        fiber := (p.2.inv.as.app ⟨((NatTrans.mapElements f.unop.φ.hom).obj j).1⟩).toNatTrans.app
            (ULift.up (Discrete.mk ((NatTrans.mapElements f.unop.φ.hom).obj j).2)) ≫
          (X.toSchPseudofunctor.mapId ⟨((NatTrans.mapElements f.unop.φ.hom).obj j).1⟩).inv.toNatTrans.app _ } with hak
    show F.carrier.val.presheaf.map a'.op
        (s.1 ((NatTrans.mapElements (((sectionPairFunctor g hX hX').obj V).obj.map f p).1.hom).obj j)) =
      (stackFiniteLocallyFree_pullback g F).carrier.val.presheaf.map (etaleSiteHomToCoGroth f.unop j).op
        (F.carrier.val.presheaf.map ak.op
          (s.1 ((NatTrans.mapElements p.1.hom).obj ((NatTrans.mapElements f.unop.φ.hom).obj j))))
    have hpres : ∀ {u v : X'.toSchPseudofunctor.CoGrothendieck} (ψ : u ⟶ v),
        (stackFiniteLocallyFree_pullback g F).carrier.val.presheaf.map ψ.op =
          F.carrier.val.presheaf.map ((Pseudofunctor.CoGrothendieck.map g).map ψ).op := by
      intro u v ψ
      rfl
    rw [hpres]
    have hcomp2 : F.carrier.val.presheaf.map
          ((Pseudofunctor.CoGrothendieck.map g).map (etaleSiteHomToCoGroth f.unop j)).op
        (F.carrier.val.presheaf.map ak.op
          (s.1 ((NatTrans.mapElements p.1.hom).obj ((NatTrans.mapElements f.unop.φ.hom).obj j)))) =
      F.carrier.val.presheaf.map
        (((Pseudofunctor.CoGrothendieck.map g).map (etaleSiteHomToCoGroth f.unop j) ≫ ak)).op
        (s.1 ((NatTrans.mapElements p.1.hom).obj ((NatTrans.mapElements f.unop.φ.hom).obj j))) := by
      have h := ConcreteCategory.congr_hom
        (F.carrier.val.presheaf.map_comp ak.op
          ((Pseudofunctor.CoGrothendieck.map g).map (etaleSiteHomToCoGroth f.unop j)).op)
        (s.1 ((NatTrans.mapElements p.1.hom).obj ((NatTrans.mapElements f.unop.φ.hom).obj j)))
      exact h.symm
    have hsquare : a' = (Pseudofunctor.CoGrothendieck.map g).map (etaleSiteHomToCoGroth f.unop j) ≫ ak := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
      have hf' : a'.fiber =
          ((((sectionPairFunctor g hX hX').obj V).obj.map f p).2.inv.as.app ⟨j.1⟩).toNatTrans.app
            (ULift.up (Discrete.mk j.2)) ≫
            (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ := rfl
      have hfk : ak.fiber =
          (p.2.inv.as.app ⟨((NatTrans.mapElements f.unop.φ.hom).obj j).1⟩).toNatTrans.app
            (ULift.up (Discrete.mk ((NatTrans.mapElements f.unop.φ.hom).obj j).2)) ≫
            (X.toSchPseudofunctor.mapId ⟨((NatTrans.mapElements f.unop.φ.hom).obj j).1⟩).inv.toNatTrans.app _ := rfl
      have hfsite : (etaleSiteHomToCoGroth f.unop j).fiber =
          (f.unop.α j.1 j.2).hom ≫ (X'.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ := rfl
      have hη' : ((((sectionPairFunctor g hX hX').obj V).obj.map f p).2.inv.as.app ⟨j.1⟩).toNatTrans.app
            (ULift.up (Discrete.mk j.2)) =
          (g.app ⟨j.1⟩).toFunctor.map (f.unop.α j.1 j.2).hom ≫
            (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
              (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))) := rfl
      rw [hf', hη']
      simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
        Pseudofunctor.CoGrothendieck.map_map_fiber, hfsite, hfk]
      show ((g.app ⟨j.1⟩).toFunctor.map (f.unop.α j.1 j.2).hom ≫
            (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
              (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2)))) ≫
            (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ =
          (((g.app ⟨j.1⟩).toFunctor.map ((f.unop.α j.1 j.2).hom ≫
              (X'.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _) ≫
            (g.naturality (𝟙 j.1.unop).op.toLoc).hom.toNatTrans.app _) ≫
            ((X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.map
              ((p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
                  (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))) ≫
                (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _) ≫
            (X.toSchPseudofunctor.mapComp (𝟙 j.1.unop).op.toLoc
              (𝟙 j.1.unop).op.toLoc).inv.toNatTrans.app _)) ≫ eqToHom _
      have hgnat := Pseudofunctor.StrongTrans.naturality_id_hom_app g ⟨j.1⟩
        ((W.unop.v.app ⟨j.1⟩).toFunctor.obj
          (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))))
      have hinv : (X'.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((W.unop.v.app ⟨j.1⟩).toFunctor.obj
              (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2)))) ≫
          (X'.toSchPseudofunctor.mapId ⟨j.1⟩).hom.toNatTrans.app
            ((W.unop.v.app ⟨j.1⟩).toFunctor.obj
              (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2)))) = 𝟙 _ :=
        congrArg (fun τ => τ.toNatTrans.app
          ((W.unop.v.app ⟨j.1⟩).toFunctor.obj
            (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2)))))
          (X'.toSchPseudofunctor.mapId ⟨j.1⟩).inv_hom_id
      have hψ : (g.app ⟨j.1⟩).toFunctor.map ((f.unop.α j.1 j.2).hom ≫
            (X'.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _) ≫
          (g.naturality (𝟙 j.1.unop).op.toLoc).hom.toNatTrans.app _ =
        (g.app ⟨j.1⟩).toFunctor.map (f.unop.α j.1 j.2).hom ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ := by
        simp [hgnat, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
        rw [Category.assoc, hinv]
        simp
      have hηnat : (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((g.app ⟨j.1⟩).toFunctor.obj
              ((W.unop.v.app ⟨j.1⟩).toFunctor.obj
                (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))))) ≫
          (X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.map
            ((p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
                (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))) ≫
              (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
                ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                  ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber)) =
        ((p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
            (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber)) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.obj
              ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber)) :=
        ((X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.naturality
          ((p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
              (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))) ≫
            (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
              ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber))).symm
      have hηnat2 : (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.obj
              ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber)) =
        (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) ≫
          (X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.map
            ((X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
              ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber)) :=
        (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.naturality
          ((X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber))
      have hcompX : (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) ≫
          (X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.map
            ((X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
              ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber)) ≫
          (X.toSchPseudofunctor.mapComp (𝟙 j.1.unop).op.toLoc
            (𝟙 j.1.unop).op.toLoc).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) =
        (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) ≫ eqToHom (by simp) := by
        have h0 := Pseudofunctor.CoGrothendieck.Hom.congr
          (Category.id_comp (𝟙 (etaleElemToCoGroth V
            ((NatTrans.mapElements p.1.hom).obj ((NatTrans.mapElements f.unop.φ.hom).obj j)))))
        exact h0
      have hηnat' : (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((g.app ⟨j.1⟩).toFunctor.obj
              ((W.unop.v.app ⟨j.1⟩).toFunctor.obj
                (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))))) ≫
          (X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.map
            ((p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
                (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))) ≫
              (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
                ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                  ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber)) ≫
          (X.toSchPseudofunctor.mapComp (𝟙 j.1.unop).op.toLoc
            (𝟙 j.1.unop).op.toLoc).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) =
        ((p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
            (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber)) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.obj
              ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber)) ≫
          (X.toSchPseudofunctor.mapComp (𝟙 j.1.unop).op.toLoc
            (𝟙 j.1.unop).op.toLoc).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) := by
        exact (Category.assoc _ _ _).symm.trans ((congrArg (·≫ _) hηnat).trans (Category.assoc _ _ _))
      have hηnat2c : (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.obj
              ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber)) ≫
          (X.toSchPseudofunctor.mapComp (𝟙 j.1.unop).op.toLoc
            (𝟙 j.1.unop).op.toLoc).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) =
        (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) ≫
          (X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.map
            ((X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
              ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber)) ≫
          (X.toSchPseudofunctor.mapComp (𝟙 j.1.unop).op.toLoc
            (𝟙 j.1.unop).op.toLoc).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) := by
        exact (Category.assoc _ _ _).symm.trans ((congrArg (·≫ _) hηnat2).trans (Category.assoc _ _ _))
      have hηnat2' : ((p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
              (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))) ≫
            (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
              ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber)) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.obj
              ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber)) ≫
          (X.toSchPseudofunctor.mapComp (𝟙 j.1.unop).op.toLoc
            (𝟙 j.1.unop).op.toLoc).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) =
        (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
            (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) ≫
          (X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.map
            ((X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
              ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber)) ≫
          (X.toSchPseudofunctor.mapComp (𝟙 j.1.unop).op.toLoc
            (𝟙 j.1.unop).op.toLoc).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) := by
        exact (Category.assoc _ _ _).trans
          (congrArg ((p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
            (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))) ≫ ·) hηnat2c)
      have stepA : ((g.app ⟨j.1⟩).toFunctor.map (f.unop.α j.1 j.2).hom ≫
            (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
              ((g.app ⟨j.1⟩).toFunctor.obj
                ((W.unop.v.app ⟨j.1⟩).toFunctor.obj
                  (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2)))))) ≫
          ((X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.map
            ((p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
                (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))) ≫
              (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
                ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                  ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber)) ≫
          (X.toSchPseudofunctor.mapComp (𝟙 j.1.unop).op.toLoc
            (𝟙 j.1.unop).op.toLoc).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber)) =
        (g.app ⟨j.1⟩).toFunctor.map (f.unop.α j.1 j.2).hom ≫
          (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
            (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) ≫ eqToHom (by simp) := by
        simp only [Category.assoc, hηnat', hηnat2']
        exact congrArg (fun t => (g.app ⟨j.1⟩).toFunctor.map (f.unop.α j.1 j.2).hom ≫
          (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
            (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))) ≫ t) hcompX
      have hsmall : (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) =
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) ≫
            (eqToHom (by simp) :
              (X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.obj
                  ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                    ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) ⟶
                (X.toSchPseudofunctor.map
                  ((𝟙 j.1.unop).op.toLoc ≫ (𝟙 j.1.unop).op.toLoc)).toFunctor.obj
                  ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                    ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber)) ≫ eqToHom (by simp) := by
        exact (Category.comp_id _).symm.trans (congrArg (_≫·) ((eqToHom_refl _ _).symm.trans (eqToHom_trans _ _).symm))
      rw [hψ]
      have hfin : ((g.app ⟨j.1⟩).toFunctor.map (f.unop.α j.1 j.2).hom ≫
            (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
              (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2)))) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
              ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) =
        ((g.app ⟨j.1⟩).toFunctor.map (f.unop.α j.1 j.2).hom ≫
            (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
              (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))) ≫
            (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
              ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) ≫ (eqToHom (by simp) :
              (X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.obj
                  ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                    ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) ⟶
                (X.toSchPseudofunctor.map
                  ((𝟙 j.1.unop).op.toLoc ≫ (𝟙 j.1.unop).op.toLoc)).toFunctor.obj
                  ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                    ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber))) ≫
          eqToHom (by simp) := by
        calc ((g.app ⟨j.1⟩).toFunctor.map (f.unop.α j.1 j.2).hom ≫
              (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
                (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2)))) ≫
            (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
              ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber)
            = ((g.app ⟨j.1⟩).toFunctor.map (f.unop.α j.1 j.2).hom ≫
              (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
                (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2)))) ≫
              ((X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
                ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                  ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) ≫ eqToHom _ ≫ eqToHom _) :=
            congrArg (((g.app ⟨j.1⟩).toFunctor.map (f.unop.α j.1 j.2).hom ≫
              (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
                (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))))≫·) hsmall
          _ = (g.app ⟨j.1⟩).toFunctor.map (f.unop.α j.1 j.2).hom ≫
              ((p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
                (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))) ≫
              ((X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
                ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                  ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) ≫ eqToHom _ ≫ eqToHom _)) :=
            Category.assoc _ _ _
          _ = (g.app ⟨j.1⟩).toFunctor.map (f.unop.α j.1 j.2).hom ≫
              ((p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
                (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))) ≫
              (((X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
                ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                  ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) ≫ eqToHom _) ≫ eqToHom _)) :=
            congrArg ((g.app ⟨j.1⟩).toFunctor.map (f.unop.α j.1 j.2).hom ≫ ·)
              (congrArg ((p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
                (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))) ≫ ·)
                (Category.assoc _ _ _).symm)
          _ = ((g.app ⟨j.1⟩).toFunctor.map (f.unop.α j.1 j.2).hom ≫
              ((p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
                (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))) ≫
              ((X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
                ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                  ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) ≫ eqToHom _))) ≫ eqToHom _ :=
            (congrArg ((g.app ⟨j.1⟩).toFunctor.map (f.unop.α j.1 j.2).hom ≫ ·)
              (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
          _ = ((g.app ⟨j.1⟩).toFunctor.map (f.unop.α j.1 j.2).hom ≫
              (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app
                (ULift.up (Discrete.mk (f.unop.φ.hom.app j.1 j.2))) ≫
              (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
                ((etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj
                  ((NatTrans.mapElements f.unop.φ.hom).obj j))).fiber) ≫ eqToHom _) ≫
              eqToHom _ :=
            rfl
      exact hfin.trans (congrArg (·≫eqToHom _) stepA).symm
    exact (congrArg
      (fun a => F.carrier.val.presheaf.map a.op
        (s.1 ((NatTrans.mapElements p.1.hom).obj ((NatTrans.mapElements f.unop.φ.hom).obj j))))
      hsquare).trans hcomp2.symm
  have hpoint : ∀ p : ((sectionPairFunctor g hX hX').obj V).obj.obj W,
      cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g F) W').symm
          (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback g F) W'
            (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V s W'.unop
              (((sectionPairFunctor g hX hX').obj V).obj.map f p))) =
        ((SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
            (stackFiniteLocallyFree_toEtale
              (stackFiniteLocallyFree_pullback g F)))).obj.map f
          (cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g F) W).symm
            (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback g F) W
              (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V s W.unop p))) := by
    intro p
    have hnat := stackFiniteLocallyFree_toEtaleSection_naturality
      (stackFiniteLocallyFree_pullback g F) f
      (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V s W.unop p)
    rw [hsec p]
    exact hnat
  ext p
  exact hpoint p

end StackTautological

section StackTautological

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)

/-- Component function on `V` of `stackFiniteLocallyFree_etalePullbackPreMap`. -/
def stackFiniteLocallyFree_etalePullbackAppFun {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X)
    (V : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
    (s : (stackFiniteLocallyFree_etalePresheaf F.carrier).obj V) :
    let g_et := inducedEtaleRingedToposMorphism g hX hX'
    let M' : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)) :=
      (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g F))
    let N : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars (structureSheafComparison X).inv).obj
        ((Sheaf.moduleDirectImage g_et).obj M')
    ((PresheafOfModules.pushforward (F := 𝟭 _)
      (toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat))).obj
      ((PresheafOfModules.restrictScalars (𝟙 (structureSheaf X.toSchPseudofunctor).obj)).obj N.val)).obj V :=
  let F' := stackFiniteLocallyFree_pullback g F
  let M' : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)) :=
    (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
      (stackFiniteLocallyFree_toEtale F')
  cast (inducedEtaleDirectImage_obj_eq g hX hX' M' V).symm
    ⟨{ app := fun W => TypeCat.ofHom (fun p =>
          cast (restrictScalars_etale_obj_eq hX' F' W).symm
            (stackFiniteLocallyFree_toEtaleSection F' W
              (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V.unop s W.unop p)))
       naturality := fun {_ _} f =>
          stackFiniteLocallyFree_etalePullbackDirImg_naturality g hX hX' F V.unop s f }⟩

end StackTautological

section EtalePullbackLawsAux

/-- Component of `stackFiniteLocallyFree_etalePullbackAppFun` at a section pair, cast to the
small étale restriction. -/
private theorem stackFiniteLocallyFree_etalePullbackApp_cast_aux {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : StackFiniteLocallyFreeModule X)
    (V : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
    (s : (stackFiniteLocallyFree_etalePresheaf M.carrier).obj V)
    (W : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ)
    (p : ((sectionPairFunctor g hX hX').obj V.unop).obj.obj W) :
    cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) W)
        ((ConcreteCategory.hom ((stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V
          s).hom.app W)).toFun p) =
      stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback g M) W
        (stackFiniteLocallyFree_etalePullbackSection g hX hX' M V.unop s W.unop p) := by
  rfl

/-- Addition of `stackFiniteLocallyFree_etalePullbackAppFun` components, at a section pair. -/
private theorem stackFiniteLocallyFree_etalePullbackAddApp_aux {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : StackFiniteLocallyFreeModule X)
    (V : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
    (x y : (stackFiniteLocallyFree_etalePresheaf M.carrier).obj V)
    (W : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ)
    (p : ((sectionPairFunctor g hX hX').obj V.unop).obj.obj W) :
    cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) W)
        ((ConcreteCategory.hom
          ((stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V x +
            stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V y).hom.app W)).toFun p) =
      cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) W)
          ((ConcreteCategory.hom
            ((stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V x).hom.app W)).toFun p) +
        cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) W)
          ((ConcreteCategory.hom
            ((stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V y).hom.app W)).toFun p) := by
  let φ := inducedEtaleRingedToposMorphism g hX hX'
  letI : Limits.PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
    φ.geometric.adj.rightAdjoint_preservesLimits
  letI : Limits.PreservesFiniteProducts φ.geometric.R := inferInstance
  let M' : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)) :=
    (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M))
  let Sx := structureSheafCommRing X'.toSchPseudofunctor
  let T := (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf Sx) ⋙
    sheafCompose (etaleTopology X'.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj M'
  let hXadd := CategoryTheory.Sheaf.moduleSheafAdditiveObject Sx M'
  let hF := @CategoryTheory.Functor.Monoidal.ofChosenFiniteProducts _ _ _ _ _ _
    φ.geometric.R inferInstance
  let hY : AddGrpObj (φ.geometric.R.obj T) :=
    @CategoryTheory.Functor.addGrpObjObj _ _ _ _ _ _ φ.geometric.R hF T hXadd
  have hadd := CategoryTheory.Sheaf.moduleDirectImage_add_app φ M' V inferInstance
  letI : φ.geometric.R.Monoidal := hF
  have hμ_app : ∀ {V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {W' : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ}
      (x y : ((sectionPairFunctor g hX hX').obj V') ⟶ T)
      (p : ((sectionPairFunctor g hX hX').obj V').obj.obj W'),
      (ConcreteCategory.hom (((hF.μ T T).hom.app (Opposite.op V') (x, y)).hom.app W')).toFun p =
        ((ConcreteCategory.hom (x.hom.app W')).toFun p, (ConcreteCategory.hom (y.hom.app W')).toFun p) := by
    intro V' W' x y p
    have hfst := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
        (CategoryTheory.Functor.Monoidal.μ_fst φ.geometric.R T T)) (Opposite.op V'))
      ((x, y) : (φ.geometric.R.obj T).obj.obj (Opposite.op V') ×
        (φ.geometric.R.obj T).obj.obj (Opposite.op V'))
    have hsnd := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
        (CategoryTheory.Functor.Monoidal.μ_snd φ.geometric.R T T)) (Opposite.op V'))
      ((x, y) : (φ.geometric.R.obj T).obj.obj (Opposite.op V') ×
        (φ.geometric.R.obj T).obj.obj (Opposite.op V'))
    have hfst' : ((ConcreteCategory.hom (((hF.μ T T).hom.app (Opposite.op V') (x, y)).hom.app W')).toFun p).1 =
        (ConcreteCategory.hom (x.hom.app W')).toFun p :=
      ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hfst) W') p
    have hsnd' : ((ConcreteCategory.hom (((hF.μ T T).hom.app (Opposite.op V') (x, y)).hom.app W')).toFun p).2 =
        (ConcreteCategory.hom (y.hom.app W')).toFun p :=
      ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hsnd) W') p
    exact Prod.ext hfst' hsnd'
  have hpush : hY.toAddMonObj.add =
      hF.μ T T ≫ φ.geometric.R.map hXadd.toAddMonObj.add := rfl
  show cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) W)
      ((ConcreteCategory.hom ((stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V x +
        stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V y :
        ((CategoryTheory.Sheaf.moduleDirectImage φ).obj M').val.obj V).hom.app W)).toFun p) =
    cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) W)
        ((ConcreteCategory.hom ((stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V x).hom.app W)).toFun p) +
      cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) W)
        ((ConcreteCategory.hom ((stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V y).hom.app W)).toFun p)
  have haddAB := hadd (stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V x)
    (stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V y)
  have hcomp : cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) W)
        ((ConcreteCategory.hom ((hY.toAddMonObj.add.hom.app V
          ((stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V x :
            (sectionPairFunctor g hX hX').obj V.unop ⟶ T),
            (stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V y :
            (sectionPairFunctor g hX hX').obj V.unop ⟶ T))).hom.app W)).toFun p) =
      cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) W)
          ((ConcreteCategory.hom ((stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V x).hom.app W)).toFun p) +
        cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) W)
          ((ConcreteCategory.hom ((stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V y).hom.app W)).toFun p) := by
    rw [hpush]
    change cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) W)
        ((hXadd.toAddMonObj.add.hom.app W)
          ((ConcreteCategory.hom (((hF.μ T T).hom.app V
            ((stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V x :
              (sectionPairFunctor g hX hX').obj V.unop ⟶ T),
              (stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V y :
              (sectionPairFunctor g hX hX').obj V.unop ⟶ T))).hom.app W)).toFun p)) = _
    exact (congrArg (fun t => cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) W) ((hXadd.toAddMonObj.add.hom.app W) t)) (hμ_app _ _ p)).trans rfl
  refine Eq.trans (congrArg (fun z => cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) W) ((ConcreteCategory.hom (z.hom.app W)).toFun p)) haddAB) ?_
  exact hcomp

/-- Scalar-linearity of `stackFiniteLocallyFree_etalePullbackAppFun` components, at a section
pair. -/
private theorem stackFiniteLocallyFree_etalePullbackSmulApp_aux {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : StackFiniteLocallyFreeModule X)
    (V : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
    (r : (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat).obj V)
    (x : (stackFiniteLocallyFree_etalePresheaf M.carrier).obj V)
    (W : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ)
    (p : ((sectionPairFunctor g hX hX').obj V.unop).obj.obj W)
    (rg : globalFunctions W.unop.V.obj)
    (hrg : ∀ j, rg.1 j = r.1 ((NatTrans.mapElements p.1.hom).obj j)) :
    cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) W)
        ((ConcreteCategory.hom
          ((r • stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V x).hom.app W)).toFun p) =
      @HSMul.hSMul ((structureSheaf X'.toSchPseudofunctor).obj.obj W)
        ((stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M)).val.obj W) _ _
        (((toSheafify (etaleTopology X'.toSchPseudofunctor)
          (structurePresheaf X'.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app W).hom rg)
        (cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) W)
          ((ConcreteCategory.hom
            ((stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V x).hom.app W)).toFun p)) := by
  cases rg with | mk f hf =>
  have hf0 : f = fun j => r.1 ((NatTrans.mapElements p.1.hom).obj j) := funext hrg
  subst hf0
  let φ := inducedEtaleRingedToposMorphism g hX hX'
  letI : Limits.PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
    φ.geometric.adj.rightAdjoint_preservesLimits
  letI : Limits.PreservesFiniteProducts φ.geometric.R := inferInstance
  letI : @BraidedCategory (Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf (etaleTopology X'.toSchPseudofunctor) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : φ.geometric.R.Braided :=
    CategoryTheory.Functor.Braided.ofChosenFiniteProducts φ.geometric.R
  let M' : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)) :=
    (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M))
  let Sx := structureSheafCommRing X'.toSchPseudofunctor
  let SR := (sheafCompose (etaleTopology X'.toSchPseudofunctor)
    (forget CommRingCat.{u + 1})).obj Sx
  let T := (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf Sx) ⋙
    sheafCompose (etaleTopology X'.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj M'
  let hF := @CategoryTheory.Functor.Monoidal.ofChosenFiniteProducts _ _ _ _ _ _
    φ.geometric.R inferInstance
  letI : φ.geometric.R.Monoidal := hF
  have hμ_app : ∀ {V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {W' : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ}
      (x : ((sectionPairFunctor g hX hX').obj V') ⟶ SR)
      (y : ((sectionPairFunctor g hX hX').obj V') ⟶ T)
      (p : ((sectionPairFunctor g hX hX').obj V').obj.obj W'),
      (ConcreteCategory.hom (((hF.μ SR T).hom.app (Opposite.op V') (x, y)).hom.app W')).toFun p =
        ((ConcreteCategory.hom (x.hom.app W')).toFun p, (ConcreteCategory.hom (y.hom.app W')).toFun p) := by
    intro V' W' x y p
    have hfst := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
        (CategoryTheory.Functor.Monoidal.μ_fst φ.geometric.R SR T)) (Opposite.op V'))
      ((x, y) : (φ.geometric.R.obj SR).obj.obj (Opposite.op V') ×
        (φ.geometric.R.obj T).obj.obj (Opposite.op V'))
    have hsnd := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
        (CategoryTheory.Functor.Monoidal.μ_snd φ.geometric.R SR T)) (Opposite.op V'))
      ((x, y) : (φ.geometric.R.obj SR).obj.obj (Opposite.op V') ×
        (φ.geometric.R.obj T).obj.obj (Opposite.op V'))
    have hfst' : ((ConcreteCategory.hom (((hF.μ SR T).hom.app (Opposite.op V') (x, y)).hom.app W')).toFun p).1 =
        (ConcreteCategory.hom (x.hom.app W')).toFun p :=
      ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hfst) W') p
    have hsnd' : ((ConcreteCategory.hom (((hF.μ SR T).hom.app (Opposite.op V') (x, y)).hom.app W')).toFun p).2 =
        (ConcreteCategory.hom (y.hom.app W')).toFun p :=
      ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hsnd) W') p
    exact Prod.ext hfst' hsnd'
  let r' : (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)).obj.obj V :=
    (structureSheafComparison X).inv.hom.app V
      (((toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app V).hom r)
  have hrV : r' = ((toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor)).app V).hom r := by
    have hir : ∀ y : ((structurePresheaf X.toSchPseudofunctor ⋙
        forget₂ CommRingCat RingCat).obj V),
        ((CategoryTheory.isoSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf_isSheaf X)).inv.app V
          (((toSheafify (etaleTopology X.toSchPseudofunctor)
            (structurePresheaf X.toSchPseudofunctor ⋙
              forget₂ CommRingCat RingCat)).app V).hom y)) = y := by
      intro y
      have h := congrArg (fun m => (ConcreteCategory.hom (m.app V)).toFun y)
          (CategoryTheory.isoSheafify (etaleTopology X.toSchPseudofunctor)
            (structurePresheaf_isSheaf X)).hom_inv_id
      rw [CategoryTheory.isoSheafify_hom] at h
      exact h
    have hic : ∀ y : ((structurePresheaf X.toSchPseudofunctor ⋙
        forget₂ CommRingCat RingCat).obj V),
        ((((CategoryTheory.Functor.whiskeringRight _ _ _).obj
            (forget₂ CommRingCat RingCat)).mapIso
          (CategoryTheory.isoSheafify (etaleTopology X.toSchPseudofunctor)
            (Presheaf.isSheaf_of_isSheaf_comp _ _ _
              (structurePresheaf_isSheaf X)))).hom.app V y) =
          ((toSheafify (etaleTopology X.toSchPseudofunctor)
            (structurePresheaf X.toSchPseudofunctor)).app V).hom y := by
      intro y
      change ((((CategoryTheory.Functor.whiskeringRight _ _ _).obj
            (forget₂ CommRingCat RingCat)).map
          (CategoryTheory.isoSheafify (etaleTopology X.toSchPseudofunctor)
            (Presheaf.isSheaf_of_isSheaf_comp _ _ _
              (structurePresheaf_isSheaf X))).hom).app V y) = _
      rw [CategoryTheory.isoSheafify_hom]
      rfl
    show ((structureSheafComparison X).inv.hom.app V
        (((toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app V).hom r)) = _
    change ((((CategoryTheory.Functor.whiskeringRight _ _ _).obj
          (forget₂ CommRingCat RingCat)).mapIso
        (CategoryTheory.isoSheafify (etaleTopology X.toSchPseudofunctor)
          (Presheaf.isSheaf_of_isSheaf_comp _ _ _
            (structurePresheaf_isSheaf X)))).hom.app V
      ((CategoryTheory.isoSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf_isSheaf X)).inv.app V
        (((toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app V).hom r))) = _
    rw [hir, hic]
  let s : ((Sheaf.ringedDirectImage φ.geometric).obj Sx).obj.obj V :=
    (RingCat.Hom.hom
      (((sheafCompose (etaleTopology X.toSchPseudofunctor)
        (forget₂ CommRingCat RingCat.{u + 1})).map
        (((CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          φ.geometric).homEquiv (structureSheafCommRing X.toSchPseudofunctor) Sx)
          φ.structureMap)).hom.app V)) r'
  obtain ⟨η', hη'def, hη'app⟩ : ∃ η' : structurePresheaf X.toSchPseudofunctor ⟶
      (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
        ((Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism g hX hX')).obj
          (structureSheafCommRing X'.toSchPseudofunctor)),
      structureSheafRingMap g hX hX' =
        ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
          CommRingCat.{u + 1}).homEquiv _ _).symm η' ∧
      ∀ (x : (structurePresheaf X.toSchPseudofunctor).obj V)
        (W' : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ)
        (p' : ((sectionPairFunctor g hX hX').obj V.unop).obj.obj W'),
        (ConcreteCategory.hom ((η'.app V x).hom.app W')).toFun p' =
          ((sheafificationAdjunction (etaleTopology X'.toSchPseudofunctor)
            CommRingCat.{u + 1}).unit.app (structurePresheaf X'.toSchPseudofunctor)).app W'
            (globalFunctionsMap p'.1.hom x) :=
    ⟨_, rfl, fun x W' p' => rfl⟩
  have ht : (ConcreteCategory.hom (s.hom.app W)).toFun p =
      (((toSheafify (etaleTopology X'.toSchPseudofunctor)
        (structurePresheaf X'.toSchPseudofunctor)).app W).hom
        ⟨fun j => r.1 ((NatTrans.mapElements p.1.hom).obj j), hf⟩) := by
    have hhom : (CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          φ.geometric).homEquiv (structureSheafCommRing X.toSchPseudofunctor) Sx
          φ.structureMap =
        structureSheafRingMap g hX hX' := by
      show (CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          φ.geometric).homEquiv (structureSheafCommRing X.toSchPseudofunctor) Sx
          ((CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
            φ.geometric).homEquiv (structureSheafCommRing X.toSchPseudofunctor) Sx |>.symm
            (structureSheafRingMap g hX hX')) = structureSheafRingMap g hX hX'
      exact Equiv.apply_symm_apply _ _
    have hunit : (sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
          CommRingCat.{u + 1}).unit.app (structurePresheaf X.toSchPseudofunctor) ≫
        (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) CommRingCat.{u + 1}).map
          (((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
            CommRingCat.{u + 1}).homEquiv _ _).symm η') = η' := by
      exact (CategoryTheory.Adjunction.homEquiv_unit _ _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
    have step1 : (ConcreteCategory.hom (s.hom.app W)).toFun p =
        (ConcreteCategory.hom (((structureSheafRingMap g hX hX').hom.app V r').hom.app W)).toFun p := by
      show (ConcreteCategory.hom (((RingCat.Hom.hom
          (((sheafCompose (etaleTopology X.toSchPseudofunctor)
            (forget₂ CommRingCat RingCat.{u + 1})).map
            (((CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
              φ.geometric).homEquiv (structureSheafCommRing X.toSchPseudofunctor) Sx)
              φ.structureMap)).hom.app V)) r').hom.app W)).toFun p = _
      rw [hhom]
      exact rfl
    have step2 : (ConcreteCategory.hom (((structureSheafRingMap g hX hX').hom.app V r').hom.app W)).toFun p =
        (ConcreteCategory.hom ((((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
            CommRingCat.{u + 1}).homEquiv _ _ |>.symm η').hom.app V
            (((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
              CommRingCat.{u + 1}).unit.app (structurePresheaf X.toSchPseudofunctor)).app V r)).hom.app W)).toFun p := by
      rw [hη'def, hrV, CategoryTheory.sheafificationAdjunction_unit_app]
      exact rfl
    have step3 : (ConcreteCategory.hom ((((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
            CommRingCat.{u + 1}).homEquiv _ _ |>.symm η').hom.app V
            (((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
              CommRingCat.{u + 1}).unit.app (structurePresheaf X.toSchPseudofunctor)).app V r)).hom.app W)).toFun p =
        (ConcreteCategory.hom ((η'.app V r).hom.app W)).toFun p := by
      have happ := congrArg (fun m => (ConcreteCategory.hom (m.app V)).toFun r) hunit
      exact congrArg (fun m => (ConcreteCategory.hom (m.hom.app W)).toFun p) happ
    have step4 : (ConcreteCategory.hom ((η'.app V r).hom.app W)).toFun p =
        ((sheafificationAdjunction (etaleTopology X'.toSchPseudofunctor)
          CommRingCat.{u + 1}).unit.app (structurePresheaf X'.toSchPseudofunctor)).app W
          (globalFunctionsMap p.1.hom r) :=
      hη'app r W p
    have step5 : ((sheafificationAdjunction (etaleTopology X'.toSchPseudofunctor)
          CommRingCat.{u + 1}).unit.app (structurePresheaf X'.toSchPseudofunctor)).app W
          (globalFunctionsMap p.1.hom r) =
        (((toSheafify (etaleTopology X'.toSchPseudofunctor)
          (structurePresheaf X'.toSchPseudofunctor)).app W).hom
          ⟨fun j => r.1 ((NatTrans.mapElements p.1.hom).obj j), hf⟩) := by
      rw [show globalFunctionsMap p.1.hom r =
          ⟨fun j => r.1 ((NatTrans.mapElements p.1.hom).obj j), hf⟩ from
        Subtype.ext (funext fun j => globalFunctionsMap_apply_val p.1.hom r j),
        CategoryTheory.sheafificationAdjunction_unit_app]
    exact step1.trans (step2.trans (step3.trans (step4.trans step5)))
  have hscalar : (structureSheafComparison X').hom.hom.app W
        (((toSheafify (etaleTopology X'.toSchPseudofunctor)
          (structurePresheaf X'.toSchPseudofunctor)).app W).hom
          ⟨fun j => r.1 ((NatTrans.mapElements p.1.hom).obj j), hf⟩) =
      (((toSheafify (etaleTopology X'.toSchPseudofunctor)
        (structurePresheaf X'.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app W).hom
        ⟨fun j => r.1 ((NatTrans.mapElements p.1.hom).obj j), hf⟩) := by
    have hicW : ∀ y : ((structurePresheaf X'.toSchPseudofunctor ⋙
        forget₂ CommRingCat RingCat).obj W),
        ((((CategoryTheory.Functor.whiskeringRight _ _ _).obj
            (forget₂ CommRingCat RingCat)).map
          (CategoryTheory.isoSheafify (etaleTopology X'.toSchPseudofunctor)
            (Presheaf.isSheaf_of_isSheaf_comp _ _ _
              (structurePresheaf_isSheaf X'))).inv).app W
          (((toSheafify (etaleTopology X'.toSchPseudofunctor)
            (structurePresheaf X'.toSchPseudofunctor)).app W).hom y)) = y := by
      intro y
      have h := congrArg (fun m => (ConcreteCategory.hom (m.app W)).toFun y)
          (CategoryTheory.isoSheafify (etaleTopology X'.toSchPseudofunctor)
            (Presheaf.isSheaf_of_isSheaf_comp _ _ _
              (structurePresheaf_isSheaf X'))).hom_inv_id
      rw [CategoryTheory.isoSheafify_hom] at h
      exact h
    have stepA : (structureSheafComparison X').hom.hom.app W
          (((toSheafify (etaleTopology X'.toSchPseudofunctor)
            (structurePresheaf X'.toSchPseudofunctor)).app W).hom
            ⟨fun j => r.1 ((NatTrans.mapElements p.1.hom).obj j), hf⟩) =
        ((CategoryTheory.isoSheafify (etaleTopology X'.toSchPseudofunctor)
          (structurePresheaf_isSheaf X')).hom.app W
          ((((CategoryTheory.Functor.whiskeringRight _ _ _).obj
              (forget₂ CommRingCat RingCat)).map
            (CategoryTheory.isoSheafify (etaleTopology X'.toSchPseudofunctor)
              (Presheaf.isSheaf_of_isSheaf_comp _ _ _
                (structurePresheaf_isSheaf X'))).inv).app W
            (((toSheafify (etaleTopology X'.toSchPseudofunctor)
              (structurePresheaf X'.toSchPseudofunctor)).app W).hom
              ⟨fun j => r.1 ((NatTrans.mapElements p.1.hom).obj j), hf⟩))) :=
      rfl
    have stepB : ((CategoryTheory.isoSheafify (etaleTopology X'.toSchPseudofunctor)
          (structurePresheaf_isSheaf X')).hom.app W
          ((((CategoryTheory.Functor.whiskeringRight _ _ _).obj
              (forget₂ CommRingCat RingCat)).map
            (CategoryTheory.isoSheafify (etaleTopology X'.toSchPseudofunctor)
              (Presheaf.isSheaf_of_isSheaf_comp _ _ _
                (structurePresheaf_isSheaf X'))).inv).app W
            (((toSheafify (etaleTopology X'.toSchPseudofunctor)
              (structurePresheaf X'.toSchPseudofunctor)).app W).hom
              ⟨fun j => r.1 ((NatTrans.mapElements p.1.hom).obj j), hf⟩))) =
        ((CategoryTheory.isoSheafify (etaleTopology X'.toSchPseudofunctor)
          (structurePresheaf_isSheaf X')).hom.app W
          ⟨fun j => r.1 ((NatTrans.mapElements p.1.hom).obj j), hf⟩) :=
      congrArg (fun t => (ConcreteCategory.hom
        ((CategoryTheory.isoSheafify (etaleTopology X'.toSchPseudofunctor)
          (structurePresheaf_isSheaf X')).hom.app W)).toFun t) (hicW _)
    have stepC : ((CategoryTheory.isoSheafify (etaleTopology X'.toSchPseudofunctor)
          (structurePresheaf_isSheaf X')).hom.app W
          ⟨fun j => r.1 ((NatTrans.mapElements p.1.hom).obj j), hf⟩) =
        (((toSheafify (etaleTopology X'.toSchPseudofunctor)
          (structurePresheaf X'.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app W).hom
          ⟨fun j => r.1 ((NatTrans.mapElements p.1.hom).obj j), hf⟩) := by
      rw [CategoryTheory.isoSheafify_hom]
    exact stepA.trans (stepB.trans stepC)
  have hsmul := CategoryTheory.Sheaf.moduleDirectImage_smul_app φ M' V r'
    (stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V x)
  refine Eq.trans (congrArg (fun z => cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) W) ((ConcreteCategory.hom (z.hom.app W)).toFun p)) hsmul) ?_
  show cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) W)
      ((ConcreteCategory.hom ((@HSMul.hSMul ((TauCeti.SheafOfModules.ringCatSheaf ((Sheaf.ringedDirectImage φ.geometric).obj Sx)).obj.obj V) (((CategoryTheory.Sheaf.moduleDirectImageOverDirectImageRing φ M').val.obj V)) _ _ s (stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V x)).hom.app W)).toFun p) = _
  have hcomp : (ConcreteCategory.hom ((@HSMul.hSMul ((TauCeti.SheafOfModules.ringCatSheaf ((Sheaf.ringedDirectImage φ.geometric).obj Sx)).obj.obj V) (((CategoryTheory.Sheaf.moduleDirectImageOverDirectImageRing φ M').val.obj V)) _ _ s (stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V x)).hom.app W)).toFun p =
      @HSMul.hSMul ((TauCeti.SheafOfModules.ringCatSheaf Sx).obj.obj W) (M'.val.obj W) _ _
        ((ConcreteCategory.hom (s.hom.app W)).toFun p)
        ((ConcreteCategory.hom ((stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V x).hom.app W)).toFun p) := by
    change (CategoryTheory.Sheaf.moduleSheafScalarAction Sx M').hom.app W
        ((ConcreteCategory.hom (((hF.μ SR T).hom.app V
          ((s : (sectionPairFunctor g hX hX').obj V.unop ⟶ SR),
            (stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V x :
            (sectionPairFunctor g hX hX').obj V.unop ⟶ T))).hom.app W)).toFun p) = _
    exact (congrArg (fun t => (CategoryTheory.Sheaf.moduleSheafScalarAction Sx M').hom.app W t) (hμ_app _ _ p)).trans rfl
  rw [hcomp, ht]
  have key : ∀ (s : (TauCeti.SheafOfModules.ringCatSheaf Sx).obj.obj W)
      (v : M'.val.obj W),
      cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) W) (s • v) =
        ((structureSheafComparison X').hom.hom.app W s) •
          cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) W) v :=
    fun s v => rfl
  refine Eq.trans (key _ _) ?_
  exact congrArg (fun t => t • cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) W) ((ConcreteCategory.hom ((stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V x).hom.app W)).toFun p)) hscalar

/-- Naturality of `stackFiniteLocallyFree_etalePullbackAppFun` in `V`, at a section pair. -/
private theorem stackFiniteLocallyFree_etalePullbackMapApp_aux {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : StackFiniteLocallyFreeModule X)
    {V W : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ} (f : V ⟶ W)
    (x : (stackFiniteLocallyFree_etalePresheaf M.carrier).obj V)
    (U : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ)
    (q : ((sectionPairFunctor g hX hX').obj W.unop).obj.obj U) :
    let g_et := inducedEtaleRingedToposMorphism g hX hX'
    let M' : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)) :=
      (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M))
    let N : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars (structureSheafComparison X).inv).obj
        ((Sheaf.moduleDirectImage g_et).obj M')
    let tgtPre := (PresheafOfModules.pushforward (F := 𝟭 _)
      (toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat))).obj
      ((PresheafOfModules.restrictScalars (𝟙 (structureSheaf X.toSchPseudofunctor).obj)).obj N.val)
    cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) U)
        ((ConcreteCategory.hom
          ((tgtPre.map f (stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V x)).hom.app
            U)).toFun q) =
      cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g M) U)
        ((ConcreteCategory.hom
          ((stackFiniteLocallyFree_etalePullbackAppFun g hX hX' M V x).hom.app U)).toFun
          (((sectionPairFunctor g hX hX').map f.unop).hom.app U q)) := by
  rfl

/-- Restriction of a global function along a section pair. -/
private theorem stackFiniteLocallyFree_etalePullbackSection_smul_rg_aux {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (r : (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat).obj (op V))
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)) :
    ∃ rg : globalFunctions W.V.obj, ∀ j, rg.1 j = r.1 ((NatTrans.mapElements p.1.hom).obj j) :=
  ⟨⟨fun j => r.1 ((NatTrans.mapElements p.1.hom).obj j),
    fun {j j'} f => r.2 ((NatTrans.mapElements p.1.hom).map f)⟩, fun j => rfl⟩

/-- Scalar-linearity of the pulled-back compatible section in the section. -/
private theorem stackFiniteLocallyFree_etalePullbackSection_smul_aux {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : StackFiniteLocallyFreeModule X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (r : (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat).obj (op V))
    (x : (stackFiniteLocallyFree_etalePresheaf M.carrier).obj (op V))
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W))
    (rg : globalFunctions W.V.obj)
    (hrg : ∀ j, rg.1 j = r.1 ((NatTrans.mapElements p.1.hom).obj j)) :
    stackFiniteLocallyFree_etalePullbackSection g hX hX' M V (r • x) W p =
      rg • stackFiniteLocallyFree_etalePullbackSection g hX hX' M V x W p := by
  apply Subtype.ext
  funext j
  let k := (NatTrans.mapElements p.1.hom).obj j
  let restrict := (M.carrier.val.map (show (Pseudofunctor.CoGrothendieck.map g).obj
      (etaleElemToCoGroth W j) ⟶ etaleElemToCoGroth V k from
    { base := 𝟙 j.1.unop
      fiber := (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
        (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }).op).hom
  conv_rhs => rw [Submodule.coe_smul, Pi.smul_apply]
  have hS : (stackFiniteLocallyFree_etalePullbackSection g hX hX' M V x W p).1 j =
      restrict (x.1 k) := rfl
  rw [hS]
  change restrict ((r • x).1 k) = rg •
    (stackFiniteLocallyFree_etalePullbackSection g hX hX' M V x W p).1 j
  have hcoe : ((r • x).1 k) = etaleGlobalEval V k r •
      (show M.carrier.val.obj (op (etaleElemToCoGroth V k)) from x.1 k) := rfl
  rw [hS, hcoe]
  refine (restrict.map_smul (etaleGlobalEval V k r) (x.1 k)).trans ?_
  have hr : (RingCat.Hom.hom
        ((TauCeti.SheafOfModules.ringCatSheaf
          (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.map
          (show (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth W j) ⟶
            etaleElemToCoGroth V k from
          { base := 𝟙 j.1.unop
            fiber := (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
              (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }).op))
        (etaleGlobalEval V k r) = etaleGlobalEval W j rg := by
    change (Scheme.Γ.map (𝟙 j.1)).hom (r.1 k) = _
    rw [CategoryTheory.Functor.map_id]
    exact (hrg j).symm
  exact congrArg (fun t => t • restrict (x.1 k)) hr

/-- Naturality of the pulled-back compatible section in the section-pair target object. -/
private theorem stackFiniteLocallyFree_etalePullbackSection_nat_aux {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : StackFiniteLocallyFreeModule X)
    {V W : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ} (f : V ⟶ W)
    (x : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier V.unop))
    (U : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (q : ((sectionPairFunctor g hX hX').obj W.unop).obj.obj (op U)) :
    stackFiniteLocallyFree_etalePullbackSection g hX hX' M W.unop
        ((stackFiniteLocallyFree_etalePresheaf M.carrier).map f x) U q =
      stackFiniteLocallyFree_etalePullbackSection g hX hX' M V.unop x U
        (((sectionPairFunctor g hX hX').map f.unop).hom.app (op U) q) := by
  apply Subtype.ext
  funext j
  have hsq : (show (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth U j) ⟶
        etaleElemToCoGroth W.unop ((NatTrans.mapElements q.1.hom).obj j) from
      { base := 𝟙 j.1.unop
        fiber := (q.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }) ≫
      etaleSiteHomToCoGroth f.unop ((NatTrans.mapElements q.1.hom).obj j) =
    (show (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth U j) ⟶
        etaleElemToCoGroth V.unop
          ((NatTrans.mapElements
            (((sectionPairFunctor g hX hX').map f.unop).hom.app (op U) q).1.hom).obj j) from
      { base := 𝟙 j.1.unop
        fiber := ((((sectionPairFunctor g hX hX').map f.unop).hom.app (op U) q).2.inv.as.app
            ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }) := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    have hη' : ((((sectionPairFunctor g hX hX').map f.unop).hom.app (op U) q).2.inv.as.app
          ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) =
        (q.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
          (f.unop.α j.1 (q.1.hom.app j.1 j.2)).hom := rfl
    have hfsite : (etaleSiteHomToCoGroth f.unop ((NatTrans.mapElements q.1.hom).obj j)).fiber =
        (f.unop.α j.1 (q.1.hom.app j.1 j.2)).hom ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            (etaleElemToCoGroth V.unop ((NatTrans.mapElements f.unop.φ.hom).obj
              ((NatTrans.mapElements q.1.hom).obj j))).fiber := rfl
    have hcompX : (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
          (etaleElemToCoGroth V.unop ((NatTrans.mapElements f.unop.φ.hom).obj
            ((NatTrans.mapElements q.1.hom).obj j))).fiber ≫
        (X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.map
          ((X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            (etaleElemToCoGroth V.unop ((NatTrans.mapElements f.unop.φ.hom).obj
              ((NatTrans.mapElements q.1.hom).obj j))).fiber) ≫
      (X.toSchPseudofunctor.mapComp (𝟙 j.1.unop).op.toLoc
        (𝟙 j.1.unop).op.toLoc).inv.toNatTrans.app
        (etaleElemToCoGroth V.unop ((NatTrans.mapElements f.unop.φ.hom).obj
          ((NatTrans.mapElements q.1.hom).obj j))).fiber =
    (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
        (etaleElemToCoGroth V.unop ((NatTrans.mapElements f.unop.φ.hom).obj
          ((NatTrans.mapElements q.1.hom).obj j))).fiber ≫ eqToHom (by simp) :=
      Pseudofunctor.CoGrothendieck.Hom.congr
        (Category.id_comp (𝟙 (etaleElemToCoGroth V.unop
          ((NatTrans.mapElements f.unop.φ.hom).obj
            ((NatTrans.mapElements q.1.hom).obj j)))))
    have hηnat : (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
          (etaleElemToCoGroth W.unop ((NatTrans.mapElements q.1.hom).obj j)).fiber ≫
        (X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.map
          (f.unop.α j.1 (q.1.hom.app j.1 j.2)).hom =
      (f.unop.α j.1 (q.1.hom.app j.1 j.2)).hom ≫
        (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
          (etaleElemToCoGroth V.unop ((NatTrans.mapElements f.unop.φ.hom).obj
            ((NatTrans.mapElements q.1.hom).obj j))).fiber :=
      ((X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.naturality
        (f.unop.α j.1 (q.1.hom.app j.1 j.2)).hom).symm
    set a : (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth U j) ⟶
        etaleElemToCoGroth W.unop ((NatTrans.mapElements q.1.hom).obj j) :=
      { base := 𝟙 j.1.unop
        fiber := (q.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ } with ha
    set a' : (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth U j) ⟶
        etaleElemToCoGroth V.unop
          ((NatTrans.mapElements
            (((sectionPairFunctor g hX hX').map f.unop).hom.app (op U) q).1.hom).obj j) :=
      { base := 𝟙 j.1.unop
        fiber := ((((sectionPairFunctor g hX hX').map f.unop).hom.app (op U) q).2.inv.as.app
            ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ } with ha'
    have hf_q : a.fiber = (q.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
        (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
          (etaleElemToCoGroth W.unop ((NatTrans.mapElements q.1.hom).obj j)).fiber := rfl
    have hf_q' : a'.fiber = ((q.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
        (f.unop.α j.1 (q.1.hom.app j.1 j.2)).hom) ≫
      (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
        (etaleElemToCoGroth V.unop ((NatTrans.mapElements f.unop.φ.hom).obj
          ((NatTrans.mapElements q.1.hom).obj j))).fiber := by
      exact congrArg (· ≫ _) hη'
    have habase : a.base = 𝟙 j.1.unop := rfl
    have hsitebase : (etaleSiteHomToCoGroth f.unop ((NatTrans.mapElements q.1.hom).obj j)).base =
        𝟙 j.1.unop := rfl
    simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber, hf_q, hf_q', hfsite,
      habase, hsitebase]
    have hmap : (X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.map
        ((f.unop.α j.1 (q.1.hom.app j.1 j.2)).hom ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            (etaleElemToCoGroth V.unop ((NatTrans.mapElements f.unop.φ.hom).obj
              ((NatTrans.mapElements q.1.hom).obj j))).fiber) =
      (X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.map
          (f.unop.α j.1 (q.1.hom.app j.1 j.2)).hom ≫
        (X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.map
          ((X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            (etaleElemToCoGroth V.unop ((NatTrans.mapElements f.unop.φ.hom).obj
              ((NatTrans.mapElements q.1.hom).obj j))).fiber) :=
      CategoryTheory.Functor.map_comp _ _ _
    have hLHS : ((q.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            (etaleElemToCoGroth W.unop ((NatTrans.mapElements q.1.hom).obj j)).fiber) ≫
        ((X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.map
            ((f.unop.α j.1 (q.1.hom.app j.1 j.2)).hom ≫
              (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
                (etaleElemToCoGroth V.unop ((NatTrans.mapElements f.unop.φ.hom).obj
                  ((NatTrans.mapElements q.1.hom).obj j))).fiber) ≫
          (X.toSchPseudofunctor.mapComp (𝟙 j.1.unop).op.toLoc
            (𝟙 j.1.unop).op.toLoc).inv.toNatTrans.app
            (etaleElemToCoGroth V.unop ((NatTrans.mapElements f.unop.φ.hom).obj
              ((NatTrans.mapElements q.1.hom).obj j))).fiber) =
      ((q.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
          (f.unop.α j.1 (q.1.hom.app j.1 j.2)).hom) ≫
        ((X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            (etaleElemToCoGroth V.unop ((NatTrans.mapElements f.unop.φ.hom).obj
              ((NatTrans.mapElements q.1.hom).obj j))).fiber ≫ eqToHom (by simp)) := by
      have hW : (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            (etaleElemToCoGroth W.unop ((NatTrans.mapElements q.1.hom).obj j)).fiber ≫
          (X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.map
            (f.unop.α j.1 (q.1.hom.app j.1 j.2)).hom ≫
          (X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.map
            ((X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
              (etaleElemToCoGroth V.unop ((NatTrans.mapElements f.unop.φ.hom).obj
                ((NatTrans.mapElements q.1.hom).obj j))).fiber) ≫
          (X.toSchPseudofunctor.mapComp (𝟙 j.1.unop).op.toLoc
            (𝟙 j.1.unop).op.toLoc).inv.toNatTrans.app
            (etaleElemToCoGroth V.unop ((NatTrans.mapElements f.unop.φ.hom).obj
              ((NatTrans.mapElements q.1.hom).obj j))).fiber =
        (f.unop.α j.1 (q.1.hom.app j.1 j.2)).hom ≫
          ((X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
              (etaleElemToCoGroth V.unop ((NatTrans.mapElements f.unop.φ.hom).obj
                ((NatTrans.mapElements q.1.hom).obj j))).fiber ≫ eqToHom (by simp)) :=
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ ((X.toSchPseudofunctor.map (𝟙 j.1.unop).op.toLoc).toFunctor.map
              ((X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
                (etaleElemToCoGroth V.unop ((NatTrans.mapElements f.unop.φ.hom).obj
                  ((NatTrans.mapElements q.1.hom).obj j))).fiber) ≫
            (X.toSchPseudofunctor.mapComp (𝟙 j.1.unop).op.toLoc
              (𝟙 j.1.unop).op.toLoc).inv.toNatTrans.app
              (etaleElemToCoGroth V.unop ((NatTrans.mapElements f.unop.φ.hom).obj
                ((NatTrans.mapElements q.1.hom).obj j))).fiber)) hηnat)).trans
          ((Category.assoc _ _ _).trans
            (congrArg ((f.unop.α j.1 (q.1.hom.app j.1 j.2)).hom ≫ ·) hcompX))
      refine (congrArg (fun x => ((q.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app
            (etaleElemToCoGroth W.unop ((NatTrans.mapElements q.1.hom).obj j)).fiber) ≫ x)
        ((congrArg (· ≫ (X.toSchPseudofunctor.mapComp (𝟙 j.1.unop).op.toLoc (𝟙 j.1.unop).op.toLoc).inv.toNatTrans.app (etaleElemToCoGroth V.unop ((NatTrans.mapElements f.unop.φ.hom).obj ((NatTrans.mapElements q.1.hom).obj j))).fiber) hmap).trans (Category.assoc _ _ _))).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      exact (congrArg ((q.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫ ·) hW).trans
        (Category.assoc _ _ _).symm
    refine hLHS.trans ?_
    exact (Category.assoc _ _ _).symm
  show M.carrier.val.presheaf.map (show (Pseudofunctor.CoGrothendieck.map g).obj
        (etaleElemToCoGroth U j) ⟶
        etaleElemToCoGroth W.unop ((NatTrans.mapElements q.1.hom).obj j) from
      { base := 𝟙 j.1.unop
        fiber := (q.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }).op
      (((stackFiniteLocallyFree_etalePresheaf M.carrier).map f x).1
        ((NatTrans.mapElements q.1.hom).obj j)) =
    M.carrier.val.presheaf.map (show (Pseudofunctor.CoGrothendieck.map g).obj
        (etaleElemToCoGroth U j) ⟶
        etaleElemToCoGroth V.unop
          ((NatTrans.mapElements
            (((sectionPairFunctor g hX hX').map f.unop).hom.app (op U) q).1.hom).obj j) from
      { base := 𝟙 j.1.unop
        fiber := ((((sectionPairFunctor g hX hX').map f.unop).hom.app (op U) q).2.inv.as.app
            ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }).op
      (x.1 ((NatTrans.mapElements
        (((sectionPairFunctor g hX hX').map f.unop).hom.app (op U) q).1.hom).obj j))
  change M.carrier.val.presheaf.map (show (Pseudofunctor.CoGrothendieck.map g).obj
        (etaleElemToCoGroth U j) ⟶
        etaleElemToCoGroth W.unop ((NatTrans.mapElements q.1.hom).obj j) from
      { base := 𝟙 j.1.unop
        fiber := (q.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }).op
      (M.carrier.val.presheaf.map (etaleSiteHomToCoGroth f.unop
        ((NatTrans.mapElements q.1.hom).obj j)).op
        (x.1 ((NatTrans.mapElements f.unop.φ.hom).obj
          ((NatTrans.mapElements q.1.hom).obj j)))) = _
  have hcomp : M.carrier.val.presheaf.map (show (Pseudofunctor.CoGrothendieck.map g).obj
        (etaleElemToCoGroth U j) ⟶
        etaleElemToCoGroth W.unop ((NatTrans.mapElements q.1.hom).obj j) from
      { base := 𝟙 j.1.unop
        fiber := (q.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }).op
      (M.carrier.val.presheaf.map (etaleSiteHomToCoGroth f.unop
        ((NatTrans.mapElements q.1.hom).obj j)).op
        (x.1 ((NatTrans.mapElements f.unop.φ.hom).obj
          ((NatTrans.mapElements q.1.hom).obj j)))) =
    M.carrier.val.presheaf.map (((show (Pseudofunctor.CoGrothendieck.map g).obj
        (etaleElemToCoGroth U j) ⟶
        etaleElemToCoGroth W.unop ((NatTrans.mapElements q.1.hom).obj j) from
      { base := 𝟙 j.1.unop
        fiber := (q.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
          (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }) ≫
      etaleSiteHomToCoGroth f.unop ((NatTrans.mapElements q.1.hom).obj j)).op)
      (x.1 ((NatTrans.mapElements f.unop.φ.hom).obj
        ((NatTrans.mapElements q.1.hom).obj j))) := by
    have h := ConcreteCategory.congr_hom
      (M.carrier.val.presheaf.map_comp (etaleSiteHomToCoGroth f.unop
        ((NatTrans.mapElements q.1.hom).obj j)).op
        (show (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth U j) ⟶
          etaleElemToCoGroth W.unop ((NatTrans.mapElements q.1.hom).obj j) from
        { base := 𝟙 j.1.unop
          fiber := (q.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
            (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }).op)
      (x.1 ((NatTrans.mapElements f.unop.φ.hom).obj
        ((NatTrans.mapElements q.1.hom).obj j)))
    exact h.symm
  exact hcomp.trans (congrArg
    (fun a => M.carrier.val.presheaf.map a.op
      (x.1 ((NatTrans.mapElements f.unop.φ.hom).obj
        ((NatTrans.mapElements q.1.hom).obj j))))
    hsq)

/-- Additivity of `stackFiniteLocallyFree_etalePullbackAppFun`. -/
private theorem stackFiniteLocallyFree_etalePullbackPreMap_laws_add_aux {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X) :
    ∀ V x y,
      stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F V (x + y) =
        stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F V x +
          stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F V y := by
    intro V x y
    have hinj : ∀ {α β : Type (u + 1)} (h : α = β) {a b : α}, cast h a = cast h b → a = b := by
      intro α β h a b hab
      subst h
      exact hab
    have hsecadd : ∀ (W' : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ)
        (p : ((sectionPairFunctor g hX hX').obj V.unop).obj.obj W'),
        stackFiniteLocallyFree_etalePullbackSection g hX hX' F V.unop (x + y) W'.unop p =
          stackFiniteLocallyFree_etalePullbackSection g hX hX' F V.unop x W'.unop p +
          stackFiniteLocallyFree_etalePullbackSection g hX hX' F V.unop y W'.unop p := by
      intro W' p
      apply Subtype.ext
      funext j
      show F.carrier.val.presheaf.map _ ((x + y).1 _) =
        F.carrier.val.presheaf.map _ (x.1 _) + F.carrier.val.presheaf.map _ (y.1 _)
      exact map_add _ _ _
    have hcast := inducedEtaleDirectImage_obj_eq g hX hX'
      ((SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g F))) V
    apply hinj hcast
    ext W p
    show (ConcreteCategory.hom ((stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F V
        (x + y)).hom.app W)).toFun p =
      (ConcreteCategory.hom ((stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F V x +
        stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F V y).hom.app W)).toFun p
    apply hinj (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g F) W)
    rw [stackFiniteLocallyFree_etalePullbackAddApp_aux,
      stackFiniteLocallyFree_etalePullbackApp_cast_aux g hX hX' F V (x + y) W p,
      stackFiniteLocallyFree_etalePullbackApp_cast_aux g hX hX' F V x W p,
      stackFiniteLocallyFree_etalePullbackApp_cast_aux g hX hX' F V y W p,
      hsecadd, stackFiniteLocallyFree_toEtaleSection_add]

/-- Scalar-linearity of `stackFiniteLocallyFree_etalePullbackAppFun`. -/
private theorem stackFiniteLocallyFree_etalePullbackPreMap_laws_smul_aux {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X) :
    ∀ V (r : (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat).obj V) x,
      stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F V (r • x) =
        r • stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F V x := by
    intro V r x
    have hinj : ∀ {α β : Type (u + 1)} (h : α = β) {a b : α}, cast h a = cast h b → a = b := by
      intro α β h a b hab
      subst h
      exact hab
    have hcast := inducedEtaleDirectImage_obj_eq g hX hX'
      ((SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g F))) V
    apply hinj hcast
    ext W p
    show (ConcreteCategory.hom ((stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F V
        (r • x)).hom.app W)).toFun p =
      (ConcreteCategory.hom ((r • stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F V
        x).hom.app W)).toFun p
    obtain ⟨rg, hrg⟩ := stackFiniteLocallyFree_etalePullbackSection_smul_rg_aux g hX hX' V.unop r
      W.unop p
    apply hinj (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g F) W)
    rw [stackFiniteLocallyFree_etalePullbackSmulApp_aux g hX hX' F V r x W p rg hrg,
      stackFiniteLocallyFree_etalePullbackApp_cast_aux g hX hX' F V (r • x) W p,
      stackFiniteLocallyFree_etalePullbackApp_cast_aux g hX hX' F V x W p,
      stackFiniteLocallyFree_etalePullbackSection_smul_aux g hX hX' F V.unop r x W.unop p rg hrg,
      stackFiniteLocallyFree_toEtaleSection_smul]

/-- Naturality of `stackFiniteLocallyFree_etalePullbackAppFun` in `V`. -/
private theorem stackFiniteLocallyFree_etalePullbackPreMap_laws_nat_aux {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X) :
    let g_et := inducedEtaleRingedToposMorphism g hX hX'
    let M' : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)) :=
      (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g F))
    let N : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars (structureSheafComparison X).inv).obj
        ((Sheaf.moduleDirectImage g_et).obj M')
    let tgtPre := (PresheafOfModules.pushforward (F := 𝟭 _)
      (toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat))).obj
      ((PresheafOfModules.restrictScalars (𝟙 (structureSheaf X.toSchPseudofunctor).obj)).obj N.val)
    ∀ {V W : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ} (f : V ⟶ W)
        (x : (stackFiniteLocallyFree_etalePresheaf F.carrier).obj V),
      stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F W
          ((stackFiniteLocallyFree_etalePresheaf F.carrier).map f x) =
        tgtPre.map f (stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F V x) := by
    intro g_et M' N tgtPre
    intro V W f x
    have hinj : ∀ {α β : Type (u + 1)} (h : α = β) {a b : α}, cast h a = cast h b → a = b := by
      intro α β h a b hab
      subst h
      exact hab
    have hcast := inducedEtaleDirectImage_obj_eq g hX hX' M' W
    apply hinj hcast
    ext U q
    show (ConcreteCategory.hom ((stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F W
        ((stackFiniteLocallyFree_etalePresheaf F.carrier).map f x)).hom.app U)).toFun q =
      (ConcreteCategory.hom ((tgtPre.map f
        (stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F V x)).hom.app U)).toFun q
    apply hinj (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g F) U)
    rw [show cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g F) U)
        ((ConcreteCategory.hom ((tgtPre.map f
          (stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F V x)).hom.app U)).toFun q) =
      cast (restrictScalars_etale_obj_eq hX' (stackFiniteLocallyFree_pullback g F) U)
        ((ConcreteCategory.hom ((stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F V
          x).hom.app U)).toFun
          (((sectionPairFunctor g hX hX').map f.unop).hom.app U q)) from
        stackFiniteLocallyFree_etalePullbackMapApp_aux g hX hX' F f x U q,
      stackFiniteLocallyFree_etalePullbackApp_cast_aux g hX hX' F W
        ((stackFiniteLocallyFree_etalePresheaf F.carrier).map f x) U q,
      stackFiniteLocallyFree_etalePullbackApp_cast_aux g hX hX' F V x U
        (((sectionPairFunctor g hX hX').map f.unop).hom.app U q),
      stackFiniteLocallyFree_etalePullbackSection_nat_aux g hX hX' F f x U.unop q]
end EtalePullbackLawsAux

section StackTautological

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)

/-- Additivity, scalar-linearity, and naturality of `stackFiniteLocallyFree_etalePullbackAppFun`. -/
theorem stackFiniteLocallyFree_etalePullbackPreMap_laws {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X) :
    let g_et := inducedEtaleRingedToposMorphism g hX hX'
    let M' : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)) :=
      (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g F))
    let N : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars (structureSheafComparison X).inv).obj
        ((Sheaf.moduleDirectImage g_et).obj M')
    let tgtPre := (PresheafOfModules.pushforward (F := 𝟭 _)
      (toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat))).obj
      ((PresheafOfModules.restrictScalars (𝟙 (structureSheaf X.toSchPseudofunctor).obj)).obj N.val)
    (∀ V x y,
      stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F V (x + y) =
        stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F V x +
          stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F V y) ∧
    (∀ V (r : (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat).obj V) x,
      stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F V (r • x) =
        r • stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F V x) ∧
    (∀ {V W : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ} (f : V ⟶ W)
        (x : (stackFiniteLocallyFree_etalePresheaf F.carrier).obj V),
      stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F W
          ((stackFiniteLocallyFree_etalePresheaf F.carrier).map f x) =
        tgtPre.map f (stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F V x)) := by
  intro g_et M' N tgtPre
  exact ⟨stackFiniteLocallyFree_etalePullbackPreMap_laws_add_aux g hX hX' F,
    stackFiniteLocallyFree_etalePullbackPreMap_laws_smul_aux g hX hX' F,
    stackFiniteLocallyFree_etalePullbackPreMap_laws_nat_aux g hX hX' F⟩
end StackTautological

section StackTautological

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)

/-- The presheaf-level component of `stackFiniteLocallyFree_etalePullbackComparison`: sends a
compatible family of sections of `F` over an étale object `V` of `X` to the corresponding
section-pair sheaf morphism into the small étale sheaf of `stackFiniteLocallyFree_pullback g F`. -/
def stackFiniteLocallyFree_etalePullbackPreMap {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X) :
    let g_et := inducedEtaleRingedToposMorphism g hX hX'
    let M' : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)) :=
      (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g F))
    let N : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars (structureSheafComparison X).inv).obj
        ((Sheaf.moduleDirectImage g_et).obj M')
    stackFiniteLocallyFree_etalePresheaf F.carrier ⟶
      (PresheafOfModules.pushforward (F := 𝟭 _)
        (toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat))).obj
        ((PresheafOfModules.restrictScalars (𝟙 (structureSheaf X.toSchPseudofunctor).obj)).obj N.val) := by
  intro g_et M' N
  have h := stackFiniteLocallyFree_etalePullbackPreMap_laws g hX hX' F
  exact presheafOfModules_mkHom (stackFiniteLocallyFree_etalePresheaf F.carrier) _
    (stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F) h.1 h.2.1 h.2.2

end StackTautological

section StackTautological

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)

/-- The canonical comparison from the ordinary small étale pullback of `stackFiniteLocallyFree_toEtale F`
along a morphism `g : X' ⟶ X` of Deligne–Mumford stacks to the small étale restriction of
`stackFiniteLocallyFree_pullback g F` (with scalars transported along `structureSheafComparison`). -/
def stackFiniteLocallyFree_etalePullbackComparison {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X) :
    (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
          (stackFiniteLocallyFree_toEtale F)) ⟶
      (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g F)) :=
  let g_et := inducedEtaleRingedToposMorphism g hX hX'
  let M' : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)) :=
    (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g F))
  let N : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor) :=
    (SheafOfModules.restrictScalars (structureSheafComparison X).inv).obj
      ((Sheaf.moduleDirectImage g_et).obj M')
  let sheafMap : stackFiniteLocallyFree_toEtale F ⟶ N :=
    stackFiniteLocallyFree_toEtaleDesc F N
      (stackFiniteLocallyFree_etalePullbackPreMap g hX hX' F)
  ((Sheaf.modulePullbackDirectImageAdjunction _ _ g_et).homEquiv _ _).symm
    ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).map sheafMap ≫
      sheafOfModules_restrictScalarsCancel (structureSheafComparison X)
        ((Sheaf.moduleDirectImage g_et).obj M'))

end StackTautological

end HodgeAtoms.Stack
