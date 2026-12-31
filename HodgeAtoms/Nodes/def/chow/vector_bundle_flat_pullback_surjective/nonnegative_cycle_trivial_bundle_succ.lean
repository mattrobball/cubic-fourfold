module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import StacksFrontier.AlgebraicGeometry.Quot.LinearEquationsRepresentable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
import HodgeAtoms.Nodes.Concepts.flat_pullback_cycle_map_eq_two_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel.cycle_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_space_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.flat_pullback_cycle_map_comp
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.«def».stack_layer.fiberwise_equiv_of_total_equiv
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_iso_of_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
import HodgeAtoms.Nodes.change.finite_locally_free_transition_id_of_comp
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatEquivalence
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.PullbackFreeIsoComp
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import TauCeti.AlgebraicGeometry.VectorBundle.Free.OpenSections
import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open Pseudofunctor.CoGrothendieck
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-! ### Helper 1: Trivial rank-`n` finite locally free module on any stack -/

private noncomputable def sPullbackFreeIso {X Y : Scheme.{u}} (f : Y ⟶ X) (I : Type u) [Finite I] :
    (Scheme.Modules.pullback f).obj (FiniteLocallyFreeSheaf.free X I).obj ≅
      (FiniteLocallyFreeSheaf.free Y I).obj :=
  SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I

private noncomputable def myPullbackFreeIso {X Y : Scheme.{u}} (f : Y ⟶ X) (I : Type u) [Finite I] :
    (FiniteLocallyFreeSheaf.pullback f).obj (FiniteLocallyFreeSheaf.free X I) ≅
      FiniteLocallyFreeSheaf.free Y I :=
  ObjectProperty.isoMk _
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f (FiniteLocallyFreeSheaf.free X I)) ≪≫
      sPullbackFreeIso f I)

private theorem myPullbackFreeIso_comp {X Y Y' : Scheme.{u}}
    (g : Y' ⟶ Y) (f : Y ⟶ X) (I : Type u) [Finite I] :
    myPullbackFreeIso (g ≫ f) I =
      ((FiniteLocallyFreeSheaf.pullbackComp g f).symm.app (FiniteLocallyFreeSheaf.free X I) ≪≫
        (FiniteLocallyFreeSheaf.pullback g).mapIso (myPullbackFreeIso f I)) ≪≫
        myPullbackFreeIso g I := by
  apply Iso.ext
  have h : (FiniteLocallyFreeSheaf.pullbackComp g f).hom.app (FiniteLocallyFreeSheaf.free X I) ≫
      (myPullbackFreeIso (g ≫ f) I).hom =
      (FiniteLocallyFreeSheaf.pullback g).map (myPullbackFreeIso f I).hom ≫
        (myPullbackFreeIso g I).hom := by
    apply ObjectProperty.hom_ext
    have hL : ((FiniteLocallyFreeSheaf.pullbackComp g f).hom.app (FiniteLocallyFreeSheaf.free X I) ≫
          (myPullbackFreeIso (g ≫ f) I).hom).hom =
        eqToHom (by simp only [Functor.comp_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]) ≫
          (Scheme.Modules.pullbackComp g f).hom.app (FiniteLocallyFreeSheaf.free X I).obj ≫
          (sPullbackFreeIso (g ≫ f) I).hom := by
      change ((FiniteLocallyFreeSheaf.pullbackComp g f).hom.app (FiniteLocallyFreeSheaf.free X I)).hom ≫
          (myPullbackFreeIso (g ≫ f) I).hom.hom = _
      rw [FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom]
      change _ ≫ (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (g ≫ f)
        (FiniteLocallyFreeSheaf.free X I)) ≫ (sPullbackFreeIso (g ≫ f) I).hom) = _
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hR : ((FiniteLocallyFreeSheaf.pullback g).map (myPullbackFreeIso f I).hom ≫
          (myPullbackFreeIso g I).hom).hom =
        eqToHom (by simp only [FiniteLocallyFreeSheaf.pullback_obj_obj]) ≫
          (Scheme.Modules.pullback g).map (sPullbackFreeIso f I).hom ≫
          (sPullbackFreeIso g I).hom := by
      change ((FiniteLocallyFreeSheaf.pullback g).map (myPullbackFreeIso f I).hom).hom ≫
          (myPullbackFreeIso g I).hom.hom = _
      rw [FiniteLocallyFreeSheaf.pullback_map_hom]
      have hmid : (myPullbackFreeIso f I).hom.hom =
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f (FiniteLocallyFreeSheaf.free X I)) ≫
            (sPullbackFreeIso f I).hom := rfl
      have hlast : (myPullbackFreeIso g I).hom.hom =
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g (FiniteLocallyFreeSheaf.free Y I)) ≫
            (sPullbackFreeIso g I).hom := rfl
      rw [hmid, hlast]
      simp only [Category.assoc, Functor.map_comp, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    have hcomp :
        (Scheme.Modules.pullbackComp g f).hom.app (FiniteLocallyFreeSheaf.free X I).obj ≫
            (sPullbackFreeIso (g ≫ f) I).hom =
          (Scheme.Modules.pullback g).map (sPullbackFreeIso f I).hom ≫
            (sPullbackFreeIso g I).hom :=
      Stacks.AlgebraicGeometry.Scheme.Modules.pullbackComp_hom_app_free_comp_pullbackFreeIso_hom g f I
    rw [hL, hR, hcomp]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← h, ← Category.assoc]
  exact ((congrArg (· ≫ (myPullbackFreeIso (g ≫ f) I).hom)
    ((FiniteLocallyFreeSheaf.pullbackComp g f).inv_hom_id_app _)).trans (Category.id_comp _)).symm

private theorem myPullbackFreeIso_id (X : Scheme.{u}) (I : Type u) [Finite I] :
    myPullbackFreeIso (𝟙 X) I =
      (FiniteLocallyFreeSheaf.pullbackId X).app (FiniteLocallyFreeSheaf.free X I) := by
  apply finiteLocallyFree_transition_id_of_comp
  have hcomp : (myPullbackFreeIso (𝟙 X ≫ 𝟙 X) I).hom =
      (FiniteLocallyFreeSheaf.pullbackComp (𝟙 X) (𝟙 X)).inv.app (FiniteLocallyFreeSheaf.free X I) ≫
        (FiniteLocallyFreeSheaf.pullback (𝟙 X)).map (myPullbackFreeIso (𝟙 X) I).hom ≫
        (myPullbackFreeIso (𝟙 X) I).hom := by
    have h := congrArg Iso.hom (myPullbackFreeIso_comp (𝟙 X) (𝟙 X) I)
    simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc] at h
    exact h
  have he : ∀ (a b : X ⟶ X), a = b → HEq (myPullbackFreeIso a I).hom (myPullbackFreeIso b I).hom := by
    rintro a _ rfl; rfl
  exact (eq_of_heq (he (𝟙 X) (𝟙 X ≫ 𝟙 X) (Category.id_comp (𝟙 X)).symm)).trans hcomp

private noncomputable def freeTopProj (X : Scheme.{u}) (I : Type u) [Fintype I] (i : I) :
    (FiniteLocallyFreeSheaf.free X I).obj.val.obj (op ⊤) ⟶ ModuleCat.of Γ(X, ⊤) Γ(X, ⊤) :=
  (Scheme.Modules.sectionsFunctor (X := X) ⊤).map ((FiniteLocallyFreeSheaf.freeBicone X I).π i)

private noncomputable def freeTopLift (X : Scheme.{u}) (I : Type u) [Fintype I]
    {M : ModuleCat Γ(X, ⊤)} (f : I → (M ⟶ ModuleCat.of Γ(X, ⊤) Γ(X, ⊤))) :
    M ⟶ (FiniteLocallyFreeSheaf.free X I).obj.val.obj (op ⊤) :=
  ModuleCat.ofHom
    ((FiniteLocallyFreeSheaf.freeSectionsLinearEquiv (X := X) I ⊤).symm.toLinearMap.comp
      (LinearMap.pi fun i => (f i).hom))

private def trivialRankModule (Z : StackInGroupoids.{u}) (n : ℕ) :
    StackFiniteLocallyFreeModule Z :=
  stackFiniteLocallyFree_ofTrans
    (fun y => FiniteLocallyFreeSheaf.free y.base (ULift.{u} (Fin n)))
    (fun f => myPullbackFreeIso f.base (ULift.{u} (Fin n)))
    (fun y => myPullbackFreeIso_id y.base (ULift.{u} (Fin n)))
    (fun f g => myPullbackFreeIso_comp f.base g.base (ULift.{u} (Fin n)))

def tuplePresheaf (Z : StackInGroupoids.{u}) (n : ℕ) :
    (Z.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ⥤ Type u :=
  Stacks.SheafOfModules.coeffTuples
    (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid) n

/-- `tuplePresheaf Z n` is the `n`-th pointwise power of the underlying types of the sections of
the structure sheaf. -/
theorem tuplePresheaf_eq_pow (Z : StackInGroupoids.{u}) (n : ℕ) :
    tuplePresheaf Z n =
      (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid).obj ⋙
        CategoryTheory.forget CommRingCat ⋙
        Stacks.CategoryTheory.FunctorToTypes.pow (𝟭 (Type u)) n := by
  unfold tuplePresheaf
  rfl

private theorem trivialRankModule_isLimit_and_sectionIso (Z : StackInGroupoids.{u}) (n : ℕ) :
    ∃ (E : StackFiniteLocallyFreeModule Z),
      (∀ (x : Pseudofunctor.CoGrothendieck Z.toSchPseudofunctor) (t : x.base),
        (E.pullback x).rank t = n) ∧
      Nonempty (E.carrier ≅
        CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
          (fun _ : ULift.{u} (Fin n) => _root_.SheafOfModules.unit
            (TauCeti.SheafOfModules.ringCatSheaf
              (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid))))) ∧
      Nonempty ((E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) ≅
        tuplePresheaf Z n) := by
  let E := trivialRankModule Z n
  refine ⟨E, ?_, ?_⟩
  · intro x t
    change (FiniteLocallyFreeSheaf.free x.base (ULift.{u} (Fin n))).rank t = n
    rw [FiniteLocallyFreeSheaf.rank_free_apply]
    simp
  · let R := TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)
    let I := ULift.{u} (Fin n)
    have hproj_nat : ∀ (i : I) {y y' : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ} (f : y ⟶ y')
        (s : Γ((FiniteLocallyFreeSheaf.free y.unop.base I).obj, ⊤)),
        FiniteLocallyFreeSheaf.freeSectionsπ (X := y'.unop.base) I ⊤ i
            (stackFiniteLocallyFree_restrictOfTrans
              (fun z => FiniteLocallyFreeSheaf.free z.base I)
              (fun g => myPullbackFreeIso g.base I) f.unop s) =
          f.unop.base.appTop.hom
            (FiniteLocallyFreeSheaf.freeSectionsπ (X := y.unop.base) I ⊤ i s) := by
      intro i y y' f s
      let p := (FiniteLocallyFreeSheaf.freeBicone y.unop.base I).π i
      have hnat := f.unop.base.pullbackSections_naturality
        (FiniteLocallyFreeSheaf.free y.unop.base I).obj ⊤ p s
      have hcomm :
          (sPullbackFreeIso f.unop.base I).hom ≫
            (FiniteLocallyFreeSheaf.freeBicone y'.unop.base I).π i =
          (Scheme.Modules.pullback f.unop.base).map p ≫
            (Scheme.Modules.pullbackObjUnitIso f.unop.base).hom := by
        refine (Iso.eq_inv_comp (sPullbackFreeIso f.unop.base I)).mp ?_
        apply FiniteLocallyFreeSheaf.free_obj_hom_ext
        intro j
        have hre : (SheafOfModules.ιFree (R := y'.unop.base.ringCatSheaf) j :
              𝟙_ y'.unop.base.Modules ⟶ (FiniteLocallyFreeSheaf.free y'.unop.base I).obj) ≫
              (sPullbackFreeIso f.unop.base I).inv ≫
              (Scheme.Modules.pullback f.unop.base).map p ≫
              (Scheme.Modules.pullbackObjUnitIso f.unop.base).hom =
            (Scheme.Modules.pullbackObjUnitIso f.unop.base).inv ≫
              (Scheme.Modules.pullback f.unop.base).map
                ((SheafOfModules.ιFree (R := y.unop.base.ringCatSheaf) j :
                  𝟙_ y.unop.base.Modules ⟶ (FiniteLocallyFreeSheaf.free y.unop.base I).obj) ≫ p) ≫
              (Scheme.Modules.pullbackObjUnitIso f.unop.base).hom := by
          refine ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (Scheme.Modules.ιFree_pullbackObjFreeIso_inv f.unop.base j))).trans ?_
          exact (Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·)
              (((Scheme.Modules.pullback f.unop.base).map_comp_assoc _ _ _).symm))
        refine Eq.trans ?_ hre.symm
        by_cases hji : j = i
        · subst hji
          have hself : ((FiniteLocallyFreeSheaf.freeBicone y.unop.base I).ι j) ≫
              (FiniteLocallyFreeSheaf.freeBicone y.unop.base I).π j = 𝟙 _ := by
            rw [Bicone.ι_π]; exact by split; exacts [eqToHom_refl _ _, absurd rfl ‹_›]
          have hself' : ((FiniteLocallyFreeSheaf.freeBicone y'.unop.base I).ι j) ≫
              (FiniteLocallyFreeSheaf.freeBicone y'.unop.base I).π j = 𝟙 _ := by
            rw [Bicone.ι_π]; exact by split; exacts [eqToHom_refl _ _, absurd rfl ‹_›]
          have hmap : (Scheme.Modules.pullbackObjUnitIso f.unop.base).inv ≫
              (Scheme.Modules.pullback f.unop.base).map
                ((FiniteLocallyFreeSheaf.freeBicone y.unop.base I).ι j ≫ p) ≫
              (Scheme.Modules.pullbackObjUnitIso f.unop.base).hom = 𝟙 _ := by
            rw [hself]
            exact (congrArg (fun φ => (Scheme.Modules.pullbackObjUnitIso f.unop.base).inv ≫
                φ ≫ (Scheme.Modules.pullbackObjUnitIso f.unop.base).hom)
              ((Scheme.Modules.pullback f.unop.base).map_id _)).trans
              ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Iso.inv_hom_id _))
          exact hself'.trans hmap.symm
        · have hne : ((FiniteLocallyFreeSheaf.freeBicone y.unop.base I).ι j) ≫ p = 0 := by
            rw [Bicone.ι_π]; exact by split; exacts [absurd ‹_› hji, rfl]
          have hne' : ((FiniteLocallyFreeSheaf.freeBicone y'.unop.base I).ι j) ≫
              (FiniteLocallyFreeSheaf.freeBicone y'.unop.base I).π i = 0 := by
            rw [Bicone.ι_π]; exact by split; exacts [absurd ‹_› hji, rfl]
          have hmap : (Scheme.Modules.pullbackObjUnitIso f.unop.base).inv ≫
              (Scheme.Modules.pullback f.unop.base).map
                ((FiniteLocallyFreeSheaf.freeBicone y.unop.base I).ι j ≫ p) ≫
              (Scheme.Modules.pullbackObjUnitIso f.unop.base).hom = 0 := by
            rw [hne, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
          exact hne'.trans hmap.symm
      have h1 := congrArg (fun φ => φ.app ⊤ (f.unop.base.pullbackSections
        (FiniteLocallyFreeSheaf.free y.unop.base I).obj ⊤ s)) hcomm
      have hε : ∀ r : Γ(y.unop.base, ⊤),
          (Scheme.Modules.pullbackObjUnitIso f.unop.base).hom.app ⊤
            (f.unop.base.pullbackSections (𝟙_ y.unop.base.Modules) ⊤ r) =
            f.unop.base.appTop.hom r := fun r => by
        have h := f.unop.base.pullbackObjUnitIso_hom_app_pullbackSections_ε ⊤ r
        rw [Scheme.Modules.sectionsFunctor_ε, Scheme.Modules.sectionsFunctor_ε] at h
        change (Scheme.Modules.pullbackObjUnitIso f.unop.base).hom.app ⊤
            (f.unop.base.pullbackSections (𝟙_ y.unop.base.Modules) ⊤ r) =
          f.unop.base.appTop.hom r at h
        exact h
      have heq_s : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
            (FiniteLocallyFreeSheaf.free y.unop.base I)).symm ≫
          (myPullbackFreeIso f.unop.base I).hom.hom =
          (sPullbackFreeIso f.unop.base I).hom := by
        change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
            (FiniteLocallyFreeSheaf.free y.unop.base I)).symm ≫
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
            (FiniteLocallyFreeSheaf.free y.unop.base I)) ≫
            (sPullbackFreeIso f.unop.base I).hom) = _
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      change ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
            (FiniteLocallyFreeSheaf.free y.unop.base I)).symm ≫
          (myPullbackFreeIso f.unop.base I).hom.hom) ≫
          (FiniteLocallyFreeSheaf.freeBicone y'.unop.base I).π i).app ⊤
            (f.unop.base.pullbackSections (FiniteLocallyFreeSheaf.free y.unop.base I).obj ⊤ s) = _
      rw [heq_s]
      exact h1.trans ((congrArg
        (fun t => (Scheme.Modules.pullbackObjUnitIso f.unop.base).hom.app ⊤ t) hnat).trans
        (hε (p.app ⊤ s)))
    let proj : ∀ i : I, E.carrier ⟶ _root_.SheafOfModules.unit R := fun i =>
      ⟨{ app := fun y => freeTopProj y.unop.base I i
         naturality := fun {y y'} f => by
           apply ModuleCat.hom_ext
           ext s
           change (freeTopProj y'.unop.base I i)
               (stackFiniteLocallyFree_restrictOfTrans
                 (fun z => FiniteLocallyFreeSheaf.free z.base I)
                 (fun g => myPullbackFreeIso g.base I) f.unop s) =
             f.unop.base.appTop.hom ((freeTopProj y.unop.base I i) s)
           exact hproj_nat i f s }⟩
    let c : Cone (Discrete.functor fun _ : I => _root_.SheafOfModules.unit R) :=
      { pt := E.carrier
        π := { app := fun j => proj j.as
               naturality := fun {j₁ j₂} φ => by
                 rcases j₁ with ⟨j₁⟩
                 rcases j₂ with ⟨j₂⟩
                 have h : j₁ = j₂ := Discrete.eq_of_hom φ
                 subst h
                 simp } }
    have hc : IsLimit c :=
      { lift := fun s =>
          ⟨{ app := fun y => freeTopLift y.unop.base I (fun i => (s.π.app ⟨i⟩).val.app y)
             naturality := fun {y y'} f => by
               apply ModuleCat.hom_ext
               ext x
               apply (FiniteLocallyFreeSheaf.freeSectionsLinearEquiv (X := y'.unop.base) I ⊤).injective
               ext i
               change FiniteLocallyFreeSheaf.freeSectionsLinearEquiv (X := y'.unop.base) I ⊤
                   ((FiniteLocallyFreeSheaf.freeSectionsLinearEquiv (X := y'.unop.base) I ⊤).symm
                     (fun j => ((s.π.app ⟨j⟩).val.app y' (s.pt.val.map f x) : Γ(y'.unop.base, ⊤)))) i =
                 FiniteLocallyFreeSheaf.freeSectionsLinearEquiv (X := y'.unop.base) I ⊤
                   (stackFiniteLocallyFree_restrictOfTrans
                     (fun z => FiniteLocallyFreeSheaf.free z.base I)
                     (fun g => myPullbackFreeIso g.base I) f.unop
                     ((FiniteLocallyFreeSheaf.freeSectionsLinearEquiv (X := y.unop.base) I ⊤).symm
                       (fun j => ((s.π.app ⟨j⟩).val.app y x : Γ(y.unop.base, ⊤))))) i
               have hlhs : FiniteLocallyFreeSheaf.freeSectionsLinearEquiv (X := y'.unop.base) I ⊤
                   ((FiniteLocallyFreeSheaf.freeSectionsLinearEquiv (X := y'.unop.base) I ⊤).symm
                     (fun j => ((s.π.app ⟨j⟩).val.app y' (s.pt.val.map f x) : Γ(y'.unop.base, ⊤)))) i =
                 ((s.π.app ⟨i⟩).val.app y' (s.pt.val.map f x) : Γ(y'.unop.base, ⊤)) :=
                 congrFun (LinearEquiv.apply_symm_apply _ _) i
               have hrhs : FiniteLocallyFreeSheaf.freeSectionsLinearEquiv (X := y'.unop.base) I ⊤
                   (stackFiniteLocallyFree_restrictOfTrans
                     (fun z => FiniteLocallyFreeSheaf.free z.base I)
                     (fun g => myPullbackFreeIso g.base I) f.unop
                     ((FiniteLocallyFreeSheaf.freeSectionsLinearEquiv (X := y.unop.base) I ⊤).symm
                       (fun j => ((s.π.app ⟨j⟩).val.app y x : Γ(y.unop.base, ⊤))))) i =
                 f.unop.base.appTop.hom ((s.π.app ⟨i⟩).val.app y x : Γ(y.unop.base, ⊤)) := by
                 rw [FiniteLocallyFreeSheaf.freeSectionsLinearEquiv_apply, hproj_nat,
                   ← FiniteLocallyFreeSheaf.freeSectionsLinearEquiv_apply]
                 exact congrArg f.unop.base.appTop.hom (congrFun (LinearEquiv.apply_symm_apply _ _) i)
               have hnat_i : ((s.π.app ⟨i⟩).val.app y' (s.pt.val.map f x) : Γ(y'.unop.base, ⊤)) =
                   f.unop.base.appTop.hom ((s.π.app ⟨i⟩).val.app y x : Γ(y.unop.base, ⊤)) :=
                 congrArg (fun φ => φ x) ((s.π.app ⟨i⟩).val.naturality f)
               exact (hlhs.trans hnat_i).trans hrhs.symm }⟩
        fac := fun s j => by
          apply SheafOfModules.hom_ext
          ext y x
          change FiniteLocallyFreeSheaf.freeSectionsπ I ⊤ j.as
            ((FiniteLocallyFreeSheaf.freeSectionsLinearEquiv I ⊤).symm _) = _
          rw [← FiniteLocallyFreeSheaf.freeSectionsLinearEquiv_apply, LinearEquiv.apply_symm_apply]
          rfl
        uniq := fun s m hm => by
          apply SheafOfModules.hom_ext
          ext y x
          apply (FiniteLocallyFreeSheaf.freeSectionsLinearEquiv (X := y.unop.base) I ⊤).injective
          ext i
          have h1 : FiniteLocallyFreeSheaf.freeSectionsLinearEquiv (X := y.unop.base) I ⊤
              (m.val.app y x) i = ((s.π.app ⟨i⟩).val.app y x : Γ(y.unop.base, ⊤)) := by
            have := congrArg (fun φ => φ.val.app y x) (hm ⟨i⟩)
            exact (FiniteLocallyFreeSheaf.freeSectionsLinearEquiv_apply _ _ _ _).trans this
          have h2 : FiniteLocallyFreeSheaf.freeSectionsLinearEquiv (X := y.unop.base) I ⊤
              ((FiniteLocallyFreeSheaf.freeSectionsLinearEquiv (X := y.unop.base) I ⊤).symm
                (fun j => ((s.π.app ⟨j⟩).val.app y x : Γ(y.unop.base, ⊤)))) i =
              ((s.π.app ⟨i⟩).val.app y x : Γ(y.unop.base, ⊤)) :=
            congrFun (LinearEquiv.apply_symm_apply _ _) i
          exact h1.trans h2.symm }
    refine ⟨⟨IsLimit.conePointUniqueUpToIso hc (limit.isLimit _)⟩, ?_⟩
    refine ⟨NatIso.ofComponents (fun y =>
      Equiv.toIso
        ((FiniteLocallyFreeSheaf.freeSectionsLinearEquiv (X := y.unop.base) I ⊤).toEquiv.trans
          (Equiv.arrowCongr (Equiv.ulift (α := Fin n)) (Equiv.refl _))))
      (fun {y y'} f => by
        ext s
        funext i
        change FiniteLocallyFreeSheaf.freeSectionsLinearEquiv (X := y'.unop.base) I ⊤
            (stackFiniteLocallyFree_restrictOfTrans
              (fun z => FiniteLocallyFreeSheaf.free z.base I)
              (fun g => myPullbackFreeIso g.base I) f.unop s) ⟨i⟩ =
          f.unop.base.appTop.hom
            (FiniteLocallyFreeSheaf.freeSectionsLinearEquiv (X := y.unop.base) I ⊤ s ⟨i⟩)
        exact (FiniteLocallyFreeSheaf.freeSectionsLinearEquiv_apply (X := y'.unop.base) I ⊤ _ ⟨i⟩).trans
          ((hproj_nat ⟨i⟩ f s).trans
            (congrArg f.unop.base.appTop.hom
              (FiniteLocallyFreeSheaf.freeSectionsLinearEquiv_apply (X := y.unop.base) I ⊤ s ⟨i⟩).symm)))⟩

private theorem trivialRankModule_exists (Z : StackInGroupoids.{u}) (n : ℕ) :
    ∃ E : StackFiniteLocallyFreeModule Z,
      (∀ (x : Pseudofunctor.CoGrothendieck Z.toSchPseudofunctor) (t : x.base),
        (E.pullback x).rank t = n) ∧
      Nonempty (E.carrier ≅
        CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
          (fun _ : ULift.{u} (Fin n) => _root_.SheafOfModules.unit
            (TauCeti.SheafOfModules.ringCatSheaf
              (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid))))) := by
  obtain ⟨E, hrank, hlim, _⟩ := trivialRankModule_isLimit_and_sectionIso Z n
  exact ⟨E, hrank, hlim⟩

theorem trivialSectionsIso (Z : StackInGroupoids.{u}) (n : ℕ)
    (M : StackFiniteLocallyFreeModule Z)
    (ht : M.carrier ≅
      CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
        (fun _ : ULift.{u} (Fin n) => _root_.SheafOfModules.unit
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid))))) :
    Nonempty ((M.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) ≅
      tuplePresheaf Z n) := by
  obtain ⟨E, _, ⟨hlim⟩, ⟨hsec⟩⟩ := trivialRankModule_isLimit_and_sectionIso Z n
  let eCarrier : M.carrier ≅ E.carrier := ht ≪≫ hlim.symm
  let ePresheaf : (M.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) ≅
      (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
    NatIso.ofComponents (fun y =>
      { hom := TypeCat.ofHom (eCarrier.hom.val.app y)
        inv := TypeCat.ofHom (eCarrier.inv.val.app y)
        hom_inv_id := by
          ext s
          have h := congrArg (fun φ => φ.val.app y s) eCarrier.hom_inv_id
          exact h
        inv_hom_id := by
          ext s
          have h := congrArg (fun φ => φ.val.app y s) eCarrier.inv_hom_id
          exact h })
      (fun {y y'} f => by
        ext s
        exact congrArg (fun φ => φ s) (eCarrier.hom.val.naturality f))
  exact ⟨ePresheaf ≪≫ hsec⟩

/-! ### Helper 2: Splitting equivalence for a trivial rank-`(r+1)` bundle -/

private def sectionElementsPrecomp_comp_pi_iso
    {C D : Type*} [Category C] [Category D]
    (projection : C ⥤ D) (P : D ⥤ Type u) (s : (projection ⋙ P).sections) :
    sectionElementsPrecomp projection P s ⋙ Functor.Elements.π P ≅ projection :=
  eqToIso (by rw [sectionElementsPrecomp_def]; rfl) ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp)

private def dropLastAux (X : StackInGroupoids.{u}) (r : ℕ) :
    (tuplePresheaf X (r + 1)).Elements ⥤ (tuplePresheaf X r).Elements where
  obj a := (tuplePresheaf X r).elementsMk a.obj (fun i => a.val i.castSucc)
  map {a b} f :=
    @Functor.Elements.homMk _ _ _
      ((tuplePresheaf X r).elementsMk a.obj (fun i => a.val i.castSucc))
      ((tuplePresheaf X r).elementsMk b.obj (fun i => b.val i.castSucc))
      f.hom (funext fun i => congrFun f.map_val i.castSucc)

private noncomputable def splitFunAux
    {X Y : StackInGroupoids.{u}} (p : StackInGroupoids.Hom Y X) (r : ℕ)
    (eY : (Y.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ≌ (tuplePresheaf X r).Elements)
    (p_iso : eY.functor ⋙ Functor.Elements.π (tuplePresheaf X r) ≅
      (Pseudofunctor.CoGrothendieck.map p).op) :
    (tuplePresheaf X (r + 1)).Elements ⥤ (tuplePresheaf Y 1).Elements :=
  let p_op := (Pseudofunctor.CoGrothendieck.map p).op
  let adj_inv : ∀ a_r : (tuplePresheaf X r).Elements,
      a_r.obj ⟶ p_op.obj (eY.inverse.obj a_r) := fun a_r =>
    (eY.counitIso.inv.app a_r).hom ≫ p_iso.hom.app (eY.inverse.obj a_r)
  have adj_inv_nat : ∀ {a_r b_r : (tuplePresheaf X r).Elements} (f_r : a_r ⟶ b_r),
      adj_inv a_r ≫ p_op.map (eY.inverse.map f_r) = f_r.hom ≫ adj_inv b_r := by
    intro a_r b_r f_r
    have h1 := (congrArg Functor.Elements.Hom.hom (eY.counitIso.inv.naturality f_r)).symm
    have h2 := p_iso.hom.naturality (eY.inverse.map f_r)
    change (eY.counitIso.inv.app a_r).hom ≫ (eY.functor.map (eY.inverse.map f_r)).hom =
      f_r.hom ≫ (eY.counitIso.inv.app b_r).hom at h1
    change (eY.functor.map (eY.inverse.map f_r)).hom ≫ p_iso.hom.app (eY.inverse.obj b_r) =
      p_iso.hom.app (eY.inverse.obj a_r) ≫ p_op.map (eY.inverse.map f_r) at h2
    calc ((eY.counitIso.inv.app a_r).hom ≫ p_iso.hom.app (eY.inverse.obj a_r)) ≫
            p_op.map (eY.inverse.map f_r)
        = (eY.counitIso.inv.app a_r).hom ≫
            (eY.functor.map (eY.inverse.map f_r)).hom ≫ p_iso.hom.app (eY.inverse.obj b_r) := by
          rw [Category.assoc, ← h2]
      _ = ((eY.counitIso.inv.app a_r).hom ≫ (eY.functor.map (eY.inverse.map f_r)).hom) ≫
            p_iso.hom.app (eY.inverse.obj b_r) := (Category.assoc _ _ _).symm
      _ = (f_r.hom ≫ (eY.counitIso.inv.app b_r).hom) ≫ p_iso.hom.app (eY.inverse.obj b_r) :=
          congrArg (· ≫ _) h1
      _ = f_r.hom ≫ ((eY.counitIso.inv.app b_r).hom ≫ p_iso.hom.app (eY.inverse.obj b_r)) :=
          Category.assoc _ _ _
  { obj := fun a =>
      let a_r : (tuplePresheaf X r).Elements :=
        (tuplePresheaf X r).elementsMk a.obj (fun i => a.val i.castSucc)
      (tuplePresheaf Y 1).elementsMk (eY.inverse.obj a_r)
        (fun _ => (adj_inv a_r).unop.base.appTop.hom (a.val (Fin.last r)))
    map := fun {a b} f =>
      let a_r : (tuplePresheaf X r).Elements :=
        (tuplePresheaf X r).elementsMk a.obj (fun i => a.val i.castSucc)
      let b_r : (tuplePresheaf X r).Elements :=
        (tuplePresheaf X r).elementsMk b.obj (fun i => b.val i.castSucc)
      let f_r : a_r ⟶ b_r :=
        @Functor.Elements.homMk _ _ _ a_r b_r f.hom (funext fun i => congrFun f.map_val i.castSucc)
      Functor.Elements.homMk (eY.inverse.map f_r) (by
        funext _
        have hlast := congrFun f.map_val (Fin.last r)
        have hnat := adj_inv_nat f_r
        have hcomp := congrArg (fun φ => φ.unop.base.appTop.hom (a.val (Fin.last r))) hnat
        have hlhs : (adj_inv a_r ≫ p_op.map (eY.inverse.map f_r)).unop.base.appTop.hom
            (a.val (Fin.last r)) =
          (p_op.map (eY.inverse.map f_r)).unop.base.appTop.hom
            ((adj_inv a_r).unop.base.appTop.hom (a.val (Fin.last r))) := by
          change Scheme.Hom.appTop
            ((p_op.map (eY.inverse.map f_r)).unop.base ≫ (adj_inv a_r).unop.base)
            (a.val (Fin.last r)) = _
          rw [Scheme.Hom.comp_appTop]; rfl
        have hrhs : (f.hom ≫ adj_inv b_r).unop.base.appTop.hom (a.val (Fin.last r)) =
          (adj_inv b_r).unop.base.appTop.hom (f.hom.unop.base.appTop.hom (a.val (Fin.last r))) := by
          change Scheme.Hom.appTop ((adj_inv b_r).unop.base ≫ f.hom.unop.base)
            (a.val (Fin.last r)) = _
          rw [Scheme.Hom.comp_appTop]; rfl
        exact hlhs.symm.trans (hcomp.trans (hrhs.trans (congrArg _ hlast))))
    map_id := fun _ => by
      apply Functor.Elements.hom_ext
      exact eY.inverse.map_id _
    map_comp := fun {a b c} f g => by
      apply Functor.Elements.hom_ext
      change eY.inverse.map _ = eY.inverse.map _ ≫ eY.inverse.map _
      rw [← eY.inverse.map_comp]
      congr 1 }

private noncomputable def unsplitFunAux
    {X Y : StackInGroupoids.{u}} (p : StackInGroupoids.Hom Y X) (r : ℕ)
    (eY : (Y.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ≌ (tuplePresheaf X r).Elements)
    (p_iso : eY.functor ⋙ Functor.Elements.π (tuplePresheaf X r) ≅
      (Pseudofunctor.CoGrothendieck.map p).op) :
    (tuplePresheaf Y 1).Elements ⥤ (tuplePresheaf X (r + 1)).Elements :=
  let p_op := (Pseudofunctor.CoGrothendieck.map p).op
  { obj := fun b =>
      let br := eY.functor.obj b.obj
      let b1 : Γ(br.obj.unop.base, ⊤) := (p_iso.inv.app b.obj).unop.base.appTop.hom (b.val 0)
      (tuplePresheaf X (r + 1)).elementsMk br.obj (Fin.snoc br.val b1)
    map := fun {b₁ b₂} g =>
      let gr := eY.functor.map g.hom
      Functor.Elements.homMk gr.hom (by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · refine (congrArg gr.hom.unop.base.appTop.hom
            (Fin.snoc_last (α := fun _ => Γ((eY.functor.obj b₁.obj).obj.unop.base, ⊤))
              ((p_iso.inv.app b₁.obj).unop.base.appTop.hom (b₁.val 0))
              (fun k => (eY.functor.obj b₁.obj).val k))).trans ?_
          refine Eq.trans ?_
            (Fin.snoc_last (α := fun _ => Γ((eY.functor.obj b₂.obj).obj.unop.base, ⊤))
              ((p_iso.inv.app b₂.obj).unop.base.appTop.hom (b₂.val 0))
              (fun k => (eY.functor.obj b₂.obj).val k)).symm
          have hnat := p_iso.inv.naturality g.hom
          have hcomp := congrArg (fun φ => φ.unop.base.appTop.hom (b₁.val 0)) hnat
          have hmap := congrFun g.map_val 0
          change (p_op.map g.hom ≫ p_iso.inv.app b₂.obj).unop.base.appTop.hom (b₁.val 0) =
            (p_iso.inv.app b₁.obj ≫ (eY.functor.map g.hom).hom).unop.base.appTop.hom (b₁.val 0) at hcomp
          have hlhs : (p_op.map g.hom ≫ p_iso.inv.app b₂.obj).unop.base.appTop.hom (b₁.val 0) =
            (p_iso.inv.app b₂.obj).unop.base.appTop.hom ((p_op.map g.hom).unop.base.appTop.hom (b₁.val 0)) := by
            change Scheme.Hom.appTop ((p_iso.inv.app b₂.obj).unop.base ≫ (p_op.map g.hom).unop.base) _ = _
            rw [Scheme.Hom.comp_appTop]; rfl
          have hrhs : (p_iso.inv.app b₁.obj ≫ (eY.functor.map g.hom).hom).unop.base.appTop.hom (b₁.val 0) =
            (eY.functor.map g.hom).hom.unop.base.appTop.hom ((p_iso.inv.app b₁.obj).unop.base.appTop.hom (b₁.val 0)) := by
            change Scheme.Hom.appTop ((eY.functor.map g.hom).hom.unop.base ≫ (p_iso.inv.app b₁.obj).unop.base) _ = _
            rw [Scheme.Hom.comp_appTop]; rfl
          exact hrhs.symm.trans (hcomp.symm.trans (hlhs.trans (congrArg _ hmap)))
        · intro j
          refine (congrArg gr.hom.unop.base.appTop.hom
            (Fin.snoc_castSucc (α := fun _ => Γ((eY.functor.obj b₁.obj).obj.unop.base, ⊤))
              ((p_iso.inv.app b₁.obj).unop.base.appTop.hom (b₁.val 0))
              (fun k => (eY.functor.obj b₁.obj).val k) j)).trans ?_
          exact (congrFun gr.map_val j).trans
            (Fin.snoc_castSucc (α := fun _ => Γ((eY.functor.obj b₂.obj).obj.unop.base, ⊤))
              ((p_iso.inv.app b₂.obj).unop.base.appTop.hom (b₂.val 0))
              (fun k => (eY.functor.obj b₂.obj).val k) j).symm)
    map_id := fun b => by
      apply Functor.Elements.hom_ext
      change (eY.functor.map (𝟙 b.obj)).hom = 𝟙 _
      exact congrArg Functor.Elements.Hom.hom (eY.functor.map_id b.obj)
    map_comp := fun {b₁ b₂ b₃} g₁ g₂ => by
      apply Functor.Elements.hom_ext
      change (eY.functor.map (g₁.hom ≫ g₂.hom)).hom =
        (eY.functor.map g₁.hom).hom ≫ (eY.functor.map g₂.hom).hom
      exact congrArg Functor.Elements.Hom.hom (eY.functor.map_comp g₁.hom g₂.hom) }

private noncomputable def splitUnitIsoAux
    {X Y : StackInGroupoids.{u}} (p : StackInGroupoids.Hom Y X) (r : ℕ)
    (eY : (Y.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ≌ (tuplePresheaf X r).Elements)
    (p_iso : eY.functor ⋙ Functor.Elements.π (tuplePresheaf X r) ≅
      (Pseudofunctor.CoGrothendieck.map p).op) :
    𝟭 (tuplePresheaf X (r + 1)).Elements ≅
      splitFunAux p r eY p_iso ⋙ unsplitFunAux p r eY p_iso :=
  NatIso.ofComponents (fun a =>
    let a_r : (tuplePresheaf X r).Elements :=
      (tuplePresheaf X r).elementsMk a.obj (fun i => a.val i.castSucc)
    let α := eY.counitIso.app a_r
    Functor.Elements.isoMk
      ((Functor.Elements.π _).mapIso α.symm)
      (by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · refine Eq.trans ?_
            (Fin.snoc_last (α := fun _ => Γ((eY.functor.obj (eY.inverse.obj a_r)).obj.unop.base, ⊤))
              ((p_iso.inv.app (eY.inverse.obj a_r)).unop.base.appTop.hom
                ((α.inv.hom ≫ p_iso.hom.app (eY.inverse.obj a_r)).unop.base.appTop.hom
                  (a.val (Fin.last r))))
              (fun k => (eY.functor.obj (eY.inverse.obj a_r)).val k)).symm
          have hcomp : ((α.inv.hom ≫ p_iso.hom.app (eY.inverse.obj a_r)) ≫
              p_iso.inv.app (eY.inverse.obj a_r)) = α.inv.hom := by
            rw [Category.assoc]
            have hhi : p_iso.hom.app (eY.inverse.obj a_r) ≫
                p_iso.inv.app (eY.inverse.obj a_r) = 𝟙 _ :=
              Iso.hom_inv_id_app p_iso (eY.inverse.obj a_r)
            rw [hhi]
            exact Category.comp_id _
          have h := congrArg (fun φ => φ.unop.base.appTop.hom (a.val (Fin.last r))) hcomp
          have hmul : ((α.inv.hom ≫ p_iso.hom.app (eY.inverse.obj a_r)) ≫
              p_iso.inv.app (eY.inverse.obj a_r)).unop.base.appTop.hom (a.val (Fin.last r)) =
            (p_iso.inv.app (eY.inverse.obj a_r)).unop.base.appTop.hom
              ((α.inv.hom ≫ p_iso.hom.app (eY.inverse.obj a_r)).unop.base.appTop.hom (a.val (Fin.last r))) := by
            change Scheme.Hom.appTop
              ((p_iso.inv.app (eY.inverse.obj a_r)).unop.base ≫
                (α.inv.hom ≫ p_iso.hom.app (eY.inverse.obj a_r)).unop.base) _ = _
            rw [Scheme.Hom.comp_appTop]; rfl
          exact h.symm.trans hmul
        · intro j
          change α.inv.hom.unop.base.appTop.hom (a.val j.castSucc) =
            Fin.snoc (α := fun _ => Γ((eY.functor.obj (eY.inverse.obj a_r)).obj.unop.base, ⊤))
              (fun k => (eY.functor.obj (eY.inverse.obj a_r)).val k)
              ((p_iso.inv.app ((splitFunAux p r eY p_iso).obj a).obj).unop.base.appTop.hom
                (((splitFunAux p r eY p_iso).obj a).val 0)) j.castSucc
          exact (congrFun α.inv.map_val j).trans
            (Fin.snoc_castSucc (α := fun _ => Γ((eY.functor.obj (eY.inverse.obj a_r)).obj.unop.base, ⊤))
              _ (fun k => (eY.functor.obj (eY.inverse.obj a_r)).val k) j).symm))
    (fun {a b} f => by
      apply Functor.Elements.hom_ext
      let a_r : (tuplePresheaf X r).Elements :=
        (tuplePresheaf X r).elementsMk a.obj (fun i => a.val i.castSucc)
      let b_r : (tuplePresheaf X r).Elements :=
        (tuplePresheaf X r).elementsMk b.obj (fun i => b.val i.castSucc)
      let f_r : a_r ⟶ b_r :=
        @Functor.Elements.homMk _ _ _ a_r b_r f.hom (funext fun i => congrFun f.map_val i.castSucc)
      change f_r.hom ≫ (eY.counitIso.inv.app b_r).hom =
        (eY.counitIso.inv.app a_r).hom ≫ (eY.functor.map (eY.inverse.map f_r)).hom
      exact congrArg Functor.Elements.Hom.hom (eY.counitIso.inv.naturality f_r))

private lemma splitUnitIsoAux_hom_app_hom
    {X Y : StackInGroupoids.{u}} (p : StackInGroupoids.Hom Y X) (r : ℕ)
    (eY : (Y.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ≌ (tuplePresheaf X r).Elements)
    (p_iso : eY.functor ⋙ Functor.Elements.π (tuplePresheaf X r) ≅
      (Pseudofunctor.CoGrothendieck.map p).op)
    (a : (tuplePresheaf X (r + 1)).Elements) :
    ((splitUnitIsoAux p r eY p_iso).hom.app a).hom =
      (eY.counitIso.inv.app ((dropLastAux X r).obj a)).hom := rfl

private noncomputable def splitCounitIsoAux
    {X Y : StackInGroupoids.{u}} (p : StackInGroupoids.Hom Y X) (r : ℕ)
    (eY : (Y.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ≌ (tuplePresheaf X r).Elements)
    (p_iso : eY.functor ⋙ Functor.Elements.π (tuplePresheaf X r) ≅
      (Pseudofunctor.CoGrothendieck.map p).op) :
    unsplitFunAux p r eY p_iso ⋙ splitFunAux p r eY p_iso ≅
      𝟭 (tuplePresheaf Y 1).Elements :=
  let p_op := (Pseudofunctor.CoGrothendieck.map p).op
  let mkAR (b : (tuplePresheaf Y 1).Elements) : (tuplePresheaf X r).Elements :=
    (tuplePresheaf X r).elementsMk (eY.functor.obj b.obj).obj
      (fun i => Fin.snoc (α := fun _ => Γ((eY.functor.obj b.obj).obj.unop.base, ⊤))
        (fun k => (eY.functor.obj b.obj).val k)
        ((p_iso.inv.app b.obj).unop.base.appTop.hom (b.val 0)) i.castSucc)
  let mkHeq (b : (tuplePresheaf Y 1).Elements) : mkAR b = eY.functor.obj b.obj := by
    have hval : (fun i : Fin r =>
        Fin.snoc (α := fun _ => Γ((eY.functor.obj b.obj).obj.unop.base, ⊤))
          (fun k => (eY.functor.obj b.obj).val k)
          ((p_iso.inv.app b.obj).unop.base.appTop.hom (b.val 0)) i.castSucc) =
        (eY.functor.obj b.obj).val := by
      funext i
      exact Fin.snoc_castSucc _ _ i
    change (tuplePresheaf X r).elementsMk (eY.functor.obj b.obj).obj _ =
      (tuplePresheaf X r).elementsMk (eY.functor.obj b.obj).obj (eY.functor.obj b.obj).val
    exact congrArg ((tuplePresheaf X r).elementsMk (eY.functor.obj b.obj).obj) hval
  NatIso.ofComponents (fun b =>
    Functor.Elements.isoMk
      (eY.inverse.mapIso (eqToIso (mkHeq b)) ≪≫ eY.unitIso.symm.app b.obj) (by
      funext j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      have htri : eY.counitIso.inv.app (eY.functor.obj b.obj) ≫
          eY.functor.map (eY.unitIso.inv.app b.obj) = 𝟙 _ := by
        have h1 : eY.counitIso.inv.app (eY.functor.obj b.obj) =
            eY.functor.map (eY.unitIso.hom.app b.obj) := by
          have h := eY.functor_unitIso_comp b.obj
          exact (cancel_mono (eY.counitIso.hom.app (eY.functor.obj b.obj))).mp (by
            rw [eY.counitIso.inv_hom_id_app]
            exact h.symm)
        rw [h1, ← Functor.map_comp, eY.unitIso.hom_inv_id_app]
        exact eY.functor.map_id b.obj
      have hcomp : p_iso.inv.app b.obj ≫ (eY.counitIso.inv.app (eY.functor.obj b.obj)).hom ≫
          p_iso.hom.app (eY.inverse.obj (eY.functor.obj b.obj)) ≫
          p_op.map (eY.unitIso.inv.app b.obj) = 𝟙 (p_op.obj b.obj) := by
        have h2 := p_iso.hom.naturality (eY.unitIso.inv.app b.obj)
        have h2' : (eY.functor.map (eY.unitIso.inv.app b.obj)).hom ≫ p_iso.hom.app b.obj =
          p_iso.hom.app (eY.inverse.obj (eY.functor.obj b.obj)) ≫
            p_op.map (eY.unitIso.inv.app b.obj) := h2
        rw [← h2']
        have hhom := congrArg Functor.Elements.Hom.hom htri
        change (eY.counitIso.inv.app (eY.functor.obj b.obj)).hom ≫
          (eY.functor.map (eY.unitIso.inv.app b.obj)).hom = 𝟙 _ at hhom
        rw [← Category.assoc (eY.counitIso.inv.app _).hom, hhom, Category.id_comp,
          Iso.inv_hom_id_app]
      have h := congrArg (fun φ => φ.unop.base.appTop.hom (b.val 0)) hcomp
      have hstep : ∀ {A B C : (X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ}
          (φ : A ⟶ B) (ψ : B ⟶ C) (t : Γ(A.unop.base, ⊤)),
          (φ ≫ ψ).unop.base.appTop.hom t = ψ.unop.base.appTop.hom (φ.unop.base.appTop.hom t) := by
        intro A B C φ ψ t
        change Scheme.Hom.appTop (ψ.unop.base ≫ φ.unop.base) t = _
        rw [Scheme.Hom.comp_appTop]; rfl
      have hid : (𝟙 (p_op.obj b.obj)).unop.base.appTop.hom (b.val 0) = b.val 0 := by
        change Scheme.Hom.appTop (𝟙 (p_op.obj b.obj).unop.base) (b.val 0) = b.val 0
        rw [Scheme.Hom.id_appTop]; rfl
      have hgen : ∀ (z : (tuplePresheaf X r).Elements) (hz : z = eY.functor.obj b.obj)
          (t : Γ(z.obj.unop.base, ⊤))
          (ht : t = (eqToHom (congrArg Functor.Elements.obj hz.symm)).unop.base.appTop.hom
            ((p_iso.inv.app b.obj).unop.base.appTop.hom (b.val 0))),
          (p_op.map (eY.inverse.map (eqToHom hz) ≫ eY.unitIso.inv.app b.obj)).unop.base.appTop.hom
            (((eY.counitIso.inv.app z).hom ≫ p_iso.hom.app (eY.inverse.obj z)).unop.base.appTop.hom t) =
          b.val 0 := by
        intro z hz t ht
        subst hz
        simp only [eqToHom_refl, eY.inverse.map_id, Category.id_comp]
        have ht' : t = (p_iso.inv.app b.obj).unop.base.appTop.hom (b.val 0) := by
          rw [ht]
          simp only [eqToHom_refl]
          change Scheme.Hom.appTop (𝟙 _) _ = _
          rw [Scheme.Hom.id_appTop]; rfl
        rw [ht', ← hstep]
        have hcomp' : p_iso.inv.app b.obj ≫
            (((eY.counitIso.inv.app (eY.functor.obj b.obj)).hom ≫
                p_iso.hom.app (eY.inverse.obj (eY.functor.obj b.obj))) ≫
              p_op.map (eY.unitIso.inv.app b.obj)) = 𝟙 (p_op.obj b.obj) := by
          simpa only [Category.assoc] using hcomp
        exact (congrArg (fun φ => φ.unop.base.appTop.hom (b.val 0)) hcomp').trans hid
      have hsnoc : Fin.snoc (α := fun _ => Γ((eY.functor.obj b.obj).obj.unop.base, ⊤))
          (fun k => (eY.functor.obj b.obj).val k)
          ((p_iso.inv.app b.obj).unop.base.appTop.hom (b.val 0)) (Fin.last r) =
          (p_iso.inv.app b.obj).unop.base.appTop.hom (b.val 0) :=
        Fin.snoc_last _ _
      exact hgen (mkAR b) (mkHeq b) _ hsnoc))
    (fun {b₁ b₂} g => by
      apply Functor.Elements.hom_ext
      have hsq : ∀ {a₁ a₂ b₁' b₂' : (tuplePresheaf X r).Elements}
          (h₁ : a₁ = b₁') (h₂ : a₂ = b₂') (k : a₁ ⟶ a₂) (k' : b₁' ⟶ b₂')
          (ho₁ : a₁.obj = b₁'.obj) (ho₂ : a₂.obj = b₂'.obj)
          (hk : k.hom = eqToHom ho₁ ≫ k'.hom ≫ eqToHom ho₂.symm),
          eY.inverse.map k ≫ eY.inverse.map (eqToIso h₂).hom =
            eY.inverse.map (eqToIso h₁).hom ≫ eY.inverse.map k' := by
        intro _ _ _ _ h₁ h₂ k k' _ _ hk
        subst h₁ h₂
        simp only [eqToIso_refl, Iso.refl_hom, eqToHom_refl, eY.inverse.map_id,
          Category.comp_id, Category.id_comp] at hk ⊢
        exact congrArg eY.inverse.map (Functor.Elements.hom_ext hk)
      simp only [Functor.comp_map, Functor.id_map, Functor.Elements.comp_hom,
        Functor.Elements.isoMk_hom, Iso.trans_hom, Functor.mapIso_hom, splitFunAux]
      rw [← Category.assoc]
      have hnat : eY.inverse.map (eY.functor.map g.hom) ≫ (eY.unitIso.symm.app b₂.obj).hom =
          (eY.unitIso.symm.app b₁.obj).hom ≫ g.hom := eY.unitIso.inv.naturality g.hom
      refine Eq.trans (congrArg (· ≫ (eY.unitIso.symm.app b₂.obj).hom) ?_)
        ((Category.assoc _ _ _).trans ((congrArg (eY.inverse.map (eqToIso (mkHeq b₁)).hom ≫ ·) hnat).trans
          (Category.assoc _ _ _).symm))
      exact hsq (mkHeq b₁) (mkHeq b₂) _ (eY.functor.map g.hom) rfl rfl
        (by rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl))

private noncomputable def splitEquivAux
    {X Y : StackInGroupoids.{u}} (p : StackInGroupoids.Hom Y X) (r : ℕ)
    (eY : (Y.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ≌ (tuplePresheaf X r).Elements)
    (p_iso : eY.functor ⋙ Functor.Elements.π (tuplePresheaf X r) ≅
      (Pseudofunctor.CoGrothendieck.map p).op) :
    (tuplePresheaf X (r + 1)).Elements ≌ (tuplePresheaf Y 1).Elements where
  functor := splitFunAux p r eY p_iso
  inverse := unsplitFunAux p r eY p_iso
  unitIso := splitUnitIsoAux p r eY p_iso
  counitIso := splitCounitIsoAux p r eY p_iso
  functor_unitIso_comp := fun a => by
    let a_r : (tuplePresheaf X r).Elements :=
      (tuplePresheaf X r).elementsMk a.obj (fun i => a.val i.castSucc)
    apply Functor.Elements.hom_ext
    simp only [Functor.Elements.comp_hom, Functor.Elements.id_hom, splitFunAux,
      splitUnitIsoAux, splitCounitIsoAux, NatIso.ofComponents_hom_app,
      Functor.Elements.isoMk_hom, Iso.trans_hom, Functor.mapIso_hom]
    have hcomp : ∀ (z : (tuplePresheaf X r).Elements) (hz : z = eY.functor.obj (eY.inverse.obj a_r))
        (ho : z.obj = (eY.functor.obj (eY.inverse.obj a_r)).obj)
        (k : a_r ⟶ z) (hk : k.hom = (eY.counitIso.inv.app a_r).hom ≫ eqToHom ho.symm),
        eY.inverse.map k ≫ eY.inverse.map (eqToIso hz).hom = eY.inverse.map (eY.counitIso.inv.app a_r) := by
      intro z hz ho k hk
      subst hz
      simp only [eqToIso_refl, Iso.refl_hom, eqToHom_refl, eY.inverse.map_id, Category.comp_id] at hk ⊢
      exact congrArg eY.inverse.map (Functor.Elements.hom_ext hk)
    have hc : eY.inverse.map
        ((dropLastAux X r).map ((splitUnitIsoAux p r eY p_iso).hom.app a)) ≫
        ((splitCounitIsoAux p r eY p_iso).hom.app ((splitFunAux p r eY p_iso).obj a)).hom =
      eY.inverse.map (eY.counitIso.inv.app a_r) ≫ (eY.unitIso.symm.app (eY.inverse.obj a_r)).hom := by
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (eY.unitIso.symm.app (eY.inverse.obj a_r)).hom) ?_)
      rw [Functor.mapIso_hom]
      have h_eq : ∀ {x y z : (tuplePresheaf X r).Elements}
          (f : x ⟶ y) (hyz : y = z) (f' : x ⟶ z)
          (ho : y.obj = z.obj) (hf : f.hom = f'.hom ≫ eqToHom ho.symm),
          eY.inverse.map f ≫ eY.inverse.map (eqToIso hyz).hom = eY.inverse.map f' := by
        intro _ _ _ f hyz f' _ hf
        subst hyz
        simp only [eqToIso_refl, Iso.refl_hom, eqToHom_refl, eY.inverse.map_id, Category.comp_id] at hf ⊢
        exact congrArg eY.inverse.map (Functor.Elements.hom_ext hf)
      exact h_eq _ _ _ rfl (by
        exact (splitUnitIsoAux_hom_app_hom p r eY p_iso a).trans (Category.comp_id _).symm)
    exact hc.trans (by
      change eY.inverse.map (eY.counitIso.inv.app a_r) ≫
          eY.unitIso.inv.app (eY.inverse.obj a_r) = 𝟙 (eY.inverse.obj a_r)
      rw [← cancel_mono (eY.unitIso.hom.app (eY.inverse.obj a_r))]
      have h1 : (eY.inverse.map (eY.counitIso.inv.app a_r) ≫ eY.unitIso.inv.app (eY.inverse.obj a_r)) ≫
          eY.unitIso.hom.app (eY.inverse.obj a_r) = eY.inverse.map (eY.counitIso.inv.app a_r) := by
        rw [Category.assoc, Iso.inv_hom_id_app]
        exact Category.comp_id _
      rw [h1]
      refine Eq.trans ?_ (Category.id_comp _).symm
      rw [← cancel_mono (eY.inverse.map (eY.counitIso.hom.app a_r))]
      rw [← Functor.map_comp, Iso.inv_hom_id_app, eY.inverse.map_id]
      exact (eY.unit_inverse_comp a_r).symm)

private theorem trivialBundleSuccEquiv {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ)
    (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 (r + 1) E)
    (htriv : E.carrier ≅
      CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
        (fun _ : ULift.{u} (Fin (r + 1)) => _root_.SheafOfModules.unit
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid)))))
    (E_r : StackFiniteLocallyFreeModule X.X)
    (bundle_r : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E_r)
    (htriv_r : E_r.carrier ≅
      CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
        (fun _ : ULift.{u} (Fin r) => _root_.SheafOfModules.unit
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid)))))
    (hY : IsDeligneMumford (bundleTotalSpace hX.1 bundle_r).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (bundleTotalSpace hX.1 bundle_r) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (bundleTotalSpace hX.1 bundle_r))
    (E_1 : StackFiniteLocallyFreeModule (bundleTotalSpace hX.1 bundle_r).X)
    (bundle_1 : AlgebraicVectorBundleTotalSpaceZeroSection
      (bundleTotalSpace hX.1 bundle_r).X hY.1 1 E_1)
    (htriv_1 : E_1.carrier ≅
      CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
        (fun _ : ULift.{u} (Fin 1) => _root_.SheafOfModules.unit
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf
              (bundleTotalSpace hX.1 bundle_r).X.toSchPseudofunctor
              (bundleTotalSpace hX.1 bundle_r).X.isGroupoid))))) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
    let π : StackOver.Hom V X := Over.homMk bundle.proj rfl
    ∃ e : StackOver.Hom V (bundleTotalSpace hY.1 bundle_1),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := V.X.toSchPseudofunctor)
          (G := X.X.toSchPseudofunctor))
        (e.left ≫ (bundleProj hY.1 bundle_1).left ≫ (bundleProj hX.1 bundle_r).left)
        π.left) := by
  intro V π
  let Y := bundleTotalSpace hX.1 bundle_r
  let p := bundleProj hX.1 bundle_r
  let L := bundleTotalSpace hY.1 bundle_1
  let q := bundleProj hY.1 bundle_1
  -- Step 1: Identify section presheaves with tuple presheaves.
  obtain ⟨secE⟩ := trivialSectionsIso X.X (r + 1) E htriv
  obtain ⟨secR⟩ := trivialSectionsIso X.X r E_r htriv_r
  obtain ⟨sec1⟩ := trivialSectionsIso Y.X 1 E_1 htriv_1
  have := bundle.represents
  have := bundle_r.represents
  have := bundle_1.represents
  let eV : (V.X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ≌ (tuplePresheaf X.X (r + 1)).Elements :=
    (sectionElementsPrecomp (Pseudofunctor.CoGrothendieck.map bundle.proj).op _ bundle.universal).asEquivalence.trans
      (Functor.Elements.equivalenceOfIso secE)
  let eY : (Y.X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ≌ (tuplePresheaf X.X r).Elements :=
    (sectionElementsPrecomp (Pseudofunctor.CoGrothendieck.map bundle_r.proj).op _ bundle_r.universal).asEquivalence.trans
      (Functor.Elements.equivalenceOfIso secR)
  let eL : (L.X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ≌ (tuplePresheaf Y.X 1).Elements :=
    (sectionElementsPrecomp (Pseudofunctor.CoGrothendieck.map bundle_1.proj).op _ bundle_1.universal).asEquivalence.trans
      (Functor.Elements.equivalenceOfIso sec1)
  let v_iso : eV.functor ⋙ Functor.Elements.π (tuplePresheaf X.X (r + 1)) ≅
      (Pseudofunctor.CoGrothendieck.map π.left).op :=
    sectionElementsPrecomp_comp_pi_iso (Pseudofunctor.CoGrothendieck.map bundle.proj).op _
      bundle.universal
  let p_iso : eY.functor ⋙ Functor.Elements.π (tuplePresheaf X.X r) ≅
      (Pseudofunctor.CoGrothendieck.map p.left).op :=
    sectionElementsPrecomp_comp_pi_iso (Pseudofunctor.CoGrothendieck.map bundle_r.proj).op _
      bundle_r.universal
  let q_iso : eL.functor ⋙ Functor.Elements.π (tuplePresheaf Y.X 1) ≅
      (Pseudofunctor.CoGrothendieck.map q.left).op :=
    sectionElementsPrecomp_comp_pi_iso (Pseudofunctor.CoGrothendieck.map bundle_1.proj).op _
      bundle_1.universal
  let splitEquiv : (tuplePresheaf X.X (r + 1)).Elements ≌ (tuplePresheaf Y.X 1).Elements :=
    splitEquivAux p.left r eY p_iso
  -- Step 3: Compose equivalences and apply `strongTrans_of_fibredFunctor`.
  let eVL_op : (V.X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ≌
      (L.X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ :=
    eV.trans (splitEquiv.trans eL.symm)
  let F_op : (V.X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ ⥤
      (L.X.toSchPseudofunctor.CoGrothendieck)ᵒᵖ :=
    eVL_op.functor
  let f : V.X.toSchPseudofunctor.CoGrothendieck ⥤ L.X.toSchPseudofunctor.CoGrothendieck :=
    eVL_op.unop.functor
  have hf_eq : f.IsEquivalence := eVL_op.unop.isEquivalence_functor
  let dropLast := dropLastAux X.X r
  let iso_q : eL.inverse ⋙ (Pseudofunctor.CoGrothendieck.map q.left).op ≅
      Functor.Elements.π (tuplePresheaf Y.X 1) :=
    Functor.isoWhiskerLeft eL.inverse q_iso.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eL.counitIso (Functor.Elements.π (tuplePresheaf Y.X 1))
  let iso_p : eY.inverse ⋙ (Pseudofunctor.CoGrothendieck.map p.left).op ≅
      Functor.Elements.π (tuplePresheaf X.X r) :=
    Functor.isoWhiskerLeft eY.inverse p_iso.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eY.counitIso (Functor.Elements.π (tuplePresheaf X.X r))
  let iso_split : splitEquiv.functor ⋙ Functor.Elements.π (tuplePresheaf Y.X 1) ≅
      dropLast ⋙ eY.inverse := Iso.refl _
  let iso_drop : dropLast ⋙ Functor.Elements.π (tuplePresheaf X.X r) ≅
      Functor.Elements.π (tuplePresheaf X.X (r + 1)) := Iso.refl _
  let over_X_op : F_op ⋙ (Pseudofunctor.CoGrothendieck.map q.left).op ⋙
      (Pseudofunctor.CoGrothendieck.map p.left).op ≅
      (Pseudofunctor.CoGrothendieck.map π.left).op :=
    (Functor.associator _ _ _) ≪≫
      Functor.isoWhiskerLeft eV.functor
        (Functor.isoWhiskerLeft splitEquiv.functor
          (Functor.isoWhiskerRight iso_q (Pseudofunctor.CoGrothendieck.map p.left).op) ≪≫
        Functor.isoWhiskerRight iso_split (Pseudofunctor.CoGrothendieck.map p.left).op ≪≫
        (Functor.associator _ _ _) ≪≫
        Functor.isoWhiskerLeft dropLast iso_p ≪≫
        iso_drop) ≪≫
      v_iso
  let over_X : f ⋙ Pseudofunctor.CoGrothendieck.map q.left ⋙
      Pseudofunctor.CoGrothendieck.map p.left ≅
      Pseudofunctor.CoGrothendieck.map π.left :=
    (NatIso.unop over_X_op).symm
  let over_base : f ⋙ Pseudofunctor.CoGrothendieck.forget L.X.toSchPseudofunctor ≅
      Pseudofunctor.CoGrothendieck.forget V.X.toSchPseudofunctor :=
    Functor.isoWhiskerRight over_X (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor)
  obtain ⟨e_left, e_iso, he_cond⟩ :=
    strongTrans_of_fibredFunctor (fun U => L.X.isGroupoid U.unop) f over_base
  have : (Pseudofunctor.CoGrothendieck.map e_left).IsEquivalence :=
    Functor.isEquivalence_of_iso e_iso.symm
  -- Step 4: Build the 2-iso `e_left ≫ q.left ≫ p.left ≅ π.left`.
  let η_map : Pseudofunctor.CoGrothendieck.map (e_left ≫ q.left ≫ p.left) ≅
      Pseudofunctor.CoGrothendieck.map π.left :=
    Pseudofunctor.CoGrothendieck.mapCompIso e_left (q.left ≫ p.left) ≪≫
      Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map e_left)
        (Pseudofunctor.CoGrothendieck.mapCompIso q.left p.left) ≪≫
      Functor.isoWhiskerRight e_iso
        (Pseudofunctor.CoGrothendieck.map q.left ⋙ Pseudofunctor.CoGrothendieck.map p.left) ≪≫
      over_X
  obtain ⟨hcell⟩ := strongTransIso_of_mapIso (e_left ≫ q.left ≫ p.left) π.left η_map
    (fun v => he_cond v)
  -- Step 5: Upgrade `e_left` to a `StackOver.Hom V L` and verify fibrewise equivalence.
  let e : StackOver.Hom V L := StackOver.Hom.mk' e_left (fun T v => by
    have happ := (hcell.hom.as.app ⟨op T⟩).toNatTrans.app v
    exact hom_eq (yoneda.obj (Spec (CommRingCat.of K)))
      ((X.toBase.app ⟨op T⟩).toFunctor.map happ))
  have heFib : e.left.IsFiberwiseEquiv :=
    isFiberwiseEquiv_of_map_isEquivalence e_left inferInstance
  exact ⟨e, heFib, ⟨hcell⟩⟩

/-! ### Main theorem -/

/-- Successor step of the nonnegative-degree core for a *globally trivial* vector
bundle: assuming the conclusion for every globally trivial rank-`1` bundle over
every base and for every globally trivial rank-`r` bundle over every base, derive
it for a globally trivial rank-`(r+1)` bundle. The total space of the rank-`r+1`
trivial bundle fibres over the total space of its rank-`r` trivial subbundle with
rank-`1` trivial fibres (the last coordinate), and flat pullback along the
composite projection is the composite of the two flat pullbacks; applying the
rank-`1` case over the intermediate total space and then the rank-`r` case over
the original base lifts every integral cycle of dimension `d + (r+1)`. -/
@[blueprint "vector_bundle_nonnegative_cycle_trivial_bundle_succ"]
theorem vectorBundleNonnegativeCycleTrivialBundleSucc
    {K : Type u} [Field K]
    (Hone : ∀ (Y : StackOver (Spec (CommRingCat.of K)))
      (hY : IsDeligneMumford Y.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
      (E' : StackFiniteLocallyFreeModule Y.X)
      (bundle' : AlgebraicVectorBundleTotalSpaceZeroSection Y.X hY.1 1 E')
      (htriv' : E'.carrier ≅
        CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
          (fun _ : ULift.{u} (Fin 1) => _root_.SheafOfModules.unit
            (TauCeti.SheafOfModules.ringCatSheaf
              (StackBigFlatSite.structureSheaf Y.X.toSchPseudofunctor Y.X.isGroupoid))))),
      let V' : StackOver (Spec (CommRingCat.of K)) := ⟨bundle'.total, bundle'.proj.vcomp Y.toBase⟩
      let π' : StackOver.Hom V' Y := Over.homMk bundle'.proj rfl
      ∀ (hV' : IsDeligneMumford V'.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack V' ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V')
        (hf' : IsFlatMorphismDMStacks π'.left) (hr' : IsPureRelativeDimensionDMStacks π'.left 1)
        (d : ℤ) (hd : 0 ≤ d)
        (W' : {W : IntegralSubstack.IntegralClosedSubstack V' //
          W.dimension = WithBot.some (Int.toNat (d + ((1 : ℕ) : ℤ)) : ℕ∞) ∧
            0 ≤ d + ((1 : ℕ) : ℤ)}),
          ∃ x : (rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 d ⧸
              rationalEquivalenceSubspace K Y hY d),
            FlatPullback K hV' hY π' hf' 1 hr' d x =
              (rationalEquivalenceSubspace K V' hV' (d + ((1 : ℕ) : ℤ))).mkQ
                (Finsupp.single W' (1 : ℚ)))
    (r : ℕ)
    (Hr : ∀ (Y : StackOver (Spec (CommRingCat.of K)))
      (hY : IsDeligneMumford Y.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
      (E' : StackFiniteLocallyFreeModule Y.X)
      (bundle' : AlgebraicVectorBundleTotalSpaceZeroSection Y.X hY.1 r E')
      (htriv' : E'.carrier ≅
        CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
          (fun _ : ULift.{u} (Fin r) => _root_.SheafOfModules.unit
            (TauCeti.SheafOfModules.ringCatSheaf
              (StackBigFlatSite.structureSheaf Y.X.toSchPseudofunctor Y.X.isGroupoid))))),
      let V' : StackOver (Spec (CommRingCat.of K)) := ⟨bundle'.total, bundle'.proj.vcomp Y.toBase⟩
      let π' : StackOver.Hom V' Y := Over.homMk bundle'.proj rfl
      ∀ (hV' : IsDeligneMumford V'.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack V' ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V')
        (hf' : IsFlatMorphismDMStacks π'.left) (hr' : IsPureRelativeDimensionDMStacks π'.left r)
        (d : ℤ) (hd : 0 ≤ d)
        (W' : {W : IntegralSubstack.IntegralClosedSubstack V' //
          W.dimension = WithBot.some (Int.toNat (d + (r : ℤ)) : ℕ∞) ∧
            0 ≤ d + (r : ℤ)}),
          ∃ x : (rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 d ⧸
              rationalEquivalenceSubspace K Y hY d),
            FlatPullback K hV' hY π' hf' r hr' d x =
              (rationalEquivalenceSubspace K V' hV' (d + (r : ℤ))).mkQ
                (Finsupp.single W' (1 : ℚ)))
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 (r + 1) E)
    (htriv : E.carrier ≅
      CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
        (fun _ : ULift.{u} (Fin (r + 1)) => _root_.SheafOfModules.unit
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))))) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
    let π : StackOver.Hom V X := Over.homMk bundle.proj rfl
    ∀ (hV : IsDeligneMumford V.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V)
      (hf : IsFlatMorphismDMStacks π.left) (hr : IsPureRelativeDimensionDMStacks π.left (r + 1))
      (d : ℤ) (hd : 0 ≤ d)
      (W : {W : IntegralSubstack.IntegralClosedSubstack V //
        W.dimension = WithBot.some (Int.toNat (d + ((r + 1 : ℕ) : ℤ)) : ℕ∞) ∧
          0 ≤ d + ((r + 1 : ℕ) : ℤ)}),
        ∃ x : (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d ⧸
            rationalEquivalenceSubspace K X hX d),
          FlatPullback K hV hX π hf (r + 1) hr d x =
            (rationalEquivalenceSubspace K V hV (d + ((r + 1 : ℕ) : ℤ))).mkQ
              (Finsupp.single W (1 : ℚ)) := by
  intro V π hV hf hr d hd W
  classical
  -- Step 1: Build the trivial rank-`r` bundle `Y → X` and the trivial rank-`1` bundle `L → Y`.
  obtain ⟨E_r, hE_r, ⟨htriv_r⟩⟩ := trivialRankModule_exists X.X r
  obtain ⟨bundle_r⟩ := bundleGeometry_totalSpaceExists X.X hX.1 r E_r hE_r
  let Y : StackOver (Spec (CommRingCat.of K)) := bundleTotalSpace hX.1 bundle_r
  let p : StackOver.Hom Y X := bundleProj hX.1 bundle_r
  have hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y :=
    bundleTotalSpace_isSeparatedDMFiniteType_overBase X hX r E_r bundle_r
  obtain ⟨hp_flat, hp_pure⟩ :=
    bundleProjection_flatPureRelativeDimension_overBase X hX r E_r bundle_r
  obtain ⟨E_1, hE_1, ⟨htriv_1⟩⟩ := trivialRankModule_exists Y.X 1
  obtain ⟨bundle_1⟩ := bundleGeometry_totalSpaceExists Y.X hY.1 1 E_1 hE_1
  let L : StackOver (Spec (CommRingCat.of K)) := bundleTotalSpace hY.1 bundle_1
  let q : StackOver.Hom L Y := bundleProj hY.1 bundle_1
  have hL : IsDeligneMumford L.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack L ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack L :=
    bundleTotalSpace_isSeparatedDMFiniteType_overBase Y hY 1 E_1 bundle_1
  obtain ⟨hq_flat, hq_pure⟩ :=
    bundleProjection_flatPureRelativeDimension_overBase Y hY 1 E_1 bundle_1
  -- Step 2: Build the fibrewise equivalence `e : V ⟶ L` over `K` with `e ≫ q ≫ p ≅ π`.
  obtain ⟨e, heFib, ⟨hcell⟩⟩ :=
    trivialBundleSuccEquiv X hX r E bundle htriv E_r bundle_r htriv_r hY E_1 bundle_1 htriv_1
  have heApp : ∀ S : Scheme.{u}, (e.left.app ⟨op S⟩).toFunctor.IsEquivalence :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mp heFib
  obtain ⟨heProper, heFlat, hePure⟩ := equiv_isProper_flat_pureDimensionZero hV hL e heFib
  -- Step 3: Set up the degrees `m = d + r` and `k = d + (r + 1) = m + 1`.
  let m : ℤ := d + (r : ℤ)
  have hm : 0 ≤ m := by omega
  let k : ℤ := d + ((r + 1 : ℕ) : ℤ)
  have hkm : k = m + ((1 : ℕ) : ℤ) := by omega
  -- Helper: surjectivity of flat pullback from generator surjectivity.
  have lift_of_gens : ∀ {A B : StackOver (Spec (CommRingCat.of K))}
      (hA : IsDeligneMumford A.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack A ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack A)
      (hB : IsDeligneMumford B.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack B ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack B)
      (f : StackOver.Hom A B) (hf' : IsFlatMorphismDMStacks f.left)
      (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n) (a : ℤ)
      (hgen : ∀ Z : {Z : IntegralSubstack.IntegralClosedSubstack A //
        Z.dimension = WithBot.some (Int.toNat (a + (n : ℤ)) : ℕ∞) ∧ 0 ≤ a + (n : ℤ)},
        ∃ u : rationalCycleGroupDMStack B hB.1 hB.2.1 hB.2.2 a ⧸
            rationalEquivalenceSubspace K B hB a,
          FlatPullback K hA hB f hf' n hn a u =
            (rationalEquivalenceSubspace K A hA (a + (n : ℤ))).mkQ (Finsupp.single Z (1 : ℚ))),
      ∀ β : rationalCycleGroupDMStack A hA.1 hA.2.1 hA.2.2 (a + (n : ℤ)) ⧸
          rationalEquivalenceSubspace K A hA (a + (n : ℤ)),
        ∃ u : rationalCycleGroupDMStack B hB.1 hB.2.1 hB.2.2 a ⧸
            rationalEquivalenceSubspace K B hB a,
          FlatPullback K hA hB f hf' n hn a u = β := by
    intro A B hA hB f hf' n hn a hgen β
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ β
    induction c using Finsupp.induction_linear with
    | zero =>
      exact ⟨0, map_zero _⟩
    | add c₁ c₂ h₁ h₂ =>
      obtain ⟨u₁, hu₁⟩ := h₁
      obtain ⟨u₂, hu₂⟩ := h₂
      refine ⟨u₁ + u₂, ?_⟩
      rw [map_add, hu₁, hu₂, ← Submodule.Quotient.mk_add]
    | single Z qval =>
      obtain ⟨u, hu⟩ := hgen Z
      refine ⟨qval • u, ?_⟩
      rw [map_smul, hu]
      change (rationalEquivalenceSubspace K A hA (a + (n : ℤ))).mkQ
          (qval • Finsupp.single Z (1 : ℚ)) =
        (rationalEquivalenceSubspace K A hA (a + (n : ℤ))).mkQ (Finsupp.single Z qval)
      simp [Finsupp.smul_single]
  -- Step 4: Push `[W]` forward to `Q(L, k)`.
  let β_L : rationalCycleGroupDMStack L hL.1 hL.2.1 hL.2.2 k ⧸
      rationalEquivalenceSubspace K L hL k :=
    (rationalEquivalenceSubspace K V hV k).mapQ
      (rationalEquivalenceSubspace K L hL k)
      (cyclePushforward hV hL e heProper k)
      (by
        rw [rationalEquivalenceSubspace_eq K V hV k]
        apply Submodule.span_le.mpr
        rintro _ ⟨W', hW', ν, f, rfl⟩
        exact principal_divisor_pushforward hV hL e heProper k W' hW' ν f)
      ((rationalEquivalenceSubspace K V hV k).mkQ (Finsupp.single W (1 : ℚ)))
  -- Step 5: Lift `β_L` to `y : Q(Y, m)` using `Hone`.
  have hβ_L_cast : ∃ y : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 m ⧸
      rationalEquivalenceSubspace K Y hY m,
      FlatPullback K hL hY q hq_flat 1 hq_pure m y =
        LinearEquiv.cast (R := ℚ)
          (M := fun t : ℤ => rationalCycleGroupDMStack L hL.1 hL.2.1 hL.2.2 t ⧸
            rationalEquivalenceSubspace K L hL t)
          hkm β_L :=
    lift_of_gens hL hY q hq_flat 1 hq_pure m
      (fun W' => Hone Y hY E_1 bundle_1 htriv_1 hL hq_flat hq_pure m hm W')
      _
  obtain ⟨y, hy⟩ := hβ_L_cast
  -- Step 6: Lift `y` to `x : Q(X, d)` using `Hr`.
  obtain ⟨x, hx⟩ :=
    lift_of_gens hY hX p hp_flat r hp_pure d
      (fun W' => Hr X hX E_r bundle_r htriv_r hY hp_flat hp_pure d hd W')
      y
  -- Step 7: Show `π^* x = [W]` by functoriality and 2-iso invariance of flat pullback.
  refine ⟨x, ?_⟩
  obtain ⟨xrep, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨hpq_flat, hpq_pure, hpq_comp⟩ :=
    flatPullbackCycleMap_comp hL hY hX q p hq_flat hp_flat 1 r hq_pure hp_pure d
  let qp : StackOver.Hom L X :=
    Over.homMk (q.left ≫ p.left) (by rw [Category.assoc, Over.w p, Over.w q])
  obtain ⟨heqp_flat, heqp_pure, heqp_comp⟩ :=
    flatPullbackCycleMap_comp hV hL hX e qp heFlat hpq_flat 0 (r + 1) hePure hpq_pure d
  let eqp : StackOver.Hom V X :=
    Over.homMk (e.left ≫ qp.left) (by
      change ((e.left ≫ qp.left) ≫ X.toOver.hom) = V.toOver.hom
      rw [Category.assoc, Over.w qp, Over.w e])
  -- Helper: cast commutes with `mkQ` and composes transitively.
  have cast_mkQ : ∀ {A : StackOver (Spec (CommRingCat.of K))}
      (hA : IsDeligneMumford A.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack A ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack A)
      {a b : ℤ} (hab : a = b)
      (z : rationalCycleGroupDMStack A hA.1 hA.2.1 hA.2.2 a),
      LinearEquiv.cast (R := ℚ)
        (M := fun t : ℤ => rationalCycleGroupDMStack A hA.1 hA.2.1 hA.2.2 t ⧸
          rationalEquivalenceSubspace K A hA t) hab
        ((rationalEquivalenceSubspace K A hA a).mkQ z) =
      (rationalEquivalenceSubspace K A hA b).mkQ
        (cast (congrArg (rationalCycleGroupDMStack A hA.1 hA.2.1 hA.2.2) hab) z) := by
    intro A hA a b hab z
    subst hab
    rfl
  have cast_cancel : ∀ {A : StackOver (Spec (CommRingCat.of K))}
      (hA : IsDeligneMumford A.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack A ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack A)
      {a b : ℤ} (hab : a = b)
      (z : rationalCycleGroupDMStack A hA.1 hA.2.1 hA.2.2 a ⧸
        rationalEquivalenceSubspace K A hA a),
      LinearEquiv.cast (R := ℚ)
        (M := fun t : ℤ => rationalCycleGroupDMStack A hA.1 hA.2.1 hA.2.2 t ⧸
          rationalEquivalenceSubspace K A hA t) hab.symm
        (LinearEquiv.cast (R := ℚ)
          (M := fun t : ℤ => rationalCycleGroupDMStack A hA.1 hA.2.1 hA.2.2 t ⧸
            rationalEquivalenceSubspace K A hA t) hab z) = z := by
    intro A hA a b hab z
    subst hab
    rfl
  have cast_eq_trans : ∀ {A : StackOver (Spec (CommRingCat.of K))}
      (hA : IsDeligneMumford A.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack A ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack A)
      {a b c : ℤ} (hab : a = b) (hbc : b = c)
      (z : rationalCycleGroupDMStack A hA.1 hA.2.1 hA.2.2 a ⧸
        rationalEquivalenceSubspace K A hA a),
      LinearEquiv.cast (R := ℚ)
        (M := fun t : ℤ => rationalCycleGroupDMStack A hA.1 hA.2.1 hA.2.2 t ⧸
          rationalEquivalenceSubspace K A hA t) hbc
        (LinearEquiv.cast (R := ℚ)
          (M := fun t : ℤ => rationalCycleGroupDMStack A hA.1 hA.2.1 hA.2.2 t ⧸
            rationalEquivalenceSubspace K A hA t) hab z) =
      LinearEquiv.cast (R := ℚ)
        (M := fun t : ℤ => rationalCycleGroupDMStack A hA.1 hA.2.1 hA.2.2 t ⧸
          rationalEquivalenceSubspace K A hA t) (hab.trans hbc) z := by
    intro A hA a b c hab hbc z
    subst hab; subst hbc
    rfl
  -- From `hx` and `hy`, `e^* (q^* (p^* x)) = [W]`.
  have hcancel : LinearEquiv.cast (R := ℚ)
      (M := fun t : ℤ => rationalCycleGroupDMStack V hV.1 hV.2.1 hV.2.2 t ⧸
        rationalEquivalenceSubspace K V hV t)
      (Int.add_zero k)
      (FlatPullback K hV hL e heFlat 0 hePure k β_L) =
    (rationalEquivalenceSubspace K V hV k).mkQ (Finsupp.single W (1 : ℚ)) :=
    equivPushforwardPullbackCycleQuotient hV hL e heApp heProper heFlat hePure k _
  have hstep_qp :
      FlatPullback K hL hX qp hpq_flat (r + 1) hpq_pure d
        ((rationalEquivalenceSubspace K X hX d).mkQ xrep) = β_L := by
    have hcomp_q :
        LinearEquiv.cast (R := ℚ)
          (M := fun t : ℤ => rationalCycleGroupDMStack L hL.1 hL.2.1 hL.2.2 t ⧸
            rationalEquivalenceSubspace K L hL t)
          (show d + ((r + 1 : ℕ) : ℤ) = (d + (r : ℤ)) + ((1 : ℕ) : ℤ) by omega)
          (FlatPullback K hL hX qp hpq_flat (r + 1) hpq_pure d
            ((rationalEquivalenceSubspace K X hX d).mkQ xrep)) =
        FlatPullback K hL hY q hq_flat 1 hq_pure m
          (FlatPullback K hY hX p hp_flat r hp_pure d
            ((rationalEquivalenceSubspace K X hX d).mkQ xrep)) := by
      rw [FlatPullback_mkQ hL hX qp hpq_flat (r + 1) hpq_pure d,
        FlatPullback_mkQ hL hY q hq_flat 1 hq_pure m,
        FlatPullback_mkQ hY hX p hp_flat r hp_pure d]
      change LinearEquiv.cast (R := ℚ)
          (M := fun t : ℤ => rationalCycleGroupDMStack L hL.1 hL.2.1 hL.2.2 t ⧸
            rationalEquivalenceSubspace K L hL t)
          (show d + ((r + 1 : ℕ) : ℤ) = (d + (r : ℤ)) + ((1 : ℕ) : ℤ) by omega)
          ((rationalEquivalenceSubspace K L hL (d + ((r + 1 : ℕ) : ℤ))).mkQ
            (flatPullbackCycleMap hL hX qp hpq_flat (r + 1) hpq_pure _ d xrep)) =
        (rationalEquivalenceSubspace K L hL (m + ((1 : ℕ) : ℤ))).mkQ
          (flatPullbackCycleMap hL hY q hq_flat 1 hq_pure _ m
            (flatPullbackCycleMap hY hX p hp_flat r hp_pure _ d xrep))
      rw [cast_mkQ]
      exact congrArg _ (hpq_comp xrep)
    have hx' : FlatPullback K hY hX p hp_flat r hp_pure d
        ((rationalEquivalenceSubspace K X hX d).mkQ xrep) = y := hx
    rw [hx', hy] at hcomp_q
    have hsymm := congrArg (LinearEquiv.cast (R := ℚ)
      (M := fun t : ℤ => rationalCycleGroupDMStack L hL.1 hL.2.1 hL.2.2 t ⧸
        rationalEquivalenceSubspace K L hL t)
      hkm.symm) hcomp_q
    simpa only [cast_cancel] using hsymm
  have hstep_eqp :
      FlatPullback K hV hX eqp heqp_flat (r + 1) heqp_pure d
        ((rationalEquivalenceSubspace K X hX d).mkQ xrep) =
      (rationalEquivalenceSubspace K V hV k).mkQ (Finsupp.single W (1 : ℚ)) := by
    have hcomp_e :
        LinearEquiv.cast (R := ℚ)
          (M := fun t : ℤ => rationalCycleGroupDMStack V hV.1 hV.2.1 hV.2.2 t ⧸
            rationalEquivalenceSubspace K V hV t)
          (show d + (((r + 1) + 0 : ℕ) : ℤ) = k + ((0 : ℕ) : ℤ) by omega)
          (FlatPullback K hV hX eqp heqp_flat ((r + 1) + 0) heqp_pure d
            ((rationalEquivalenceSubspace K X hX d).mkQ xrep)) =
        FlatPullback K hV hL e heFlat 0 hePure k
          (FlatPullback K hL hX qp hpq_flat (r + 1) hpq_pure d
            ((rationalEquivalenceSubspace K X hX d).mkQ xrep)) := by
      rw [FlatPullback_mkQ hV hX eqp heqp_flat ((r + 1) + 0) heqp_pure d,
        FlatPullback_mkQ hV hL e heFlat 0 hePure k,
        FlatPullback_mkQ hL hX qp hpq_flat (r + 1) hpq_pure d]
      change LinearEquiv.cast (R := ℚ)
          (M := fun t : ℤ => rationalCycleGroupDMStack V hV.1 hV.2.1 hV.2.2 t ⧸
            rationalEquivalenceSubspace K V hV t)
          (show d + (((r + 1) + 0 : ℕ) : ℤ) = k + ((0 : ℕ) : ℤ) by omega)
          ((rationalEquivalenceSubspace K V hV (d + (((r + 1) + 0 : ℕ) : ℤ))).mkQ
            (flatPullbackCycleMap hV hX eqp heqp_flat ((r + 1) + 0) heqp_pure _ d xrep)) =
        (rationalEquivalenceSubspace K V hV (k + ((0 : ℕ) : ℤ))).mkQ
          (flatPullbackCycleMap hV hL e heFlat 0 hePure _ k
            (flatPullbackCycleMap hL hX qp hpq_flat (r + 1) hpq_pure _ d xrep))
      rw [cast_mkQ]
      exact congrArg _ (heqp_comp xrep)
    rw [hstep_qp] at hcomp_e
    have hcast_e := congrArg (LinearEquiv.cast (R := ℚ)
      (M := fun t : ℤ => rationalCycleGroupDMStack V hV.1 hV.2.1 hV.2.2 t ⧸
        rationalEquivalenceSubspace K V hV t)
      (Int.add_zero k)) hcomp_e
    rw [hcancel] at hcast_e
    rw [cast_eq_trans] at hcast_e
    simpa only [LinearEquiv.cast_apply, cast_eq] using hcast_e
  -- Compare `eqp` and `π` via `hcell`.
  have hcell' : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := V.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor)) eqp.left π.left := hcell
  have heq_map := flatPullbackCycleMap_eq_of_twoIso hV hX eqp π hcell'
    heqp_flat hf (r + 1) heqp_pure hr d
  rw [← hstep_eqp]
  rw [FlatPullback_mkQ hV hX eqp heqp_flat (r + 1) heqp_pure d,
    FlatPullback_mkQ hV hX π hf (r + 1) hr d]
  change (rationalEquivalenceSubspace K V hV k).mkQ
      (flatPullbackCycleMap hV hX π hf (r + 1) hr _ d xrep) =
    (rationalEquivalenceSubspace K V hV k).mkQ
      (flatPullbackCycleMap hV hX eqp heqp_flat (r + 1) heqp_pure _ d xrep)
  exact congrArg (fun φ => (rationalEquivalenceSubspace K V hV k).mkQ (φ xrep)) heq_map.symm

end HodgeAtoms.Stack
