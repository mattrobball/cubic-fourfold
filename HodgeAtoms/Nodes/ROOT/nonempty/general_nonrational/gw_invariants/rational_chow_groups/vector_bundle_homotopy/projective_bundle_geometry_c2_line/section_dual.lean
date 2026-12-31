module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.dual_twist
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualizedSquare

public section

open AlgebraicGeometry CategoryTheory Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The identification `s^* π^* E ≅ E` of finite locally free sheaves for a section `s` of `π`. -/
noncomputable def finiteLocallyFreeSectionIso {T P : Scheme.{u}} {π : P ⟶ T} {s : T ⟶ P}
    (hs : s ≫ π = 𝟙 T) (E : FiniteLocallyFreeSheaf T) :
    (FiniteLocallyFreeSheaf.pullback s).obj ((FiniteLocallyFreeSheaf.pullback π).obj E) ≅ E :=
  (FiniteLocallyFreeSheaf.pullbackComp s π).app E ≪≫
    eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E) hs) ≪≫
    (FiniteLocallyFreeSheaf.pullbackId T).app E

/-- The underlying module of a twice pulled back finite locally free sheaf. -/
theorem finiteLocallyFree_pullback_pullback_obj {T P Q : Scheme.{u}} (s : Q ⟶ P) (π : P ⟶ T)
    (E : FiniteLocallyFreeSheaf T) :
    ((FiniteLocallyFreeSheaf.pullback s).obj ((FiniteLocallyFreeSheaf.pullback π).obj E)).obj =
      (Scheme.Modules.pullback π ⋙ Scheme.Modules.pullback s).obj E.obj :=
  (FiniteLocallyFreeSheaf.pullback_obj_obj s _).trans
    (congrArg (Scheme.Modules.pullback s).obj (FiniteLocallyFreeSheaf.pullback_obj_obj π E))

/-- On underlying modules `finiteLocallyFreeSectionIso` is the identification of module
pullbacks. -/
theorem finiteLocallyFreeSectionIso_hom_hom {T P : Scheme.{u}} {π : P ⟶ T} {s : T ⟶ P}
    (hs : s ≫ π = 𝟙 T) (E : FiniteLocallyFreeSheaf T) :
    (finiteLocallyFreeSectionIso hs E).hom.hom =
      eqToHom (finiteLocallyFree_pullback_pullback_obj s π E) ≫
        (Scheme.Modules.pullbackCompIsoId hs).hom.app E.obj := by
  have h : ∀ {f g : T ⟶ T} (hfg : f = g), (eqToIso
      (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E) hfg)).hom.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E) ≫
        (Scheme.Modules.pullbackCongr hfg).hom.app E.obj ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g E).symm := by
    intro f g hfg
    subst hfg
    simp [Scheme.Modules.pullbackCongr]
  simp only [finiteLocallyFreeSectionIso, Iso.trans_hom, Iso.app_hom,
    ObjectProperty.FullSubcategory.comp_hom, h hs, FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom,
    FiniteLocallyFreeSheaf.pullbackId_app_hom_hom, Scheme.Modules.pullbackCompIsoId_hom_app,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The dual-pullback comparison along a morphism equal to the identity. -/
theorem pullbackDualIso_hom_of_eq_id {T : Scheme.{u}} {p : T ⟶ T} (hp : p = 𝟙 T)
    (E : FiniteLocallyFreeSheaf T) :
    (FiniteLocallyFreeSheaf.pullbackDualIso p E).hom =
      (eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E.dual) hp) ≪≫
          (FiniteLocallyFreeSheaf.pullbackId T).app E.dual).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E) hp) ≪≫
            (FiniteLocallyFreeSheaf.pullbackId T).app E).hom.op := by
  subst hp
  have h := FiniteLocallyFreeSheaf.pullbackDualIso_hom_id E
  have h2 : FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E).op ≫
      FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E).op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, Iso.hom_inv_id_app, op_id]
    exact CategoryTheory.Functor.map_id _ _
  simp only [eqToIso_refl, Iso.refl_trans, Iso.app_hom]
  refine Eq.trans ?_ (congrArg (· ≫ FiniteLocallyFreeSheaf.dualFunctor.map
    ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E).op) h)
  exact ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h2).trans (Category.comp_id _))).symm

/-- The identifications `s^* π^* E ≅ E` and `s^* π^* E^∨ ≅ E^∨` correspond under duality. -/
theorem finiteLocallyFreeSectionIso_dual {T P : Scheme.{u}} {π : P ⟶ T} {s : T ⟶ P}
    (hs : s ≫ π = 𝟙 T) (E : FiniteLocallyFreeSheaf T) :
    (FiniteLocallyFreeSheaf.pullback s).map (FiniteLocallyFreeSheaf.pullbackDualIso π E).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso s
          ((FiniteLocallyFreeSheaf.pullback π).obj E)).hom =
      (finiteLocallyFreeSectionIso hs E.dual).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map (finiteLocallyFreeSectionIso hs E).hom.op := by
  have h1 := FiniteLocallyFreeSheaf.pullbackDualIso_hom_comp s π E
  rw [pullbackDualIso_hom_of_eq_id hs E] at h1
  have h2 := congrArg (fun k => (FiniteLocallyFreeSheaf.pullbackComp s π).hom.app E.dual ≫ k) h1
  have h3 := Iso.hom_inv_id_app_assoc (FiniteLocallyFreeSheaf.pullbackComp s π) E.dual
    ((FiniteLocallyFreeSheaf.pullback s).map (FiniteLocallyFreeSheaf.pullbackDualIso π E).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso s
          ((FiniteLocallyFreeSheaf.pullback π).obj E)).hom)
  refine (h2.trans h3).symm.trans ?_
  have hr : ∀ {a b c d e : FiniteLocallyFreeSheaf T} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d)
      (l : d ⟶ e), f ≫ (g ≫ k) ≫ l = (f ≫ g) ≫ k ≫ l := fun f g k l => by
    simp only [Category.assoc]
  refine (hr _ _ _ _).trans (congrArg ((finiteLocallyFreeSectionIso hs E.dual).hom ≫ ·) ?_)
  exact (CategoryTheory.Functor.map_comp (FiniteLocallyFreeSheaf.dualFunctor (X := T))
    (eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E) hs) ≪≫
      (FiniteLocallyFreeSheaf.pullbackId T).app E).hom.op
    ((FiniteLocallyFreeSheaf.pullbackComp s π).hom.app E).op).symm

/-- A subsheaf of `π^* E` dual to a quotient of `π^* E^∨` pulls back along a section to the
subsheaf of `E` dual to the pulled-back quotient of `E^∨`. -/
theorem section_incl_eq_dual {T P : Scheme.{u}} {π : P ⟶ T} {s : T ⟶ P} (hs : s ≫ π = 𝟙 T)
    (E : FiniteLocallyFreeSheaf T) {L O : FiniteLocallyFreeSheaf P}
    (i : L ⟶ (FiniteLocallyFreeSheaf.pullback π).obj E)
    (Q : (FiniteLocallyFreeSheaf.pullback π).obj E.dual ⟶ O) (l : L ≅ O.dual)
    (h : (FiniteLocallyFreeSheaf.pullbackDualIso π E).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map i.op =
      Q ≫ (FiniteLocallyFreeSheaf.evalIso O).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map (X := op O.dual) (Y := op L) l.hom.op) :
    (FiniteLocallyFreeSheaf.pullback s).map i ≫ (finiteLocallyFreeSectionIso hs E).hom =
      ((FiniteLocallyFreeSheaf.pullback s).mapIso l ≪≫
          FiniteLocallyFreeSheaf.pullbackDualIso s O).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (X := op ((FiniteLocallyFreeSheaf.pullback s).obj O)) (Y := op E.dual)
          ((finiteLocallyFreeSectionIso hs E.dual).inv ≫
            (FiniteLocallyFreeSheaf.pullback s).map Q).op ≫
        (FiniteLocallyFreeSheaf.evalIso E).inv := by
  have : (FiniteLocallyFreeSheaf.dualFunctor (X := T)).IsEquivalence :=
    inferInstanceAs (FiniteLocallyFreeSheaf.dualEquiv (X := T)).inverse.IsEquivalence
  refine HodgeAtoms.map_comp_eq_dual_quotient
    (FiniteLocallyFreeSheaf.dualFunctor (X := P)) (FiniteLocallyFreeSheaf.dualFunctor (X := T))
    FiniteLocallyFreeSheaf.evalIso FiniteLocallyFreeSheaf.evalIso
    (fun f => FiniteLocallyFreeSheaf.evalIso_naturality f)
    (fun X => FiniteLocallyFreeSheaf.evalIso_hom_dual_comp_dualFunctor_map X)
    (FiniteLocallyFreeSheaf.pullback s) (fun X => FiniteLocallyFreeSheaf.pullbackDualIso s X)
    (fun f => FiniteLocallyFreeSheaf.pullbackDualIso_naturality s f) (fun X => ?_)
    (FiniteLocallyFreeSheaf.pullbackDualIso π E) (finiteLocallyFreeSectionIso hs E)
    (finiteLocallyFreeSectionIso hs E.dual) (finiteLocallyFreeSectionIso_dual hs E) i Q l h
  refine (pullback_evalIso_pullbackDualIso s X).trans (congrArg (_ ≫ ·) ?_)
  apply ObjectProperty.hom_ext
  rw [FiniteLocallyFreeSheaf.dualFunctor_map_hom]
  rfl

end HodgeAtoms.Stack
