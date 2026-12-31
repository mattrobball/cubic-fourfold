module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_scheme

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section TautologicalCompatibility

/-- The dual of the composition comparison followed by the dual of its inverse is the identity. -/
theorem schemeTautDualCompat_hid {T S' : Scheme.{u}} (π' : S' ⟶ T)
    (E : FiniteLocallyFreeSheaf T) :
    FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E).op ≫
      FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).inv.app E).op = 𝟙 _ := by
  erw [← Functor.map_comp, ← op_comp, Iso.inv_hom_id_app, op_id]
  exact CategoryTheory.Functor.map_id _ _

/-- Precomposing `pullbackDualIso_hom_comp` along `π' ≫ 𝟙 T` with the composition
comparison of `E.dual` cancels the inverse comparison. -/
theorem schemeTautDualCompat_key {T S' : Scheme.{u}} (π' : S' ⟶ T)
    (E : FiniteLocallyFreeSheaf T) :
    (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ 𝟙 T) E).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E).op =
      (FiniteLocallyFreeSheaf.pullback π').map
          (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso π'
          ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E)).hom := by
  have h' := congrArg (fun m => (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫ m)
    (FiniteLocallyFreeSheaf.pullbackDualIso_hom_comp π' (𝟙 T) E)
  erw [Iso.hom_inv_id_app_assoc] at h'
  exact h'

/-- Cancelling the dual composition comparison in `schemeTautDualCompat_key` leaves the
comparison along `π' ≫ 𝟙 T` as the pullbacks along `𝟙 T` and `π'` followed by the dual of
the inverse comparison. -/
theorem schemeTautDualCompat_key2 {T S' : Scheme.{u}} (π' : S' ⟶ T)
    (E : FiniteLocallyFreeSheaf T) :
    (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ 𝟙 T) E).hom =
      (FiniteLocallyFreeSheaf.pullback π').map
          (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso π'
          ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E)).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).inv.app E).op := by
  have h' := congrArg (fun m => m ≫ FiniteLocallyFreeSheaf.dualFunctor.map
    ((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).inv.app E).op) (schemeTautDualCompat_key π' E)
  have hstep : ((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ 𝟙 T) E).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E).op) ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).inv.app E).op =
      (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ 𝟙 T) E).hom :=
    (Category.assoc _ _ _).trans ((congrArg (fun m =>
        (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫ m)
        (Category.assoc _ _ _)).trans
      ((congrArg (fun m => (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫
          ((FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ 𝟙 T) E).hom ≫ m))
        (schemeTautDualCompat_hid π' E)).trans
        (congrArg (fun m => (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫ m)
          (Category.comp_id _))))
  exact hstep.symm.trans (h'.trans (Category.assoc _ _ _))

/-- Left-hand side of `schemeTautDualCompat_alpha`, expanded through
`pullbackDualIso_hom_comp` and the congruence compatibility. -/
theorem schemeTautDualCompat_alpha_lhs {T S S' : Scheme.{u}} (E : FiniteLocallyFreeSheaf T)
    (f : S' ⟶ S) (π : S ⟶ T) (π' : S' ⟶ T) (hsq : f ≫ π = π' ≫ 𝟙 T)
    (αEd : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual) ≅
      (FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E.dual))
    (hαEd : αEd = (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).app E.dual ≪≫
      finiteLocallyFreePullbackCongr hsq.symm E.dual ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp f π).symm.app E.dual)
    (P2 : (FiniteLocallyFreeSheaf.pullback f).obj
        ((FiniteLocallyFreeSheaf.pullback π).obj E.dual) ≅
      ((FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E)).dual)
    (hP2 : P2 = (FiniteLocallyFreeSheaf.pullback f).mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso π E) ≪≫
      FiniteLocallyFreeSheaf.pullbackDualIso f ((FiniteLocallyFreeSheaf.pullback π).obj E)) :
    αEd.hom ≫ P2.hom =
      (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ 𝟙 T) E).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (finiteLocallyFreePullbackCongr hsq.symm E).inv.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E).op := by
  have hcomp2 := FiniteLocallyFreeSheaf.pullbackDualIso_hom_comp f π E
  have hcongr := finiteLocallyFree_pullbackDualIso_congr hsq.symm E
  have step1 : αEd.hom ≫ P2.hom =
      (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫
        (finiteLocallyFreePullbackCongr hsq.symm E.dual).hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp f π).inv.app E.dual ≫
        (FiniteLocallyFreeSheaf.pullback f).map
          (FiniteLocallyFreeSheaf.pullbackDualIso π E).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f
          ((FiniteLocallyFreeSheaf.pullback π).obj E)).hom := by
    rw [hαEd, hP2]
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
  have step2 : (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫
        (finiteLocallyFreePullbackCongr hsq.symm E.dual).hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp f π).inv.app E.dual ≫
        (FiniteLocallyFreeSheaf.pullback f).map
          (FiniteLocallyFreeSheaf.pullbackDualIso π E).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f
          ((FiniteLocallyFreeSheaf.pullback π).obj E)).hom =
      (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫
        (finiteLocallyFreePullbackCongr hsq.symm E.dual).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E).op :=
    congrArg (fun m => (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫
      (finiteLocallyFreePullbackCongr hsq.symm E.dual).hom ≫ m) hcomp2.symm
  have step3 : (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫
        (finiteLocallyFreePullbackCongr hsq.symm E.dual).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E).op =
      (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫
        (((finiteLocallyFreePullbackCongr hsq.symm E.dual).hom ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).hom) ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E).op) :=
    congrArg (fun m => (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫ m)
      (Category.assoc _ _ _).symm
  have step4 : (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫
        (((finiteLocallyFreePullbackCongr hsq.symm E.dual).hom ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).hom) ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E).op) =
      (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫
        (((FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ 𝟙 T) E).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            (finiteLocallyFreePullbackCongr hsq.symm E).inv.op) ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E).op) :=
    congrArg (fun m => (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫ m)
      ((reassoc_of% hcongr) (FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E).op))
  have step5 : (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫
        (((FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ 𝟙 T) E).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            (finiteLocallyFreePullbackCongr hsq.symm E).inv.op) ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E).op) =
      (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ 𝟙 T) E).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (finiteLocallyFreePullbackCongr hsq.symm E).inv.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E).op :=
    congrArg (fun m => (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).hom.app E.dual ≫ m)
      (Category.assoc _ _ _)
  exact step1.trans (step2.trans (step3.trans (step4.trans step5)))

/-- Dualizing the inverse of `αE` splits into the duals of its three factors. -/
theorem schemeTautDualCompat_alpha_hinv {T S S' : Scheme.{u}} (E : FiniteLocallyFreeSheaf T)
    (f : S' ⟶ S) (π : S ⟶ T) (π' : S' ⟶ T) (hsq : f ≫ π = π' ≫ 𝟙 T)
    (αE : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E) ≅
      (FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E))
    (hαE : αE = (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).app E ≪≫
      finiteLocallyFreePullbackCongr hsq.symm E ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp f π).symm.app E) :
    FiniteLocallyFreeSheaf.dualFunctor.map αE.inv.op =
      FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).inv.app E).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (finiteLocallyFreePullbackCongr hsq.symm E).inv.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E).op := by
  have hinv1 : αE.inv =
      (FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E ≫
        (finiteLocallyFreePullbackCongr hsq.symm E).inv ≫
        (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).inv.app E := by
    rw [hαE]
    have hC : (((FiniteLocallyFreeSheaf.pullbackComp f π).symm).app E).inv =
        (FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E := by
      simp only [Iso.app_inv, Iso.symm_inv]
    exact (Iso.trans_inv _ _).trans ((congrArg (fun m => m ≫
        ((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).app E).inv)
        ((Iso.trans_inv _ _).trans (congrArg (fun m => m ≫
          (finiteLocallyFreePullbackCongr hsq.symm E).inv) hC))).trans
      ((Category.assoc _ _ _).trans (congrArg (fun m =>
        (FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E ≫ m)
        (congrArg (fun m => (finiteLocallyFreePullbackCongr hsq.symm E).inv ≫ m)
          (Iso.app_inv _ _)))))
  have hdual : FiniteLocallyFreeSheaf.dualFunctor.map
        (((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E ≫
          (finiteLocallyFreePullbackCongr hsq.symm E).inv ≫
          (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).inv.app E).op) =
      FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).inv.app E).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (finiteLocallyFreePullbackCongr hsq.symm E).inv.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E).op :=
    (congrArg FiniteLocallyFreeSheaf.dualFunctor.map
      (op_comp.trans (congrArg (fun m => m ≫
        ((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E).op) op_comp))).trans
      ((Functor.map_comp _ _ _).trans ((congrArg (fun m => m ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E).op)
          (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _)))
  rw [hinv1]
  exact hdual

/-- Right-hand side of `schemeTautDualCompat_alpha`, expanded through the definitions
of `P1` and `αE`. -/
theorem schemeTautDualCompat_alpha_rhs {T S S' : Scheme.{u}} (E : FiniteLocallyFreeSheaf T)
    (f : S' ⟶ S) (π : S ⟶ T) (π' : S' ⟶ T) (hsq : f ≫ π = π' ≫ 𝟙 T)
    (αE : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E) ≅
      (FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E))
    (hαE : αE = (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).app E ≪≫
      finiteLocallyFreePullbackCongr hsq.symm E ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp f π).symm.app E)
    (P1 : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual) ≅
      ((FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E)).dual)
    (hP1 : P1 = (FiniteLocallyFreeSheaf.pullback π').mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E) ≪≫
      FiniteLocallyFreeSheaf.pullbackDualIso π' ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E)) :
    P1.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map αE.inv.op =
      ((FiniteLocallyFreeSheaf.pullback π').map
          (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso π'
          ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E)).hom) ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).inv.app E).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (finiteLocallyFreePullbackCongr hsq.symm E).inv.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E).op := by
  have hP1hom : P1.hom = (FiniteLocallyFreeSheaf.pullback π').map
        (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E).hom ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso π'
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E)).hom := by
    rw [hP1]
    simp only [Iso.trans_hom, Functor.mapIso_hom]
  have hinv := schemeTautDualCompat_alpha_hinv E f π π' hsq αE hαE
  exact (congrArg (fun m => m ≫ FiniteLocallyFreeSheaf.dualFunctor.map αE.inv.op) hP1hom).trans
    (congrArg (fun m => ((FiniteLocallyFreeSheaf.pullback π').map
          (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso π'
          ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E)).hom) ≫ m) hinv)

/-- Dualizing the quotient compatibility: the comparison `αEd` intertwines the
pullback-dual isomorphisms `P1` and `P2` via `dualFunctor.map αE.inv.op`. -/
theorem schemeTautDualCompat_alpha {T S S' : Scheme.{u}} (E : FiniteLocallyFreeSheaf T)
    (f : S' ⟶ S) (π : S ⟶ T) (π' : S' ⟶ T) (hsq : f ≫ π = π' ≫ 𝟙 T)
    (αE : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E) ≅
      (FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E))
    (hαE : αE = (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).app E ≪≫
      finiteLocallyFreePullbackCongr hsq.symm E ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp f π).symm.app E)
    (αEd : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual) ≅
      (FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E.dual))
    (hαEd : αEd = (FiniteLocallyFreeSheaf.pullbackComp π' (𝟙 T)).app E.dual ≪≫
      finiteLocallyFreePullbackCongr hsq.symm E.dual ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp f π).symm.app E.dual)
    (P1 : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual) ≅
      ((FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E)).dual)
    (hP1 : P1 = (FiniteLocallyFreeSheaf.pullback π').mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E) ≪≫
      FiniteLocallyFreeSheaf.pullbackDualIso π' ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E))
    (P2 : (FiniteLocallyFreeSheaf.pullback f).obj
        ((FiniteLocallyFreeSheaf.pullback π).obj E.dual) ≅
      ((FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E)).dual)
    (hP2 : P2 = (FiniteLocallyFreeSheaf.pullback f).mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso π E) ≪≫
      FiniteLocallyFreeSheaf.pullbackDualIso f ((FiniteLocallyFreeSheaf.pullback π).obj E)) :
    αEd.hom ≫ P2.hom = P1.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map αE.inv.op :=
  (schemeTautDualCompat_alpha_lhs E f π π' hsq αEd hαEd P2 hP2).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ FiniteLocallyFreeSheaf.dualFunctor.map
            (finiteLocallyFreePullbackCongr hsq.symm E).inv.op ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E).op)
          (schemeTautDualCompat_key2 π' E)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (fun m => (FiniteLocallyFreeSheaf.pullback π').map
                (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E).hom ≫ m)
              (Category.assoc _ _ _)).trans
            ((Category.assoc _ _ _).symm.trans
              (schemeTautDualCompat_alpha_rhs E f π π' hsq αE hαE P1 hP1).symm)))))

/-- The pullback-dual isomorphism intertwines `ψd` with the dual of `θ` after pulling
back along `π'`. -/
theorem schemeTautDualCompat_pullback {T S' : Scheme.{u}} (E E' : FiniteLocallyFreeSheaf T)
    (θ : E' ⟶ E) (π' : S' ⟶ T)
    (ψd : (FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual ⟶ E'.dual)
    (hψd : ψd = (FiniteLocallyFreeSheaf.pullbackId T).hom.app E.dual ≫
      FiniteLocallyFreeSheaf.dualFunctor.map θ.op)
    (P1 : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual) ≅
      ((FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E)).dual)
    (hP1 : P1 = (FiniteLocallyFreeSheaf.pullback π').mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E) ≪≫
      FiniteLocallyFreeSheaf.pullbackDualIso π' ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E)) :
    (FiniteLocallyFreeSheaf.pullback π').map ψd ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso π' E').hom =
      P1.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullback π').map ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E)).op ≫
      FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback π').map θ).op := by
  rw [hψd, hP1]
  have hmap : (FiniteLocallyFreeSheaf.pullback π').map
        ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E.dual ≫
          FiniteLocallyFreeSheaf.dualFunctor.map θ.op) =
      (FiniteLocallyFreeSheaf.pullback π').map
          ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E.dual) ≫
        (FiniteLocallyFreeSheaf.pullback π').map
          (FiniteLocallyFreeSheaf.dualFunctor.map θ.op) := Functor.map_comp _ _ _
  have hmap2 : (FiniteLocallyFreeSheaf.pullback π').map
        ((FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E).op) =
      (FiniteLocallyFreeSheaf.pullback π').map
          (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E).hom ≫
        (FiniteLocallyFreeSheaf.pullback π').map
          (FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E).op) := Functor.map_comp _ _ _
  erw [hmap, Category.assoc, FiniteLocallyFreeSheaf.pullbackDualIso_naturality π' θ,
    ← FiniteLocallyFreeSheaf.pullbackDualIso_hom_id E, hmap2,
    Category.assoc ((FiniteLocallyFreeSheaf.pullback π').map
        (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E).hom)
      ((FiniteLocallyFreeSheaf.pullback π').map
        (FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E).op))
      ((FiniteLocallyFreeSheaf.pullbackDualIso π' E).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback π').map θ).op),
    ← Category.assoc ((FiniteLocallyFreeSheaf.pullback π').map
        (FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E).op))
      ((FiniteLocallyFreeSheaf.pullbackDualIso π' E).hom)
      (FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullback π').map θ).op),
    reassoc_of% FiniteLocallyFreeSheaf.pullbackDualIso_naturality π'
      ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E),
    Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc (FiniteLocallyFreeSheaf.pullbackDualIso π'
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E)).hom
      (FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullback π').map
          ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E)).op)
      (FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullback π').map θ).op),
    ← Category.assoc ((FiniteLocallyFreeSheaf.pullback π').map
        (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E).hom)
      (FiniteLocallyFreeSheaf.pullbackDualIso π'
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E)).hom
      (FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback π').map
            ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E)).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback π').map θ).op)]

end TautologicalCompatibility

end HodgeAtoms.Stack
