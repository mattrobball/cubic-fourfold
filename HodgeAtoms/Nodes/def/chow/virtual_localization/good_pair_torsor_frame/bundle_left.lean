module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.bundle_square
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.face.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_support
public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The small étale module of a bundle on a stack. -/
local notation "et[" X ", " E "]" =>
  (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
    (stackFiniteLocallyFree_toEtale E)
/-- The map of small étale modules given by a map of bundles. -/
local notation "etMap[" X ", " A ", " B ", " f "]" =>
  (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
    (stackFiniteLocallyFree_toEtaleMap (M₀ := A) (M₁ := B) f)
/-- The pullback of a bundle along a map of stacks. -/
local notation "pb[" A ", " B ", " g ", " E "]" =>
  stackFiniteLocallyFree_pullback (Z := A) (Y := B) g E
/-- The comparison of the étale pullback of a bundle with the étale module of its pullback. -/
local notation "cmp[" Y ", " X ", " g ", " hX ", " hY ", " E "]" =>
  (show (dmModulePullback g hX hY).obj et[X, E] ⟶ et[Y, pb[Y, X, g, E]] from by
    unfold dmModulePullback
    exact stackFiniteLocallyFree_etalePullbackComparison g hX hY E)

variable {P Z F Q : StackInGroupoids.{u}}
    (c : StackInGroupoids.Hom P Z) (q : StackInGroupoids.Hom Z Q)
    (p : StackInGroupoids.Hom P F) (t : StackInGroupoids.Hom F Q)
    (e : @Iso (P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (c.vcomp q) (p.vcomp t))
    (hZ : IsDeligneMumford Z) (hF : IsDeligneMumford F) (hP : IsDeligneMumford P)
    (D : StackFiniteLocallyFreeModule Q)

/-- The carrier map of a cell pulled back along a map on the left is the carrier map of
the whiskered cell, after the two pullback composition comparisons. -/
theorem etaleBundleSquare_whiskerLeft_cell {R : StackInGroupoids.{u}}
    (r : StackInGroupoids.Hom R P) :
    stackFiniteLocallyFree_pullbackMap r (stackModuleCellMap c q p t e D) ≫
        (stackFiniteLocallyFree_pullbackCompIso r c (pb[Z, Q, q, D])).hom =
      (stackFiniteLocallyFree_pullbackCompIso r p (pb[F, Q, t, D])).hom ≫
        stackModuleCellMap (r.vcomp c) q (r.vcomp p) t
          (Bicategory.associator (B := SchPseudofunctor.{u}) r c q ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r e ≪≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) r p t).symm) D := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro y
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app]
  rw [stackFiniteLocallyFree_pullbackCompIso_hom_app,
    stackFiniteLocallyFree_pullbackCompIso_hom_app,
    Category.comp_id, Category.id_comp, stackFiniteLocallyFree_pullbackMap_val,
    stackModuleCellMap_val_app]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have hcomp : squareCellComponent c q p t e
        ((Pseudofunctor.CoGrothendieck.map r).obj y.unop) =
      squareCellComponent (r.vcomp c) q (r.vcomp p) t
        (Bicategory.associator (B := SchPseudofunctor.{u}) r c q ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r e ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) r p t).symm) y.unop := by
    simp only [squareCellComponent, totalModificationComponent,
      Pseudofunctor.StrongTrans.isoApp_hom, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Cat.Hom.toNatIso_hom,
      Cat.Hom.toNatIso_inv, Category.assoc, Category.comp_id, Category.id_comp,
      Pseudofunctor.CoGrothendieck.mapCompIso, NatIso.ofComponents_hom_app,
      NatIso.ofComponents_inv_app, eqToIso.hom, eqToIso.inv, eqToHom_trans,
      eqToHom_refl, Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    simp [whiskerLeftIso_component, Bicategory.associator]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    rfl
  have hpush : (((PresheafOfModules.pushforward₀ (Pseudofunctor.CoGrothendieck.map r) _).map
        (stackModuleCellMap c q p t e D).val).app y).hom x =
      ((stackModuleCellMap c q p t e D).val.app
        (op ((Pseudofunctor.CoGrothendieck.map r).obj y.unop))).hom x :=
    TauCeti.PresheafOfModules.pushforward₀_map_app_apply _ _ _ _
  erw [hpush, stackModuleCellMap_val_app]
  exact congrArg (fun m => D.carrier.val.presheaf.map m.op
    (show D.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map t).obj
      ((Pseudofunctor.CoGrothendieck.map p).obj
        ((Pseudofunctor.CoGrothendieck.map r).obj y.unop)))) from x)) hcomp

/-- The left whiskered inverse square comparison, followed by the compositor and the
comparison along the composite, computed through the cell map. -/
theorem etaleBundleSquare_whiskerLeft_inv_left {R : StackInGroupoids.{u}}
    (r : StackInGroupoids.Hom R P) (hR : IsDeligneMumford R) :
    (dmModulePullback r hP hR).map (etaleBundleSquare c q p t e hZ hF hP D).inv ≫
        ((dmModulePullbackComp r c hR hP hZ).hom.app et[Z, pb[Z, Q, q, D]] ≫
          cmp[R, Z, r.vcomp c, hZ, hR, pb[Z, Q, q, D]]) =
      (dmModulePullback r hP hR).map cmp[P, F, p, hF, hP, pb[F, Q, t, D]] ≫
        cmp[R, P, r, hP, hR, pb[P, F, p, pb[F, Q, t, D]]] ≫
        etMap[R, pb[R, P, r, pb[P, F, p, pb[F, Q, t, D]]],
          pb[R, Z, r.vcomp c, pb[Z, Q, q, D]],
          (stackFiniteLocallyFree_pullbackCompIso r p (pb[F, Q, t, D])).hom ≫
            stackModuleCellMap (r.vcomp c) q (r.vcomp p) t
              (Bicategory.associator (B := SchPseudofunctor.{u}) r c q ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r e ≪≫
                (Bicategory.associator (B := SchPseudofunctor.{u}) r p t).symm) D] := by
  calc (dmModulePullback r hP hR).map (etaleBundleSquare c q p t e hZ hF hP D).inv ≫
        ((dmModulePullbackComp r c hR hP hZ).hom.app et[Z, pb[Z, Q, q, D]] ≫
          cmp[R, Z, r.vcomp c, hZ, hR, pb[Z, Q, q, D]])
      = (dmModulePullback r hP hR).map (etaleBundleSquare c q p t e hZ hF hP D).inv ≫
        ((dmModulePullback r hP hR).map cmp[P, Z, c, hZ, hP, pb[Z, Q, q, D]] ≫
          cmp[R, P, r, hP, hR, pb[P, Z, c, pb[Z, Q, q, D]]] ≫
          etMap[R, pb[R, P, r, pb[P, Z, c, pb[Z, Q, q, D]]],
            pb[R, Z, r.vcomp c, pb[Z, Q, q, D]],
            (stackFiniteLocallyFree_pullbackCompIso r c (pb[Z, Q, q, D])).hom]) :=
      congrArg (fun k => (dmModulePullback r hP hR).map
        (etaleBundleSquare c q p t e hZ hF hP D).inv ≫ k)
        (dmBundleComparison_comp c r hZ hP hR (pb[Z, Q, q, D]))
    _ = (dmModulePullback r hP hR).map
          ((etaleBundleSquare c q p t e hZ hF hP D).inv ≫
            cmp[P, Z, c, hZ, hP, pb[Z, Q, q, D]]) ≫
        cmp[R, P, r, hP, hR, pb[P, Z, c, pb[Z, Q, q, D]]] ≫
        etMap[R, pb[R, P, r, pb[P, Z, c, pb[Z, Q, q, D]]],
          pb[R, Z, r.vcomp c, pb[Z, Q, q, D]],
          (stackFiniteLocallyFree_pullbackCompIso r c (pb[Z, Q, q, D])).hom] := by
      rw [← Category.assoc, ← Functor.map_comp]
    _ = (dmModulePullback r hP hR).map
          (cmp[P, F, p, hF, hP, pb[F, Q, t, D]] ≫
            etMap[P, pb[P, F, p, pb[F, Q, t, D]], pb[P, Z, c, pb[Z, Q, q, D]],
              stackModuleCellMap c q p t e D]) ≫
        cmp[R, P, r, hP, hR, pb[P, Z, c, pb[Z, Q, q, D]]] ≫
        etMap[R, pb[R, P, r, pb[P, Z, c, pb[Z, Q, q, D]]],
          pb[R, Z, r.vcomp c, pb[Z, Q, q, D]],
          (stackFiniteLocallyFree_pullbackCompIso r c (pb[Z, Q, q, D])).hom] := by rw [etaleBundleSquare_inv_comp c q p t e hZ hF hP D]
    _ = ((dmModulePullback r hP hR).map cmp[P, F, p, hF, hP, pb[F, Q, t, D]] ≫
          (dmModulePullback r hP hR).map
            etMap[P, pb[P, F, p, pb[F, Q, t, D]], pb[P, Z, c, pb[Z, Q, q, D]],
              stackModuleCellMap c q p t e D]) ≫
        cmp[R, P, r, hP, hR, pb[P, Z, c, pb[Z, Q, q, D]]] ≫
        etMap[R, pb[R, P, r, pb[P, Z, c, pb[Z, Q, q, D]]],
          pb[R, Z, r.vcomp c, pb[Z, Q, q, D]],
          (stackFiniteLocallyFree_pullbackCompIso r c (pb[Z, Q, q, D])).hom] := by
      rw [Functor.map_comp]
    _ = (dmModulePullback r hP hR).map cmp[P, F, p, hF, hP, pb[F, Q, t, D]] ≫
        (((dmModulePullback r hP hR).map
            etMap[P, pb[P, F, p, pb[F, Q, t, D]], pb[P, Z, c, pb[Z, Q, q, D]],
              stackModuleCellMap c q p t e D] ≫
          cmp[R, P, r, hP, hR, pb[P, Z, c, pb[Z, Q, q, D]]]) ≫
        etMap[R, pb[R, P, r, pb[P, Z, c, pb[Z, Q, q, D]]],
          pb[R, Z, r.vcomp c, pb[Z, Q, q, D]],
          (stackFiniteLocallyFree_pullbackCompIso r c (pb[Z, Q, q, D])).hom]) := by simp only [Category.assoc]
    _ = (dmModulePullback r hP hR).map cmp[P, F, p, hF, hP, pb[F, Q, t, D]] ≫
        ((cmp[R, P, r, hP, hR, pb[P, F, p, pb[F, Q, t, D]]] ≫
          etMap[R, pb[R, P, r, pb[P, F, p, pb[F, Q, t, D]]],
            pb[R, P, r, pb[P, Z, c, pb[Z, Q, q, D]]],
            stackFiniteLocallyFree_pullbackMap r (stackModuleCellMap c q p t e D)]) ≫
        etMap[R, pb[R, P, r, pb[P, Z, c, pb[Z, Q, q, D]]],
          pb[R, Z, r.vcomp c, pb[Z, Q, q, D]],
          (stackFiniteLocallyFree_pullbackCompIso r c (pb[Z, Q, q, D])).hom]) :=
      congrArg (fun k => (dmModulePullback r hP hR).map
        cmp[P, F, p, hF, hP, pb[F, Q, t, D]] ≫ (k ≫
          etMap[R, pb[R, P, r, pb[P, Z, c, pb[Z, Q, q, D]]],
            pb[R, Z, r.vcomp c, pb[Z, Q, q, D]],
            (stackFiniteLocallyFree_pullbackCompIso r c (pb[Z, Q, q, D])).hom]))
        (dmBundleComparison_naturality r hP hR (stackModuleCellMap c q p t e D))
    _ = (dmModulePullback r hP hR).map cmp[P, F, p, hF, hP, pb[F, Q, t, D]] ≫
        (cmp[R, P, r, hP, hR, pb[P, F, p, pb[F, Q, t, D]]] ≫
          (etMap[R, pb[R, P, r, pb[P, F, p, pb[F, Q, t, D]]],
            pb[R, P, r, pb[P, Z, c, pb[Z, Q, q, D]]],
            stackFiniteLocallyFree_pullbackMap r (stackModuleCellMap c q p t e D)] ≫
          etMap[R, pb[R, P, r, pb[P, Z, c, pb[Z, Q, q, D]]],
            pb[R, Z, r.vcomp c, pb[Z, Q, q, D]],
            (stackFiniteLocallyFree_pullbackCompIso r c (pb[Z, Q, q, D])).hom])) := by simp only [Category.assoc]
    _ = (dmModulePullback r hP hR).map cmp[P, F, p, hF, hP, pb[F, Q, t, D]] ≫
        cmp[R, P, r, hP, hR, pb[P, F, p, pb[F, Q, t, D]]] ≫
        etMap[R, pb[R, P, r, pb[P, F, p, pb[F, Q, t, D]]],
          pb[R, Z, r.vcomp c, pb[Z, Q, q, D]],
          (stackFiniteLocallyFree_pullbackCompIso r p (pb[F, Q, t, D])).hom ≫
            stackModuleCellMap (r.vcomp c) q (r.vcomp p) t
              (Bicategory.associator (B := SchPseudofunctor.{u}) r c q ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r e ≪≫
                (Bicategory.associator (B := SchPseudofunctor.{u}) r p t).symm) D] := by
      rw [← Functor.map_comp, ← stackFiniteLocallyFree_toEtaleMap_comp,
        etaleBundleSquare_whiskerLeft_cell (c := c) (q := q) (p := p) (t := t) (e := e)
          (D := D) (r := r)]

/-- The right whiskered inverse square comparison, preceded by the compositor and followed
by the compositor inverse and the comparison along the composite, computed through the
cell map. -/
theorem etaleBundleSquare_whiskerLeft_inv_right {R : StackInGroupoids.{u}}
    (r : StackInGroupoids.Hom R P) (hR : IsDeligneMumford R) :
    ((dmModulePullbackComp r p hR hP hF).hom.app et[F, pb[F, Q, t, D]] ≫
        (etaleBundleSquare (r.vcomp c) q (r.vcomp p) t
          (Bicategory.associator (B := SchPseudofunctor.{u}) r c q ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r e ≪≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) r p t).symm)
          hZ hF hR D).inv ≫
        (dmModulePullbackComp r c hR hP hZ).inv.app et[Z, pb[Z, Q, q, D]]) ≫
        ((dmModulePullbackComp r c hR hP hZ).hom.app et[Z, pb[Z, Q, q, D]] ≫
          cmp[R, Z, r.vcomp c, hZ, hR, pb[Z, Q, q, D]]) =
      (dmModulePullback r hP hR).map cmp[P, F, p, hF, hP, pb[F, Q, t, D]] ≫
        cmp[R, P, r, hP, hR, pb[P, F, p, pb[F, Q, t, D]]] ≫
        etMap[R, pb[R, P, r, pb[P, F, p, pb[F, Q, t, D]]],
          pb[R, Z, r.vcomp c, pb[Z, Q, q, D]],
          (stackFiniteLocallyFree_pullbackCompIso r p (pb[F, Q, t, D])).hom ≫
            stackModuleCellMap (r.vcomp c) q (r.vcomp p) t
              (Bicategory.associator (B := SchPseudofunctor.{u}) r c q ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r e ≪≫
                (Bicategory.associator (B := SchPseudofunctor.{u}) r p t).symm) D] := by
  have hSC_inv_hom : ∀ X, (dmModulePullbackComp r c hR hP hZ).inv.app X ≫
        (dmModulePullbackComp r c hR hP hZ).hom.app X =
      𝟙 ((dmModulePullback (r.vcomp c) hZ hR).obj X) := fun X => by
    have h := congrArg (fun α => α.app X) (dmModulePullbackComp r c hR hP hZ).inv_hom_id
    simpa using h
  calc ((dmModulePullbackComp r p hR hP hF).hom.app et[F, pb[F, Q, t, D]] ≫
        (etaleBundleSquare (r.vcomp c) q (r.vcomp p) t
          (Bicategory.associator (B := SchPseudofunctor.{u}) r c q ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r e ≪≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) r p t).symm)
          hZ hF hR D).inv ≫
        (dmModulePullbackComp r c hR hP hZ).inv.app et[Z, pb[Z, Q, q, D]]) ≫
        ((dmModulePullbackComp r c hR hP hZ).hom.app et[Z, pb[Z, Q, q, D]] ≫
          cmp[R, Z, r.vcomp c, hZ, hR, pb[Z, Q, q, D]])
      = (dmModulePullbackComp r p hR hP hF).hom.app et[F, pb[F, Q, t, D]] ≫
        ((etaleBundleSquare (r.vcomp c) q (r.vcomp p) t
          (Bicategory.associator (B := SchPseudofunctor.{u}) r c q ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r e ≪≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) r p t).symm)
          hZ hF hR D).inv ≫
          (((dmModulePullbackComp r c hR hP hZ).inv.app et[Z, pb[Z, Q, q, D]] ≫
              (dmModulePullbackComp r c hR hP hZ).hom.app et[Z, pb[Z, Q, q, D]]) ≫
            cmp[R, Z, r.vcomp c, hZ, hR, pb[Z, Q, q, D]])) := by simp only [Category.assoc]
    _ = (dmModulePullbackComp r p hR hP hF).hom.app et[F, pb[F, Q, t, D]] ≫
        ((etaleBundleSquare (r.vcomp c) q (r.vcomp p) t
          (Bicategory.associator (B := SchPseudofunctor.{u}) r c q ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r e ≪≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) r p t).symm)
          hZ hF hR D).inv ≫
          cmp[R, Z, r.vcomp c, hZ, hR, pb[Z, Q, q, D]]) := by rw [hSC_inv_hom, Category.id_comp]
    _ = (dmModulePullbackComp r p hR hP hF).hom.app et[F, pb[F, Q, t, D]] ≫
        (cmp[R, F, r.vcomp p, hF, hR, pb[F, Q, t, D]] ≫
          etMap[R, pb[R, F, r.vcomp p, pb[F, Q, t, D]],
          pb[R, Z, r.vcomp c, pb[Z, Q, q, D]],
          stackModuleCellMap (r.vcomp c) q (r.vcomp p) t
            (Bicategory.associator (B := SchPseudofunctor.{u}) r c q ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r e ≪≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) r p t).symm) D]) := by rw [etaleBundleSquare_inv_comp (r.vcomp c) q (r.vcomp p) t
        (Bicategory.associator (B := SchPseudofunctor.{u}) r c q ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r e ≪≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) r p t).symm) hZ hF hR D]
    _ = ((dmModulePullbackComp r p hR hP hF).hom.app et[F, pb[F, Q, t, D]] ≫
          cmp[R, F, r.vcomp p, hF, hR, pb[F, Q, t, D]]) ≫
        etMap[R, pb[R, F, r.vcomp p, pb[F, Q, t, D]],
          pb[R, Z, r.vcomp c, pb[Z, Q, q, D]],
          stackModuleCellMap (r.vcomp c) q (r.vcomp p) t
            (Bicategory.associator (B := SchPseudofunctor.{u}) r c q ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r e ≪≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) r p t).symm) D] := by simp only [Category.assoc]
    _ = ((dmModulePullback r hP hR).map cmp[P, F, p, hF, hP, pb[F, Q, t, D]] ≫
          cmp[R, P, r, hP, hR, pb[P, F, p, pb[F, Q, t, D]]] ≫
          etMap[R, pb[R, P, r, pb[P, F, p, pb[F, Q, t, D]]],
            pb[R, F, r.vcomp p, pb[F, Q, t, D]],
            (stackFiniteLocallyFree_pullbackCompIso r p (pb[F, Q, t, D])).hom]) ≫
        etMap[R, pb[R, F, r.vcomp p, pb[F, Q, t, D]],
          pb[R, Z, r.vcomp c, pb[Z, Q, q, D]],
          stackModuleCellMap (r.vcomp c) q (r.vcomp p) t
            (Bicategory.associator (B := SchPseudofunctor.{u}) r c q ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r e ≪≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) r p t).symm) D] := by rw [dmBundleComparison_comp p r hF hP hR (pb[F, Q, t, D])]
    _ = (dmModulePullback r hP hR).map cmp[P, F, p, hF, hP, pb[F, Q, t, D]] ≫
        cmp[R, P, r, hP, hR, pb[P, F, p, pb[F, Q, t, D]]] ≫
        (etMap[R, pb[R, P, r, pb[P, F, p, pb[F, Q, t, D]]],
            pb[R, F, r.vcomp p, pb[F, Q, t, D]],
            (stackFiniteLocallyFree_pullbackCompIso r p (pb[F, Q, t, D])).hom] ≫
          etMap[R, pb[R, F, r.vcomp p, pb[F, Q, t, D]],
          pb[R, Z, r.vcomp c, pb[Z, Q, q, D]],
          stackModuleCellMap (r.vcomp c) q (r.vcomp p) t
            (Bicategory.associator (B := SchPseudofunctor.{u}) r c q ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r e ≪≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) r p t).symm) D]) := by simp only [Category.assoc]
    _ = (dmModulePullback r hP hR).map cmp[P, F, p, hF, hP, pb[F, Q, t, D]] ≫
        cmp[R, P, r, hP, hR, pb[P, F, p, pb[F, Q, t, D]]] ≫
        etMap[R, pb[R, P, r, pb[P, F, p, pb[F, Q, t, D]]],
          pb[R, Z, r.vcomp c, pb[Z, Q, q, D]],
          (stackFiniteLocallyFree_pullbackCompIso r p (pb[F, Q, t, D])).hom ≫
            stackModuleCellMap (r.vcomp c) q (r.vcomp p) t
              (Bicategory.associator (B := SchPseudofunctor.{u}) r c q ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r e ≪≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) r p t).symm) D] := by rw [← Functor.map_comp, ← stackFiniteLocallyFree_toEtaleMap_comp]

/-- Whiskering the étale bundle square comparison along a map on the left. -/
theorem etaleBundleSquare_whiskerLeft {R : StackInGroupoids.{u}}
    (r : StackInGroupoids.Hom R P) (hR : IsDeligneMumford R) :
    let w := Bicategory.associator (B := SchPseudofunctor.{u}) r c q ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r e ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) r p t).symm
    (dmModulePullback r hP hR).mapIso (etaleBundleSquare c q p t e hZ hF hP D) ≪≫
      (dmModulePullbackComp r p hR hP hF).app et[F, pb[F, Q, t, D]] =
    (dmModulePullbackComp r c hR hP hZ).app et[Z, pb[Z, Q, q, D]] ≪≫
      etaleBundleSquare (r.vcomp c) q (r.vcomp p) t w hZ hF hR D := by
  dsimp only
  set w := Bicategory.associator (B := SchPseudofunctor.{u}) r c q ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r e ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) r p t).symm with hw_def
  set i := (dmModulePullback r hP hR).mapIso (etaleBundleSquare c q p t e hZ hF hP D) ≪≫
    (dmModulePullbackComp r p hR hP hF).app et[F, pb[F, Q, t, D]] with hi_def
  set j := (dmModulePullbackComp r c hR hP hZ).app et[Z, pb[Z, Q, q, D]] ≪≫
    etaleBundleSquare (r.vcomp c) q (r.vcomp p) t w hZ hF hR D with hj_def
  have hSP_inv_hom : ∀ X, (dmModulePullbackComp r p hR hP hF).inv.app X ≫
        (dmModulePullbackComp r p hR hP hF).hom.app X =
      𝟙 ((dmModulePullback (r.vcomp p) hF hR).obj X) := fun X => by
    have h := congrArg (fun α => α.app X) (dmModulePullbackComp r p hR hP hF).inv_hom_id
    simpa using h
  have key := (etaleBundleSquare_whiskerLeft_inv_left (c := c) (q := q) (p := p) (t := t)
      (e := e) (hZ := hZ) (hF := hF) (hP := hP) (D := D) (r := r) (hR := hR)).trans
    (etaleBundleSquare_whiskerLeft_inv_right (c := c) (q := q) (p := p) (t := t)
      (e := e) (hZ := hZ) (hF := hF) (hP := hP) (D := D) (r := r) (hR := hR)).symm
  have := isIso_dmBundleComparison (r.vcomp c) hZ hR (pb[Z, Q, q, D])
  have hEq1 : (dmModulePullback r hP hR).map (etaleBundleSquare c q p t e hZ hF hP D).inv =
      (dmModulePullbackComp r p hR hP hF).hom.app et[F, pb[F, Q, t, D]] ≫
        (etaleBundleSquare (r.vcomp c) q (r.vcomp p) t w hZ hF hR D).inv ≫
        (dmModulePullbackComp r c hR hP hZ).inv.app et[Z, pb[Z, Q, q, D]] :=
    (cancel_mono ((dmModulePullbackComp r c hR hP hZ).hom.app et[Z, pb[Z, Q, q, D]] ≫
      cmp[R, Z, r.vcomp c, hZ, hR, pb[Z, Q, q, D]])).mp key
  have hEqInv : (dmModulePullbackComp r p hR hP hF).inv.app et[F, pb[F, Q, t, D]] ≫
        (dmModulePullback r hP hR).map (etaleBundleSquare c q p t e hZ hF hP D).inv =
      (etaleBundleSquare (r.vcomp c) q (r.vcomp p) t w hZ hF hR D).inv ≫
        (dmModulePullbackComp r c hR hP hZ).inv.app et[Z, pb[Z, Q, q, D]] := by
    rw [hEq1, ← Category.assoc, hSP_inv_hom, Category.id_comp]
  have hinv : i.inv = j.inv := by
    rw [hi_def, hj_def]
    simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv]
    exact hEqInv
  apply Iso.ext
  have h3 : i.inv ≫ j.hom = 𝟙 _ := by
    rw [hinv]
    exact j.inv_hom_id
  have h4 : inv i.inv = j.hom := IsIso.inv_eq_of_hom_inv_id h3
  have h5 : inv i.inv = i.hom := IsIso.Iso.inv_inv i
  exact h5.symm.trans h4

end HodgeAtoms
