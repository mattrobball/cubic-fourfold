module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

private lemma presheafHom_map_formula {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S : C}
    {M N : F.obj ⟨op S⟩} {U V : Over S} (f : V ⟶ U)
    (e : U.hom.op.toLoc ≫ f.left.op.toLoc = V.hom.op.toLoc)
    (u : (F.presheafHom M N).obj (op U)) :
    (F.presheafHom M N).map f.op u =
      (F.mapComp' U.hom.op.toLoc f.left.op.toLoc V.hom.op.toLoc e).hom.toNatTrans.app M ≫
      (F.map f.left.op.toLoc).toFunctor.map u ≫
      (F.mapComp' U.hom.op.toLoc f.left.op.toLoc V.hom.op.toLoc e).inv.toNatTrans.app N := rfl

private lemma curvePseudofunctor_comp_hom (n : ℕ) {V : Scheme.{u}}
    {X Y Z : (MarkedCurveSections.curvePseudofunctor.{u} n).obj ⟨op V⟩}
    (α : X ⟶ Y) (β : Y ⟶ Z) :
    (α ≫ β).hom = α.hom ≫ β.hom := rfl

private lemma curvePseudofunctor_map_hom (n : ℕ) {U V : Scheme.{u}} (f : V ⟶ U)
    {X Y : (MarkedCurveSections.curvePseudofunctor.{u} n).obj ⟨op U⟩} (u : X ⟶ Y) :
    (((MarkedCurveSections.curvePseudofunctor.{u} n).map f.op.toLoc).toFunctor.map u).hom =
      ((markedCurveStack.{u} n).map f.op.toLoc).toFunctor.map u.hom := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The forward component of `mapComp'` for `MarkedCurveSections.curvePseudofunctor n`
projects to that of `markedCurveStack n`. -/
lemma curvePseudofunctor_mapComp'_hom_hom (n : ℕ) {S U V : Scheme.{u}}
    (u : U ⟶ S) (f : V ⟶ U) (q : V ⟶ S) (hq : f ≫ u = q)
    (e : u.op.toLoc ≫ f.op.toLoc = q.op.toLoc)
    (X : (MarkedCurveSections.curvePseudofunctor.{u} n).obj ⟨op S⟩) :
    (((MarkedCurveSections.curvePseudofunctor.{u} n).mapComp'
        u.op.toLoc f.op.toLoc q.op.toLoc e).hom.toNatTrans.app X).hom =
      ((markedCurveStack.{u} n).mapComp'
        u.op.toLoc f.op.toLoc q.op.toLoc e).hom.toNatTrans.app X.obj := by
  subst hq
  have hL : ((MarkedCurveSections.curvePseudofunctor.{u} n).map₂Iso (eqToIso e.symm)).hom = 𝟙 _ :=
    (MarkedCurveSections.curvePseudofunctor.{u} n).map₂_id (u.op.toLoc ≫ f.op.toLoc)
  have hR : ((markedCurveStack.{u} n).map₂Iso (eqToIso e.symm)).hom = 𝟙 _ :=
    (markedCurveStack.{u} n).map₂_id (u.op.toLoc ≫ f.op.toLoc)
  change ((((MarkedCurveSections.curvePseudofunctor.{u} n).map₂Iso (eqToIso e.symm)).hom ≫
      ((MarkedCurveSections.curvePseudofunctor.{u} n).mapComp u.op.toLoc f.op.toLoc).hom).toNatTrans.app X).hom =
    ((((markedCurveStack.{u} n).map₂Iso (eqToIso e.symm)).hom ≫
      ((markedCurveStack.{u} n).mapComp u.op.toLoc f.op.toLoc).hom).toNatTrans.app X.obj)
  rw [hL, hR, Category.id_comp, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The inverse component of `mapComp'` for `MarkedCurveSections.curvePseudofunctor n`
projects to that of `markedCurveStack n`. -/
lemma curvePseudofunctor_mapComp'_inv_hom (n : ℕ) {S U V : Scheme.{u}}
    (u : U ⟶ S) (f : V ⟶ U) (q : V ⟶ S) (hq : f ≫ u = q)
    (e : u.op.toLoc ≫ f.op.toLoc = q.op.toLoc)
    (X : (MarkedCurveSections.curvePseudofunctor.{u} n).obj ⟨op S⟩) :
    (((MarkedCurveSections.curvePseudofunctor.{u} n).mapComp'
        u.op.toLoc f.op.toLoc q.op.toLoc e).inv.toNatTrans.app X).hom =
      ((markedCurveStack.{u} n).mapComp'
        u.op.toLoc f.op.toLoc q.op.toLoc e).inv.toNatTrans.app X.obj := by
  subst hq
  have hL : ((MarkedCurveSections.curvePseudofunctor.{u} n).map₂Iso (eqToIso e.symm)).inv = 𝟙 _ :=
    (MarkedCurveSections.curvePseudofunctor.{u} n).map₂_id (u.op.toLoc ≫ f.op.toLoc)
  have hR : ((markedCurveStack.{u} n).map₂Iso (eqToIso e.symm)).inv = 𝟙 _ :=
    (markedCurveStack.{u} n).map₂_id (u.op.toLoc ≫ f.op.toLoc)
  change ((((MarkedCurveSections.curvePseudofunctor.{u} n).mapComp u.op.toLoc f.op.toLoc).inv ≫
      ((MarkedCurveSections.curvePseudofunctor.{u} n).map₂Iso (eqToIso e.symm)).inv).toNatTrans.app X).hom =
    ((((markedCurveStack.{u} n).mapComp u.op.toLoc f.op.toLoc).inv ≫
      ((markedCurveStack.{u} n).map₂Iso (eqToIso e.symm)).inv).toNatTrans.app X.obj)
  rw [hL, hR, Category.comp_id, Category.comp_id]
  rfl

/-- An amalgamation of morphisms of marked families with a section is unique. -/
@[blueprint "section_hom_amalgamation_unique"]
theorem markedCurveSectionData_hom_amalgamation_unique (n : ℕ)
    (hBase : (markedCurveStack.{u} n).IsPrestack Scheme.fppfTopology)
    {S : Scheme.{u}}
    (M N : (MarkedCurveSections.curvePseudofunctor.{u} n).obj ⟨op S⟩)
    (U : Over S) (R : Sieve U)
    (hR : R ∈ (Scheme.fppfTopology.over S) U)
    (x : Presieve.FamilyOfElements
      ((MarkedCurveSections.curvePseudofunctor.{u} n).presheafHom M N) R.arrows)
    (hx : x.Compatible)
    (t t' : ((MarkedCurveSections.curvePseudofunctor.{u} n).presheafHom M N).obj (op U))
    (ht : x.IsAmalgamation t) (ht' : x.IsAmalgamation t') : t = t' := by
  have hmap_hom : ∀ {V : Over S} (f : V ⟶ U)
      (u : ((MarkedCurveSections.curvePseudofunctor.{u} n).presheafHom M N).obj (op U)),
      (((MarkedCurveSections.curvePseudofunctor.{u} n).presheafHom M N).map f.op u).hom =
        ((markedCurveStack.{u} n).presheafHom M.obj N.obj).map f.op u.hom := by
    intro V f u
    have e : U.hom.op.toLoc ≫ f.left.op.toLoc = V.hom.op.toLoc :=
      congrArg (fun m => m.op.toLoc) (Over.w f)
    rw [presheafHom_map_formula (MarkedCurveSections.curvePseudofunctor.{u} n) f e u,
      presheafHom_map_formula (markedCurveStack.{u} n) f e u.hom,
      curvePseudofunctor_comp_hom, curvePseudofunctor_comp_hom,
      curvePseudofunctor_mapComp'_hom_hom n U.hom f.left V.hom (Over.w f) e M,
      curvePseudofunctor_map_hom n f.left u,
      curvePseudofunctor_mapComp'_inv_hom n U.hom f.left V.hom (Over.w f) e N]
    rfl
  apply Functor.Elements.hom_ext
  have hsheaf : Presieve.IsSheaf (Scheme.fppfTopology.over S)
      ((markedCurveStack.{u} n).presheafHom M.obj N.obj) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp (hBase.isSheaf M.obj N.obj)
  let xBase : Presieve.FamilyOfElements ((markedCurveStack.{u} n).presheafHom M.obj N.obj) R.arrows :=
    fun _ f hf => (x f hf).hom
  have htBase : xBase.IsAmalgamation t.hom := fun V f hf => by
    rw [← hmap_hom f t, ht f hf]
  have ht'Base : xBase.IsAmalgamation t'.hom := fun V f hf => by
    rw [← hmap_hom f t', ht' f hf]
  exact (hsheaf.isSeparated R hR).ext fun V f hf => (htBase f hf).trans (ht'Base f hf).symm

end HodgeAtoms.Stack
