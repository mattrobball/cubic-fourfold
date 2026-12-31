module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.square_change
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules

public noncomputable section
open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Naturality of the map around a square with respect to evaluation.
Only the evaluation target needs unique 2-cells. -/
theorem squarePullbackMap_evaluation {Z M W P Y Q : StackInGroupoids.{0}}
    (hZ : IsDeligneMumford Z) (hM : IsDeligneMumford M)
    (hW : IsDeligneMumford W) (hP : IsDeligneMumford P)
    (hY : IsDeligneMumford Y) (hQ : IsDeligneMumford Q)
    (i : StackInGroupoids.Hom Z M) (p : StackInGroupoids.Hom P M)
    (q : StackInGroupoids.Hom W Z) (j : StackInGroupoids.Hom W P)
    (f : StackInGroupoids.Hom M Y) (r : StackInGroupoids.Hom Q Y)
    (v : StackInGroupoids.Hom P Q) (l : StackInGroupoids.Hom W Q)
    (c : Cell(W, M; q.vcomp i, j.vcomp p))
    (b : Cell(W, Y; q.vcomp (i.vcomp f), l.vcomp r))
    (z : Cell(W, Q; l, j.vcomp v)) (η : Cell(P, Y; p.vcomp f, v.vcomp r))
    (hs : ∀ a b : StackInGroupoids.Hom W Y, Subsingleton (Cell(W, Y; a, b)))
    {A : DifferentialStackModules Y} {B : DifferentialStackModules M}
    {C : DifferentialStackModules Q} {D : DifferentialStackModules P}
    (df : (dmModulePullback f hY hM).obj A ⟶ B)
    (dp : (dmModulePullback p hM hP).obj B ⟶ D)
    (dr : (dmModulePullback r hY hQ).obj A ⟶ C)
    (dv : (dmModulePullback v hQ hP).obj C ⟶ D)
    (hd : (dmModulePullbackComp p f hP hM hY).inv.app A ≫
        (dmModulePullback p hM hP).map df ≫ dp =
      (etalePullbackTwoIso hY hP η).hom.app A ≫
        (dmModulePullbackComp v r hP hQ hY).inv.app A ≫
        (dmModulePullback v hQ hP).map dr ≫ dv) :
    (dmModulePullback q hZ hW).map ((dmModulePullbackComp i f hZ hM hY).inv.app A ≫
      (dmModulePullback i hM hZ).map df) ≫ squarePullbackMap hZ hM hW hP i p q j c dp =
    squarePullbackMap hZ hY hW hQ (i.vcomp f) r q l b dr ≫
      (etalePullbackTwoIso hQ hW z).hom.app C ≫
      (dmModulePullbackComp j v hW hP hQ).inv.app C ≫ (dmModulePullback j hP hW).map dv := by
  let a := Pseudofunctor.StrongTrans.associator q i f
  let e := etalePullbackTwoIso hY hW a
  have he : (etalePullbackTwoIso hY hW a.symm).hom.app A ≫ e.hom.app A = 𝟙 _ := by
    apply (cancel_epi (e.hom.app A)).mp
    have h := etalePullbackTwoIso_trans hY hW a (a.symm ≪≫ a)
    rw [Iso.symm_self_id, Iso.trans_refl] at h
    have h' := etalePullbackTwoIso_trans hY hW a.symm a
    rw [Iso.symm_self_id] at h'
    rw [h'] at h
    exact (congrArg (fun t => t.hom.app A) h).symm.trans (Category.comp_id _).symm
  have hh : squarePullbackMap hZ hY hW hM (i.vcomp f) f q (q.vcomp i) a.symm df =
      (dmModulePullback q hZ hW).map ((dmModulePullbackComp i f hZ hM hY).inv.app A ≫
        (dmModulePullback i hM hZ).map df) ≫ (dmModulePullbackComp q i hW hZ hM).hom.app B := by
    apply (cancel_mono ((dmModulePullbackComp q i hW hZ hM).inv.app B)).mp
    rw [squarePullbackMap_def, Category.assoc, Category.assoc, Category.assoc,
      (dmModulePullbackComp q i hW hZ hM).inv.naturality df, Category.assoc, Iso.hom_inv_id_app]
    simp only [Functor.comp_obj, Category.comp_id]
    simp only [Functor.comp_map, Functor.map_comp]
    rw [← Category.assoc ((dmModulePullbackComp (q.vcomp i) f hW hM hY).inv.app A),
      dmModulePullbackComp_inv_associator, Category.assoc, ← Category.assoc
        ((etalePullbackTwoIso hY hW a.symm).hom.app A), he, Category.id_comp]
    simp only [Category.assoc, Functor.comp_obj, Iso.hom_inv_id_app_assoc]
  rw [squarePullbackMap_top, squarePullbackMap_def hZ hM, ← Category.assoc, ← hh,
    squarePullbackMap_top, hd, squarePullbackMap_whiskerLeft]
  congr 1
  exact (hs _ _).elim _ _

/-- An equivariant map induces an intertwiner on the fixed pullbacks.
The differential of evaluation need not be invertible. -/
theorem fixedModuleDescentIso_evaluation {Z M W P Y Q : StackInGroupoids.{0}}
    (hZ : IsDeligneMumford Z) (hM : IsDeligneMumford M)
    (hW : IsDeligneMumford W) (hP : IsDeligneMumford P)
    (hY : IsDeligneMumford Y) (hQ : IsDeligneMumford Q)
    (i : StackInGroupoids.Hom Z M) (p a : StackInGroupoids.Hom P M)
    (q : StackInGroupoids.Hom W Z) (j : StackInGroupoids.Hom W P)
    (f : StackInGroupoids.Hom M Y) (r t : StackInGroupoids.Hom Q Y)
    (v : StackInGroupoids.Hom P Q) (l : StackInGroupoids.Hom W Q)
    (c : Cell(W, M; q.vcomp i, j.vcomp p)) (ac : Cell(W, M; q.vcomp i, j.vcomp a))
    (b : Cell(W, Y; q.vcomp (i.vcomp f), l.vcomp r))
    (ab : Cell(W, Y; q.vcomp (i.vcomp f), l.vcomp t))
    (z : Cell(W, Q; l, j.vcomp v)) (η : Cell(P, Y; p.vcomp f, v.vcomp r))
    (θ : Cell(P, Y; a.vcomp f, v.vcomp t))
    (hs : ∀ x y : StackInGroupoids.Hom W Y, Subsingleton (Cell(W, Y; x, y)))
    {A : DifferentialStackModules Y} {B : DifferentialStackModules M}
    {C : DifferentialStackModules Q} {D : DifferentialStackModules P}
    (df : (dmModulePullback f hY hM).obj A ⟶ B)
    (dp : (dmModulePullback p hM hP).obj B ≅ D) (da : (dmModulePullback a hM hP).obj B ≅ D)
    (dr : (dmModulePullback r hY hQ).obj A ≅ C) (dt : (dmModulePullback t hY hQ).obj A ≅ C)
    (dv : (dmModulePullback v hQ hP).obj C ⟶ D)
    (hp : (dmModulePullbackComp p f hP hM hY).inv.app A ≫
        (dmModulePullback p hM hP).map df ≫ dp.hom =
      (etalePullbackTwoIso hY hP η).hom.app A ≫
        (dmModulePullbackComp v r hP hQ hY).inv.app A ≫
        (dmModulePullback v hQ hP).map dr.hom ≫ dv)
    (ha : (dmModulePullbackComp a f hP hM hY).inv.app A ≫
        (dmModulePullback a hM hP).map df ≫ da.hom =
      (etalePullbackTwoIso hY hP θ).hom.app A ≫
        (dmModulePullbackComp v t hP hQ hY).inv.app A ≫
        (dmModulePullback v hQ hP).map dt.hom ≫ dv) :
    let δ := (dmModulePullback q hZ hW).map ((dmModulePullbackComp i f hZ hM hY).inv.app A ≫
      (dmModulePullback i hM hZ).map df)
    δ ≫ (fixedModuleDescentIso i j p a q q c ac hM hZ hP hW B (dp ≪≫ da.symm)).hom =
      (fixedModuleDescentIso (i.vcomp f) l r t q q b ab hY hZ hQ hW A (dr ≪≫ dt.symm)).hom ≫ δ := by
  have hp' := squarePullbackMap_evaluation hZ hM hW hP hY hQ i p q j f r v l c b z η hs
    df dp.hom dr.hom dv hp
  have ha' := squarePullbackMap_evaluation hZ hM hW hP hY hQ i a q j f t v l ac ab z θ hs
    df da.hom dt.hom dv ha
  have := isIso_squarePullbackMap hZ hM hW hP i a q j ac da.hom
  apply (cancel_mono (squarePullbackMap hZ hM hW hP i a q j ac da.hom)).mp
  rw [Category.assoc, fixedModuleDescentIso_hom_comp_squarePullbackMap,
    Category.assoc, hp', ha', ← Category.assoc (fixedModuleDescentIso (i.vcomp f) l r t q q b ab hY hZ hQ hW A (dr ≪≫ dt.symm)).hom, fixedModuleDescentIso_hom_comp_squarePullbackMap]

end HodgeAtoms
