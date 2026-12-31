module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.InducedCategory

public section

open CategoryTheory Opposite

namespace HodgeAtoms

universe u v w r

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism on a covering family of objects, natural for all
arrows between them, descends to the sheaves of modules. The modules
may live in a smaller universe than the objects of the site. -/
theorem bigJFixed_dense_iso {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{r}} {B : Type*} (p : B → C)
    (hp : (inducedFunctor p).IsCoverDense J)
    (M N : SheafOfModules.{w} R)
    (e : ∀ b, M.val.obj (op (p b)) ≅ N.val.obj (op (p b)))
    (hn : ∀ {b c} (f : p b ⟶ p c) (m : M.val.obj (op (p c))),
      (e b).hom (M.val.map f.op m) = N.val.map f.op ((e c).hom m)) :
    Nonempty (M ≅ N) := by
  let G := inducedFunctor p
  let U := (SheafOfModules.toSheaf R).obj M
  let V := (SheafOfModules.toSheaf R).obj N
  let i : G.op ⋙ U.obj ≅ G.op ⋙ V.obj :=
    NatIso.ofComponents (fun b => (forget₂ (ModuleCat _) AddCommGrpCat).mapIso (e b.unop))
      (fun {b c} f => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m => hn (G.map f.unop) m))
  let a := Functor.IsCoverDense.presheafIso (K := J) (G := G) (ℱ := U) (ℱ' := V) i
  have ha (b : B) (m : M.val.obj (op (p b))) : a.hom.app (op (p b)) m = (e b).hom m := by
    have h := Functor.IsCoverDense.sheafHom_restrict_eq (K := J) (G := G)
      (ℱ := U.obj) (ℱ' := V) i.hom
    exact congrArg (fun t : G.op ⋙ U.obj ⟶ G.op ⋙ V.obj => t.app (op b) m) h
  have hlin (X : Cᵒᵖ) (r : R.obj.obj X) (m : M.val.obj X) :
      a.hom.app X (r • m) = r • (show N.val.obj X from a.hom.app X m) := by
    refine Functor.IsCoverDense.ext G (K := J)
      ⟨N.val.presheaf ⋙ forget _, Presheaf.isSheaf_comp_of_isSheaf J _ (forget _) N.isSheaf⟩
      X.unop fun b k => ?_
    have h₁ : a.hom.app (op (p b)) (M.val.map k.op (r • m)) =
        N.val.map k.op (a.hom.app X (r • m)) :=
      ConcreteCategory.congr_hom (a.hom.naturality k.op) (r • m)
    have h₂ : a.hom.app (op (p b)) (M.val.map k.op m) =
        N.val.map k.op (a.hom.app X m) := ConcreteCategory.congr_hom (a.hom.naturality k.op) m
    refine h₁.symm.trans ?_
    rw [M.val.map_smul, ha, map_smul, ← ha, h₂]
    exact (N.val.map_smul k.op r (a.hom.app X m)).symm
  have hinv (X : Cᵒᵖ) (r : R.obj.obj X) (m : N.val.obj X) :
      a.inv.app X (r • m) = r • (show M.val.obj X from a.inv.app X m) := by
    apply (ConcreteCategory.bijective_of_isIso (a.hom.app X)).injective
    rw [hlin]
    have hid (v : N.val.obj X) : a.hom.app X (a.inv.app X v) = v :=
      ConcreteCategory.congr_hom (a.inv_hom_id_app X) v
    rw [hid, hid]
  refine ⟨⟨⟨PresheafOfModules.homMk a.hom hlin⟩, ⟨PresheafOfModules.homMk a.inv hinv⟩, ?_, ?_⟩⟩
  · apply SheafOfModules.hom_ext
    exact PresheafOfModules.hom_ext fun X => ModuleCat.hom_ext
      (LinearMap.ext fun m => ConcreteCategory.congr_hom (a.hom_inv_id_app X) m)
  · apply SheafOfModules.hom_ext
    exact PresheafOfModules.hom_ext fun X => ModuleCat.hom_ext
      (LinearMap.ext fun m => ConcreteCategory.congr_hom (a.inv_hom_id_app X) m)

end HodgeAtoms
