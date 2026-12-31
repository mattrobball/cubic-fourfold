module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor_nat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor_nat.api
import TauCeti.CategoryTheory.Monoidal.Closed.Functor
import StacksFrontier.Algebra.Homology.InternalHomComplex

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Naturality in the closed object of the dual-tensor comparison, at a general object. -/
private theorem dualTensorIhom_nat_pre_left {T : Scheme.{u}} {A A' Z : T.Modules}
    (f : A ⟶ A') :
    (TauCeti.dualTensorIhom A').app Z ≫ (MonoidalClosed.pre f).app Z =
      ((MonoidalClosed.pre f).app (𝟙_ T.Modules) ▷ Z) ≫
        (TauCeti.dualTensorIhom A).app Z := by
  apply ((ihom.adjunction A).homEquiv _ _).symm.injective
  change A ◁ ((TauCeti.dualTensorIhom A').app Z ≫ (MonoidalClosed.pre f).app Z) ≫
      (ihom.ev A).app Z =
    A ◁ (((MonoidalClosed.pre f).app (𝟙_ T.Modules) ▷ Z) ≫
        (TauCeti.dualTensorIhom A).app Z) ≫ (ihom.ev A).app Z
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, ihomPre_app_ev,
    TauCeti.whiskerLeft_dualTensorIhom_app_comp_ev,
    MonoidalCategory.whisker_exchange_assoc,
    MonoidalCategory.curriedTensor_obj_obj,
    MonoidalCategory.associator_inv_naturality_left_assoc,
    MonoidalCategory.associator_inv_naturality_middle_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, ihomPre_app_ev]

/-- Naturality in the second argument of the dual-tensor comparison, whiskered form. -/
private theorem dualTensorIhom_nat_pre_right {T : Scheme.{u}}
    (E : FiniteLocallyFreeSheaf T) {L L' : FiniteLocallyFreeSheaf T} (β : L ⟶ L') :
    (((ihom E.obj).obj (𝟙_ T.Modules)) ◁ (MonoidalClosed.pre β.hom).app (𝟙_ T.Modules)) ≫
        (TauCeti.dualTensorIhom E.obj).app ((ihom L.obj).obj (𝟙_ T.Modules)) =
      (TauCeti.dualTensorIhom E.obj).app ((ihom L'.obj).obj (𝟙_ T.Modules)) ≫
        (ihom E.obj).map ((MonoidalClosed.pre β.hom).app (𝟙_ T.Modules)) :=
  (TauCeti.dualTensorIhom E.obj).naturality _

/-- Tail identity with uncancelled tails: the left composite (`pre α.hom` at the `L'` hom-object,
then the `ihom E`-map of `pre β.hom`, then the `eqToHom hX1 ≫ eqToHom hX2 ≫ inv (dualTensorIhom E) ≫
dualTensorIhom E` tail) equals the right composite (the corresponding `E'` tail, then the
`ihom E'`-map of `pre β.hom`, then `pre α.hom` at the `L` hom-object), by reassociation and the
`pre α.hom` / ihom-map of `pre β.hom` commutation (`MonoidalClosed.pre_comm_ihom_map`). -/
private theorem dualTensor_tail_eq {T : Scheme.{u}} {E E' L L' : FiniteLocallyFreeSheaf T}
    [E.obj.IsLocallyFree] [E'.obj.IsLocallyFree] (α : E ⟶ E') (β : L ⟶ L')
    {X Y : T.Modules}
    (hX1 : (ihom E.obj).obj ((ihom L.obj).obj (𝟙_ T.Modules)) = X)
    (hX2 : X = (ihom E.obj).obj ((ihom L.obj).obj (𝟙_ T.Modules)))
    (hY1 : (ihom E'.obj).obj ((ihom L'.obj).obj (𝟙_ T.Modules)) = Y)
    (hY2 : Y = (ihom E'.obj).obj ((ihom L'.obj).obj (𝟙_ T.Modules))) :
    (MonoidalClosed.pre α.hom).app ((ihom L'.obj).obj (𝟙_ T.Modules)) ≫
        (ihom E.obj).map ((MonoidalClosed.pre β.hom).app (𝟙_ T.Modules)) ≫
        (eqToHom hX1 ≫ eqToHom hX2 ≫
          inv ((TauCeti.dualTensorIhom E.obj).app ((ihom L.obj).obj (𝟙_ T.Modules)))) ≫
        (TauCeti.dualTensorIhom E.obj).app ((ihom L.obj).obj (𝟙_ T.Modules)) =
      (eqToHom hY1 ≫ eqToHom hY2 ≫
          inv ((TauCeti.dualTensorIhom E'.obj).app ((ihom L'.obj).obj (𝟙_ T.Modules)))) ≫
        (TauCeti.dualTensorIhom E'.obj).app ((ihom L'.obj).obj (𝟙_ T.Modules)) ≫
        (ihom E'.obj).map ((MonoidalClosed.pre β.hom).app (𝟙_ T.Modules)) ≫
        (MonoidalClosed.pre α.hom).app ((ihom L.obj).obj (𝟙_ T.Modules)) := by
  subst hX2
  subst hY2
  simp only [Category.assoc, Category.comp_id, Category.id_comp, eqToHom_refl,
    Functor.map_id, IsIso.inv_hom_id, IsIso.inv_hom_id_assoc,
    eqToHom_naturality, eqToHom_trans, eqToHom_trans_assoc,
    ← eqToHom_map, ← Functor.map_comp, MonoidalClosed.pre_comm_ihom_map,
    MonoidalCategory.curriedTensor_obj_obj]

/-- `finiteLocallyFree_dualTensorIso` is natural in maps of finite locally free sheaves. -/
theorem finiteLocallyFree_dualTensorIso_naturality_hom {T : Scheme.{u}}
    {E E' L L' : FiniteLocallyFreeSheaf T} (α : E ⟶ E') (β : L ⟶ L') :
    FiniteLocallyFreeSheaf.dualFunctor.map (α ⊗ₘ β).op ≫
        (finiteLocallyFree_dualTensorIso E L).hom =
      (finiteLocallyFree_dualTensorIso E' L').hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map α.op ⊗ₘ
          FiniteLocallyFreeSheaf.dualFunctor.map β.op) := by
  haveI : L.dual.obj.IsQuasicoherent :=
    letI : L.dual.obj.IsLocallyFree := L.dual.property.1
    inferInstance
  haveI : L'.dual.obj.IsQuasicoherent :=
    letI : L'.dual.obj.IsLocallyFree := L'.dual.property.1
    inferInstance
  have hpre : (MonoidalClosed.pre (E'.obj ◁ β.hom)).app (𝟙_ T.Modules) ≫
        (MonoidalClosed.pre (α.hom ▷ L.obj)).app (𝟙_ T.Modules) =
      (MonoidalClosed.pre (α.hom ⊗ₘ β.hom)).app (𝟙_ T.Modules) := by
    rw [Stacks.CategoryTheory.MonoidalClosed.pre_app_comp,
      ← MonoidalCategory.tensorHom_def]
  apply ObjectProperty.hom_ext
  have ext' : ∀ {Z : T.Modules} {f g : Z ⟶ (E.dual ⊗ L.dual).obj},
      (E.obj ⊗ L.obj) ◁ (f ≫ (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι
          E.dual L.dual).inv) ≫ flfEvalTensor E L =
        (E.obj ⊗ L.obj) ◁ (g ≫ (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι
          E.dual L.dual).inv) ≫ flfEvalTensor E L → f = g := by
    intro Z f g h
    have e1 : ∀ k : Z ⟶ (E.dual ⊗ L.dual).obj,
        (E ⊗ L).obj ◁ (k ≫ (finiteLocallyFree_dualTensorIso E L).inv.hom) ≫
            flfEval (E ⊗ L) =
          ((Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι E L).inv ⊗ₘ 𝟙 _) ≫
            ((E.obj ⊗ L.obj) ◁ (k ≫ (Functor.Monoidal.μIso
              (Scheme.Modules.isFiniteLocallyFree T).ι E.dual L.dual).inv)) ≫
              flfEvalTensor E L := by
      intro k
      rw [← flfEvalTensor_comp_dualTensorIso]
      simp [MonoidalCategory.whisker_exchange, MonoidalCategory.tensorHom_def]
    have h1 : (E ⊗ L).obj ◁ (f ≫ (finiteLocallyFree_dualTensorIso E L).inv.hom) ≫
          flfEval (E ⊗ L) =
        (E ⊗ L).obj ◁ (g ≫ (finiteLocallyFree_dualTensorIso E L).inv.hom) ≫
          flfEval (E ⊗ L) := by
      rw [e1, e1]
      exact congrArg _ h
    have h2 := flf_dual_hom_ext (E ⊗ L) h1
    exact (cancel_mono (finiteLocallyFree_dualTensorIso E L).inv.hom).mp h2
  apply ext'
  simp only [ObjectProperty.FullSubcategory.comp_hom, MonoidalCategory.tensorIso_hom]
  change (E.obj ⊗ L.obj) ◁ ((MonoidalClosed.pre (α ⊗ₘ β).hom).app (𝟙_ T.Modules) ≫
        (finiteLocallyFree_dualTensorIso E L).hom.hom ≫
        (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι E.dual L.dual).inv) ≫
      flfEvalTensor E L =
    (E.obj ⊗ L.obj) ◁ ((finiteLocallyFree_dualTensorIso E' L').hom.hom ≫
        ((MonoidalClosed.pre α.hom).app (𝟙_ T.Modules) ⊗ₘ
          (MonoidalClosed.pre β.hom).app (𝟙_ T.Modules)) ≫
        (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι E.dual L.dual).inv) ≫
      flfEvalTensor E L
  simp only [← flfEvalTensor_comp_dualTensorIso]
  simp [flfEval_eq, finiteLocallyFree_dualTensorIso_hom_hom, finiteLocallyFree_dualTensorIso_inv_hom,
    Functor.Monoidal.μIso_hom, Functor.LaxMonoidal.μ_natural, MonoidalCategory.tensorHom_def,
    MonoidalCategory.whisker_exchange, MonoidalClosed.pre_comm_ihom_map,
    MonoidalClosed.curry_pre_app, ihomTensorIso_inv_ev,
    TauCeti.whiskerLeft_dualTensorIhom_app_comp_ev, ihomPreIso_inv_ev,
    ihomPreIso_hom_ev, ihomTensorIso_hom_ev, ihomPre_app_ev, MonoidalClosed.id_tensor_pre_app_comp_ev,
    ihomPreIso_natural_hom, ihomTensorIso_natural_hom]
  simp only [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hpre,
    ihomPreIso_natural_hom, ihomTensorIso_natural_hom, Functor.Monoidal.μIso_hom,
    Functor.LaxMonoidal.μ_natural]
  simp [flfEval_eq, finiteLocallyFree_dualTensorIso_hom_hom, finiteLocallyFree_dualTensorIso_inv_hom,
    Functor.Monoidal.μIso_hom, Functor.LaxMonoidal.μ_natural, MonoidalCategory.tensorHom_def,
    MonoidalCategory.whisker_exchange, MonoidalClosed.pre_comm_ihom_map, MonoidalClosed.curry_pre_app,
    ihomTensorIso_inv_ev, TauCeti.whiskerLeft_dualTensorIhom_app_comp_ev, ihomPreIso_inv_ev,
    ihomPreIso_hom_ev, ihomTensorIso_hom_ev, ihomPre_app_ev, MonoidalClosed.id_tensor_pre_app_comp_ev,
    ihomPreIso_natural_hom, ihomTensorIso_natural_hom]
  have hnat1 : (MonoidalClosed.pre (α.hom ⊗ₘ β.hom)).app (𝟙_ T.Modules) ≫
        (ihomPreIso (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι E L)).hom =
      (ihomPreIso (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι E' L')).hom ≫
        (MonoidalClosed.pre (α.hom ⊗ₘ β.hom)).app (𝟙_ T.Modules) :=
    ihomPreIso_natural_hom _ _ _ _ (by
      simp [Functor.Monoidal.μIso_hom, Functor.LaxMonoidal.μ_natural])
  simp only [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hpre, hnat1,
    ← MonoidalCategory.tensorHom_def]
  rw [Category.assoc ((ihomPreIso _).hom) ((MonoidalClosed.pre _).app (𝟙_ T.Modules))
    ((ihomTensorIso _ _).hom), ihomTensorIso_natural_hom]
  refine congrArg (· ≫ (ihom.ev (E.obj ⊗ L.obj)).app (𝟙_ T.Modules)) ?_
  refine congrArg (· ≫ (α_ E.obj L.obj ((ihom (E.obj ⊗ L.obj)).obj (𝟙_ T.Modules))).inv) ?_
  refine congrArg (E.obj ◁ L.obj ◁ ·) ?_
  refine congrArg (· ≫ (finiteLocallyFree_dualTensorIso E L).inv.hom) ?_
  simp only [Category.assoc]
  apply (cancel_epi ((ihomPreIso (Functor.Monoidal.μIso
    (Scheme.Modules.isFiniteLocallyFree T).ι E' L')).hom)).mpr
  apply (cancel_epi ((ihomTensorIso E'.obj L'.obj).hom)).mpr
  haveI : E.obj.IsLocallyFree := E.property.1
  haveI : E'.obj.IsLocallyFree := E'.property.1
  have hdtα : (TauCeti.dualTensorIhom E'.obj).app ((ihom L'.obj).obj (𝟙_ T.Modules)) ≫
        (MonoidalClosed.pre α.hom).app ((ihom L'.obj).obj (𝟙_ T.Modules)) =
      ((MonoidalClosed.pre α.hom).app (𝟙_ T.Modules) ▷ ((ihom L'.obj).obj (𝟙_ T.Modules))) ≫
        (TauCeti.dualTensorIhom E.obj).app ((ihom L'.obj).obj (𝟙_ T.Modules)) :=
    dualTensorIhom_nat_pre_left α.hom
  have hdtβ : (((ihom E.obj).obj (𝟙_ T.Modules)) ◁ (MonoidalClosed.pre β.hom).app (𝟙_ T.Modules)) ≫
        (TauCeti.dualTensorIhom E.obj).app ((ihom L.obj).obj (𝟙_ T.Modules)) =
      (TauCeti.dualTensorIhom E.obj).app ((ihom L'.obj).obj (𝟙_ T.Modules)) ≫
        (ihom E.obj).map ((MonoidalClosed.pre β.hom).app (𝟙_ T.Modules)) :=
    dualTensorIhom_nat_pre_right E β
  apply (cancel_mono ((TauCeti.dualTensorIhom E.obj).app ((ihom L.obj).obj (𝟙_ T.Modules)))).mp
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp,
    MonoidalCategory.tensorHom_def]
  rw [hdtβ, ← Category.assoc ((MonoidalClosed.pre α.hom).app (𝟙_ T.Modules) ▷
      ((ihom L'.obj).obj (𝟙_ T.Modules))) ((TauCeti.dualTensorIhom E.obj).app ((ihom L'.obj).obj (𝟙_ T.Modules)))
    ((ihom E.obj).map ((MonoidalClosed.pre β.hom).app (𝟙_ T.Modules))), ← hdtα]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  erw [Category.comp_id]
  erw [Category.comp_id]
  simp only [Category.assoc, IsIso.inv_hom_id, IsIso.inv_hom_id_assoc,
    eqToHom_naturality, eqToHom_trans, eqToHom_trans_assoc,
    ← eqToHom_map, ← Functor.map_comp, MonoidalClosed.pre_comm_ihom_map,
    MonoidalCategory.curriedTensor_obj_obj]
  exact dualTensor_tail_eq α β _ _ _ _


end HodgeAtoms.Stack
