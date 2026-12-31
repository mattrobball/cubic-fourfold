module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Basic

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- For any scheme `T` and modules `E, L`, the canonical currying isomorphism
`ihom (E ⊗ L) 𝒪 ≅ ihom E (ihom L 𝒪)` in `T.Modules`, built by Yoneda from associativity and
symmetry of `⊗`. -/
noncomputable def ihomTensorIso {T : Scheme.{u}} (E L : T.Modules) :
    (ihom (E ⊗ L)).obj (𝟙_ T.Modules) ≅ (ihom E).obj ((ihom L).obj (𝟙_ T.Modules)) :=
  Yoneda.fullyFaithful.preimageIso (NatIso.ofComponents
    (fun (Z : T.Modulesᵒᵖ) =>
      Equiv.toIso <|
      ((ihom.adjunction (E ⊗ L)).homEquiv Z.unop (𝟙_ T.Modules)).symm.trans <|
      (Iso.homCongr
        ((MonoidalCategory.tensorIso (β_ L E) (Iso.refl Z.unop)).symm ≪≫ α_ L E Z.unop)
        (Iso.refl _)).trans <|
      ((ihom.adjunction L).homEquiv (E ⊗ Z.unop) (𝟙_ T.Modules)).trans <|
      ((ihom.adjunction E).homEquiv Z.unop ((ihom L).obj (𝟙_ T.Modules))))
    (fun {Z₁ Z₂} f => by
      ext h
      let iso (Z : T.Modules) : (E ⊗ L) ⊗ Z ≅ L ⊗ (E ⊗ Z) :=
        (MonoidalCategory.tensorIso (β_ L E) (Iso.refl Z)).symm ≪≫ α_ L E Z
      change ((ihom.adjunction E).homEquiv Z₂.unop ((ihom L).obj (𝟙_ T.Modules)))
          (((ihom.adjunction L).homEquiv (E ⊗ Z₂.unop) (𝟙_ T.Modules))
            ((iso Z₂.unop).inv ≫
              ((ihom.adjunction (E ⊗ L)).homEquiv Z₂.unop (𝟙_ T.Modules)).symm (f.unop ≫ h))) =
        f.unop ≫ ((ihom.adjunction E).homEquiv Z₁.unop ((ihom L).obj (𝟙_ T.Modules)))
          (((ihom.adjunction L).homEquiv (E ⊗ Z₁.unop) (𝟙_ T.Modules))
            ((iso Z₁.unop).inv ≫
              ((ihom.adjunction (E ⊗ L)).homEquiv Z₁.unop (𝟙_ T.Modules)).symm h))
      have h1 : ((ihom.adjunction (E ⊗ L)).homEquiv Z₂.unop (𝟙_ T.Modules)).symm (f.unop ≫ h) =
          (E ⊗ L) ◁ f.unop ≫
            ((ihom.adjunction (E ⊗ L)).homEquiv Z₁.unop (𝟙_ T.Modules)).symm h :=
        Adjunction.homEquiv_naturality_left_symm _ _ _
      rw [h1, ← Category.assoc]
      have hnat : (iso Z₂.unop).inv ≫ (E ⊗ L) ◁ f.unop =
          L ◁ (E ◁ f.unop) ≫ (iso Z₁.unop).inv := by
        dsimp only [iso]
        simp only [Iso.trans_inv, Iso.symm_inv, MonoidalCategory.tensorIso_hom, Iso.refl_hom,
          Category.assoc, MonoidalCategory.tensorHom_id]
        rw [← MonoidalCategory.whisker_exchange]
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        exact (MonoidalCategory.associator_inv_naturality_right L E f.unop).symm
      rw [hnat, Category.assoc]
      change ((ihom.adjunction E).homEquiv Z₂.unop ((ihom L).obj (𝟙_ T.Modules)))
          (((ihom.adjunction L).homEquiv (E ⊗ Z₂.unop) (𝟙_ T.Modules))
            ((MonoidalCategory.tensorLeft L).map ((MonoidalCategory.tensorLeft E).map f.unop) ≫ _)) = _
      rw [Adjunction.homEquiv_naturality_left]
      exact Adjunction.homEquiv_naturality_left _ _ _))

/-- Functoriality of `(ihom ·).obj 𝟙` along an isomorphism `e : A ≅ B` in `T.Modules`,
defined directly by currying evaluation. -/
noncomputable def ihomPreIso {T : Scheme.{u}} {A B : T.Modules} (e : A ≅ B) :
    (ihom B).obj (𝟙_ T.Modules) ≅ (ihom A).obj (𝟙_ T.Modules) where
  hom := ((ihom.adjunction A).homEquiv ((ihom B).obj (𝟙_ T.Modules)) (𝟙_ T.Modules))
    ((e.hom ▷ (ihom B).obj (𝟙_ T.Modules)) ≫ (ihom.ev B).app (𝟙_ T.Modules))
  inv := ((ihom.adjunction B).homEquiv ((ihom A).obj (𝟙_ T.Modules)) (𝟙_ T.Modules))
    ((e.inv ▷ (ihom A).obj (𝟙_ T.Modules)) ≫ (ihom.ev A).app (𝟙_ T.Modules))
  hom_inv_id := by
    apply ((ihom.adjunction B).homEquiv _ (𝟙_ T.Modules)).symm.injective
    have h1 : B ◁ ((ihom.adjunction B).homEquiv ((ihom A).obj (𝟙_ T.Modules)) (𝟙_ T.Modules))
          ((e.inv ▷ (ihom A).obj (𝟙_ T.Modules)) ≫ (ihom.ev A).app (𝟙_ T.Modules)) ≫
          (ihom.ev B).app (𝟙_ T.Modules) =
        (e.inv ▷ (ihom A).obj (𝟙_ T.Modules)) ≫ (ihom.ev A).app (𝟙_ T.Modules) :=
      Equiv.symm_apply_apply ((ihom.adjunction B).homEquiv _ _) _
    have h2 : A ◁ ((ihom.adjunction A).homEquiv ((ihom B).obj (𝟙_ T.Modules)) (𝟙_ T.Modules))
          ((e.hom ▷ (ihom B).obj (𝟙_ T.Modules)) ≫ (ihom.ev B).app (𝟙_ T.Modules)) ≫
          (ihom.ev A).app (𝟙_ T.Modules) =
        (e.hom ▷ (ihom B).obj (𝟙_ T.Modules)) ≫ (ihom.ev B).app (𝟙_ T.Modules) :=
      Equiv.symm_apply_apply ((ihom.adjunction A).homEquiv _ _) _
    change B ◁ (_ ≫ _) ≫ (ihom.ev B).app (𝟙_ T.Modules) =
      B ◁ 𝟙 _ ≫ (ihom.ev B).app (𝟙_ T.Modules)
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h1,
      ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc, h2,
      ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, e.inv_hom_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  inv_hom_id := by
    apply ((ihom.adjunction A).homEquiv _ (𝟙_ T.Modules)).symm.injective
    have h1 : A ◁ ((ihom.adjunction A).homEquiv ((ihom B).obj (𝟙_ T.Modules)) (𝟙_ T.Modules))
          ((e.hom ▷ (ihom B).obj (𝟙_ T.Modules)) ≫ (ihom.ev B).app (𝟙_ T.Modules)) ≫
          (ihom.ev A).app (𝟙_ T.Modules) =
        (e.hom ▷ (ihom B).obj (𝟙_ T.Modules)) ≫ (ihom.ev B).app (𝟙_ T.Modules) :=
      Equiv.symm_apply_apply ((ihom.adjunction A).homEquiv _ _) _
    have h2 : B ◁ ((ihom.adjunction B).homEquiv ((ihom A).obj (𝟙_ T.Modules)) (𝟙_ T.Modules))
          ((e.inv ▷ (ihom A).obj (𝟙_ T.Modules)) ≫ (ihom.ev A).app (𝟙_ T.Modules)) ≫
          (ihom.ev B).app (𝟙_ T.Modules) =
        (e.inv ▷ (ihom A).obj (𝟙_ T.Modules)) ≫ (ihom.ev A).app (𝟙_ T.Modules) :=
      Equiv.symm_apply_apply ((ihom.adjunction B).homEquiv _ _) _
    change A ◁ (_ ≫ _) ≫ (ihom.ev A).app (𝟙_ T.Modules) =
      A ◁ 𝟙 _ ≫ (ihom.ev A).app (𝟙_ T.Modules)
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h1,
      ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc, h2,
      ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, e.hom_inv_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Evaluation compatibility for `(ihomPreIso e).inv`. -/
theorem ihomPreIso_inv_ev {T : Scheme.{u}} {A B : T.Modules} (e : A ≅ B) :
    (A ◁ (ihomPreIso e).inv) ≫ (e.hom ▷ (ihom B).obj (𝟙_ T.Modules)) ≫
      (ihom.ev B).app (𝟙_ T.Modules) =
    (ihom.ev A).app (𝟙_ T.Modules) := by
  rw [← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc]
  have h : B ◁ (ihomPreIso e).inv ≫ (ihom.ev B).app (𝟙_ T.Modules) =
      (e.inv ▷ (ihom A).obj (𝟙_ T.Modules)) ≫ (ihom.ev A).app (𝟙_ T.Modules) := by
    change ((ihom.adjunction B).homEquiv _ _).symm (ihomPreIso e).inv = _
    dsimp only [ihomPreIso]
    exact Equiv.symm_apply_apply _ _
  rw [h, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, e.hom_inv_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- Evaluation compatibility for `(ihomTensorIso E L).inv`. -/
theorem ihomTensorIso_inv_ev {T : Scheme.{u}} (E L : T.Modules) :
    ((E ⊗ L) ◁ (ihomTensorIso E L).inv) ≫ (ihom.ev (E ⊗ L)).app (𝟙_ T.Modules) =
    (β_ L E).inv ▷ (ihom E).obj ((ihom L).obj (𝟙_ T.Modules)) ≫
      (α_ L E ((ihom E).obj ((ihom L).obj (𝟙_ T.Modules)))).hom ≫
      L ◁ (ihom.ev E).app ((ihom L).obj (𝟙_ T.Modules)) ≫
      (ihom.ev L).app (𝟙_ T.Modules) := by
  let Z := (ihom E).obj ((ihom L).obj (𝟙_ T.Modules))
  have hmap := (Yoneda.fullyFaithful.map_preimage (NatIso.ofComponents
    (fun (W : T.Modulesᵒᵖ) =>
      Equiv.toIso <|
      ((ihom.adjunction (E ⊗ L)).homEquiv W.unop (𝟙_ T.Modules)).symm.trans <|
      (Iso.homCongr
        ((MonoidalCategory.tensorIso (β_ L E) (Iso.refl W.unop)).symm ≪≫ α_ L E W.unop)
        (Iso.refl _)).trans <|
      ((ihom.adjunction L).homEquiv (E ⊗ W.unop) (𝟙_ T.Modules)).trans <|
      ((ihom.adjunction E).homEquiv W.unop ((ihom L).obj (𝟙_ T.Modules))))
    (fun {Z₁ Z₂} f => by
      ext h
      let iso (W : T.Modules) : (E ⊗ L) ⊗ W ≅ L ⊗ (E ⊗ W) :=
        (MonoidalCategory.tensorIso (β_ L E) (Iso.refl W)).symm ≪≫ α_ L E W
      change ((ihom.adjunction E).homEquiv Z₂.unop ((ihom L).obj (𝟙_ T.Modules)))
          (((ihom.adjunction L).homEquiv (E ⊗ Z₂.unop) (𝟙_ T.Modules))
            ((iso Z₂.unop).inv ≫
              ((ihom.adjunction (E ⊗ L)).homEquiv Z₂.unop (𝟙_ T.Modules)).symm (f.unop ≫ h))) =
        f.unop ≫ ((ihom.adjunction E).homEquiv Z₁.unop ((ihom L).obj (𝟙_ T.Modules)))
          (((ihom.adjunction L).homEquiv (E ⊗ Z₁.unop) (𝟙_ T.Modules))
            ((iso Z₁.unop).inv ≫
              ((ihom.adjunction (E ⊗ L)).homEquiv Z₁.unop (𝟙_ T.Modules)).symm h))
      have h1 : ((ihom.adjunction (E ⊗ L)).homEquiv Z₂.unop (𝟙_ T.Modules)).symm (f.unop ≫ h) =
          (E ⊗ L) ◁ f.unop ≫
            ((ihom.adjunction (E ⊗ L)).homEquiv Z₁.unop (𝟙_ T.Modules)).symm h :=
        Adjunction.homEquiv_naturality_left_symm _ _ _
      rw [h1, ← Category.assoc]
      have hnat : (iso Z₂.unop).inv ≫ (E ⊗ L) ◁ f.unop =
          L ◁ (E ◁ f.unop) ≫ (iso Z₁.unop).inv := by
        dsimp only [iso]
        simp only [Iso.trans_inv, Iso.symm_inv, MonoidalCategory.tensorIso_hom, Iso.refl_hom,
          Category.assoc, MonoidalCategory.tensorHom_id]
        rw [← MonoidalCategory.whisker_exchange]
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        exact (MonoidalCategory.associator_inv_naturality_right L E f.unop).symm
      rw [hnat, Category.assoc]
      change ((ihom.adjunction E).homEquiv Z₂.unop ((ihom L).obj (𝟙_ T.Modules)))
          (((ihom.adjunction L).homEquiv (E ⊗ Z₂.unop) (𝟙_ T.Modules))
            ((MonoidalCategory.tensorLeft L).map ((MonoidalCategory.tensorLeft E).map f.unop) ≫ _)) = _
      rw [Adjunction.homEquiv_naturality_left]
      exact Adjunction.homEquiv_naturality_left _ _ _)).inv)
  have hcomp : (ihomTensorIso E L).inv =
      ((ihom.adjunction (E ⊗ L)).homEquiv Z (𝟙_ T.Modules))
        (((β_ L E).inv ▷ Z) ≫ (α_ L E Z).hom ≫
          L ◁ (ihom.ev E).app ((ihom L).obj (𝟙_ T.Modules)) ≫
          (ihom.ev L).app (𝟙_ T.Modules)) := by
    have heq := congrArg (fun η => η.app (Opposite.op Z) (𝟙 Z)) hmap
    dsimp only [ihomTensorIso]
    change 𝟙 Z ≫ _ = _ at heq
    rw [Category.id_comp] at heq
    refine heq.trans ?_
    change ((ihom.adjunction (E ⊗ L)).homEquiv Z (𝟙_ T.Modules))
      (((MonoidalCategory.tensorIso (β_ L E) (Iso.refl Z)).symm ≪≫ α_ L E Z).hom ≫
        ((ihom.adjunction L).homEquiv (E ⊗ Z) (𝟙_ T.Modules)).symm
          (((ihom.adjunction E).homEquiv Z ((ihom L).obj (𝟙_ T.Modules))).symm (𝟙 Z)) ≫
        𝟙 (𝟙_ T.Modules)) = _
    congr 1
    rw [Category.comp_id, Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    simp [MonoidalCategory.whiskerLeft_id, Category.id_comp, MonoidalCategory.tensorHom_id]
  change ((ihom.adjunction (E ⊗ L)).homEquiv Z (𝟙_ T.Modules)).symm (ihomTensorIso E L).inv = _
  rw [hcomp, Equiv.symm_apply_apply]

/-- For finite locally free sheaves `E, L` on a scheme `T`, the canonical isomorphism
`(E ⊗ L).dual ≅ E.dual ⊗ L.dual`. -/
noncomputable def finiteLocallyFree_dualTensorIso {T : Scheme.{u}}
    (E L : FiniteLocallyFreeSheaf T) :
    (E ⊗ L).dual ≅ E.dual ⊗ L.dual :=
  let μEL : E.obj ⊗ L.obj ≅ (E ⊗ L).obj :=
    Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι E L
  let μDL : E.dual.obj ⊗ L.dual.obj ≅ (E.dual ⊗ L.dual).obj :=
    Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι E.dual L.dual
  letI : L.dual.obj.IsQuasicoherent :=
    letI : L.dual.obj.IsLocallyFree := L.dual.property.1
    inferInstance
  let LdualQ : QuasicoherentSheaf T := ⟨L.dual.obj, inferInstance⟩
  let eDual : (ihom E.obj).obj ((ihom L.obj).obj (𝟙_ T.Modules)) ≅ E.dual.obj ⊗ L.dual.obj :=
    (ihom E.obj).mapIso (eqToIso (FiniteLocallyFreeSheaf.dual_obj L).symm) ≪≫
    eqToIso (FiniteLocallyFreeSheaf.internalHom_obj_obj E LdualQ).symm ≪≫
    (ObjectProperty.ι _).mapIso
      ((FiniteLocallyFreeSheaf.dualTensorInternalHomIso E).symm.app LdualQ)
  ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree T) <|
    eqToIso (FiniteLocallyFreeSheaf.dual_obj (E ⊗ L)) ≪≫
    ihomPreIso μEL ≪≫
    ihomTensorIso E.obj L.obj ≪≫
    eDual ≪≫
    μDL

/-- Unfolding equation for `(finiteLocallyFree_dualTensorIso E L).inv.hom`. -/
theorem finiteLocallyFree_dualTensorIso_inv_hom {T : Scheme.{u}}
    (E L : FiniteLocallyFreeSheaf T) :
    let μEL : E.obj ⊗ L.obj ≅ (E ⊗ L).obj :=
      Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι E L
    let μDL : E.dual.obj ⊗ L.dual.obj ≅ (E.dual ⊗ L.dual).obj :=
      Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι E.dual L.dual
    (μDL.hom ≫ (finiteLocallyFree_dualTensorIso E L).inv.hom) ≫
        eqToHom (FiniteLocallyFreeSheaf.dual_obj (E ⊗ L)) =
      (TauCeti.dualTensorIhom (C := T.Modules) E.obj).app L.dual.obj ≫
        (ihom E.obj).map (eqToHom (FiniteLocallyFreeSheaf.dual_obj L)) ≫
        (ihomTensorIso E.obj L.obj).inv ≫
        (ihomPreIso μEL).inv := by
  intro μEL μDL
  have : L.dual.obj.IsQuasicoherent :=
    letI : L.dual.obj.IsLocallyFree := L.dual.property.1
    inferInstance
  let LdualQ : QuasicoherentSheaf T := ⟨L.dual.obj, this⟩
  have h1 : (finiteLocallyFree_dualTensorIso E L).inv.hom =
      μDL.inv ≫
        ((FiniteLocallyFreeSheaf.dualTensorInternalHomIso E).hom.app LdualQ).hom ≫
        eqToHom (FiniteLocallyFreeSheaf.internalHom_obj_obj E LdualQ) ≫
        (ihom E.obj).map (eqToHom (FiniteLocallyFreeSheaf.dual_obj L)) ≫
        (ihomTensorIso E.obj L.obj).inv ≫
        (ihomPreIso μEL).inv ≫
        eqToHom (FiniteLocallyFreeSheaf.dual_obj (E ⊗ L)).symm := by
    dsimp only [finiteLocallyFree_dualTensorIso, ObjectProperty.isoMk]
    simp only [ObjectProperty.homMk_hom, Iso.trans_inv, eqToIso.inv, Category.assoc,
      Functor.mapIso_inv]
    rfl
  rw [h1]
  simp only [Iso.hom_inv_id_assoc, eqToHom_refl, Category.comp_id]
  rw [FiniteLocallyFreeSheaf.dualTensorInternalHomIso_hom_app_hom E LdualQ]
  have hcancel : ∀ {A B : T.Modules} (h : A = B) {C : T.Modules} (f : B ⟶ C),
      (eqToHom h.symm) ≫ (eqToHom h) ≫ f = f := by
    rintro A _ rfl _ f; simp
  erw [Category.assoc, hcancel (FiniteLocallyFreeSheaf.internalHom_obj_obj E LdualQ)]


/-- Unfolding equation for `(finiteLocallyFree_dualTensorIso E L).hom.hom`. -/
theorem finiteLocallyFree_dualTensorIso_hom_hom {T : Scheme.{u}}
    (E L : FiniteLocallyFreeSheaf T) :
    (finiteLocallyFree_dualTensorIso E L).hom.hom =
      eqToHom (FiniteLocallyFreeSheaf.dual_obj (E ⊗ L)) ≫
        (ihomPreIso (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι E L)).hom ≫
        (ihomTensorIso E.obj L.obj).hom ≫
        (ihom E.obj).map (eqToHom (FiniteLocallyFreeSheaf.dual_obj L).symm) ≫
        eqToHom (FiniteLocallyFreeSheaf.internalHom_obj_obj E
          ⟨L.dual.obj, by
            haveI : L.dual.obj.IsLocallyFree := L.dual.property.1
            infer_instance⟩).symm ≫
        ((ObjectProperty.ι _).mapIso
          ((FiniteLocallyFreeSheaf.dualTensorInternalHomIso E).symm.app
            ⟨L.dual.obj, by
              haveI : L.dual.obj.IsLocallyFree := L.dual.property.1
              infer_instance⟩)).hom ≫
        (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι E.dual L.dual).hom := by
  haveI : L.dual.obj.IsQuasicoherent :=
    letI : L.dual.obj.IsLocallyFree := L.dual.property.1
    inferInstance
  dsimp only [finiteLocallyFree_dualTensorIso, ObjectProperty.isoMk]
  simp only [ObjectProperty.homMk_hom, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom,
    eqToIso.inv, Iso.symm_hom, ObjectProperty.ι_map, Category.assoc]
  rfl

/-- Evaluation compatibility for `(ihomPreIso e).hom`. -/
theorem ihomPreIso_hom_ev {T : Scheme.{u}} {A B : T.Modules} (e : A ≅ B) :
    (A ◁ (ihomPreIso e).hom) ≫ (ihom.ev A).app (𝟙_ T.Modules) =
      (e.hom ▷ (ihom B).obj (𝟙_ T.Modules)) ≫ (ihom.ev B).app (𝟙_ T.Modules) := by
  change ((ihom.adjunction A).homEquiv _ _).symm (ihomPreIso e).hom =
      (e.hom ▷ (ihom B).obj (𝟙_ T.Modules)) ≫ (ihom.ev B).app (𝟙_ T.Modules)
  exact Equiv.symm_apply_apply _ _

/-- Evaluation compatibility for `(ihomTensorIso E L).hom`. -/
theorem ihomTensorIso_hom_ev {T : Scheme.{u}} (E L : T.Modules) :
    ((E ⊗ L) ◁ (ihomTensorIso E L).hom) ≫
        (β_ L E).inv ▷ (ihom E).obj ((ihom L).obj (𝟙_ T.Modules)) ≫
        (α_ L E ((ihom E).obj ((ihom L).obj (𝟙_ T.Modules)))).hom ≫
        L ◁ (ihom.ev E).app ((ihom L).obj (𝟙_ T.Modules)) ≫
        (ihom.ev L).app (𝟙_ T.Modules) =
      (ihom.ev (E ⊗ L)).app (𝟙_ T.Modules) := by
  rw [← ihomTensorIso_inv_ev, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Evaluation compatibility for `MonoidalClosed.pre`. -/
theorem ihomPre_app_ev {T : Scheme.{u}} {A A' : T.Modules} (f : A ⟶ A') (Z : T.Modules) :
    (A ◁ (MonoidalClosed.pre f).app Z) ≫ (ihom.ev A).app Z =
      (f ▷ (ihom A').obj Z) ≫ (ihom.ev A').app Z :=
  MonoidalClosed.uncurry_pre f Z

/-- Naturality of `ihomPreIso` in the isomorphism. -/
theorem ihomPreIso_natural_hom {T : Scheme.{u}} {A A' B B' : T.Modules}
    (e : A ≅ B) (e' : A' ≅ B') (f : A ⟶ A') (g : B ⟶ B')
    (h : f ≫ e'.hom = e.hom ≫ g) :
    (MonoidalClosed.pre g).app (𝟙_ T.Modules) ≫ (ihomPreIso e).hom =
      (ihomPreIso e').hom ≫ (MonoidalClosed.pre f).app (𝟙_ T.Modules) := by
  apply ((ihom.adjunction A).homEquiv _ _).symm.injective
  change A ◁ ((MonoidalClosed.pre g).app (𝟙_ T.Modules) ≫ (ihomPreIso e).hom) ≫
      (ihom.ev A).app (𝟙_ T.Modules) =
    A ◁ ((ihomPreIso e').hom ≫ (MonoidalClosed.pre f).app (𝟙_ T.Modules)) ≫
      (ihom.ev A).app (𝟙_ T.Modules)
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, ihomPreIso_hom_ev, ihomPre_app_ev]
  rw [← Category.assoc, ← Category.assoc, MonoidalCategory.whisker_exchange,
    MonoidalCategory.whisker_exchange]
  simp only [Category.assoc, ihomPreIso_hom_ev, ihomPre_app_ev]
  simp only [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, h]

/-- Naturality of `ihomTensorIso` in both tensor factors. -/
theorem ihomTensorIso_natural_hom {T : Scheme.{u}} {E E' L L' : T.Modules}
    (α : E ⟶ E') (β : L ⟶ L') :
    (MonoidalClosed.pre (α ⊗ₘ β)).app (𝟙_ T.Modules) ≫ (ihomTensorIso E L).hom =
      (ihomTensorIso E' L').hom ≫ (MonoidalClosed.pre α).app ((ihom L').obj (𝟙_ T.Modules)) ≫
        (ihom E).map ((MonoidalClosed.pre β).app (𝟙_ T.Modules)) := by
  apply (cancel_mono (ihomTensorIso E L).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply ((ihom.adjunction (E ⊗ L)).homEquiv _ _).symm.injective
  change (E ⊗ L) ◁ (MonoidalClosed.pre (α ⊗ₘ β)).app (𝟙_ T.Modules) ≫
      (ihom.ev (E ⊗ L)).app (𝟙_ T.Modules) =
    (E ⊗ L) ◁ ((ihomTensorIso E' L').hom ≫
      (MonoidalClosed.pre α).app ((ihom L').obj (𝟙_ T.Modules)) ≫
      (ihom E).map ((MonoidalClosed.pre β).app (𝟙_ T.Modules)) ≫
      (ihomTensorIso E L).inv) ≫ (ihom.ev (E ⊗ L)).app (𝟙_ T.Modules)
  rw [ihomPre_app_ev]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, ihomTensorIso_inv_ev]
  rw [← ihomTensorIso_hom_ev, ← Category.assoc, ← MonoidalCategory.whisker_exchange]
  rw [Category.assoc]
  rw [cancel_epi ((E ⊗ L) ◁ (ihomTensorIso E' L').hom)]
  simp only [← Category.assoc, ← MonoidalCategory.associator_naturality_right,
    ← MonoidalCategory.associator_inv_naturality_right, ← MonoidalCategory.whisker_exchange,
    ← MonoidalCategory.whiskerLeft_comp, ihomPre_app_ev, ihom.ev_naturality]
  simp only [MonoidalCategory.whisker_exchange, MonoidalCategory.associator_naturality_right,
    ← MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc, MonoidalCategory.associator_naturality_right,
    ← MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, ihom.ev_naturality]
  simp only [← Category.assoc, ihomPre_app_ev]
  simp only [← MonoidalCategory.whiskerLeft_comp, Category.assoc, ihom.ev_naturality]
  simp only [← Category.assoc, ihomPre_app_ev]
  simp only [Category.assoc, MonoidalCategory.associator_naturality_right,
    ← MonoidalCategory.whiskerLeft_comp, ihomPre_app_ev]
  simp only [← Category.assoc, MonoidalCategory.associator_naturality_left_assoc,
    MonoidalCategory.associator_naturality_middle_assoc, MonoidalCategory.associator_inv_naturality_left_assoc,
    MonoidalCategory.associator_inv_naturality_middle_assoc, MonoidalCategory.whisker_exchange_assoc,
    BraidedCategory.braiding_inv_naturality_assoc, MonoidalCategory.tensorHom_def,
    MonoidalCategory.comp_whiskerRight]
  simp only [MonoidalCategory.whiskerLeft_comp, ihomPre_app_ev]
  simp only [← MonoidalCategory.comp_whiskerRight, BraidedCategory.braiding_inv_naturality]
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.tensorHom_def,
    MonoidalCategory.associator_naturality, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whisker_exchange]
  simp only [MonoidalCategory.whiskerLeft_comp, ihomPre_app_ev]
  simp only [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.tensorHom_def',
    BraidedCategory.braiding_inv_naturality]
  rw [MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]
  rw [cancel_epi ((β_ L E).inv ▷ ((ihom E').obj ((ihom L').obj (𝟙_ T.Modules))))]
  simp only [← MonoidalCategory.tensorHom_id, MonoidalCategory.associator_naturality_assoc]
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_def,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whisker_exchange, ihomPre_app_ev]
  rw [cancel_epi (α_ L E ((ihom E').obj ((ihom L').obj (𝟙_ T.Modules)))).hom]
  simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id, ← MonoidalCategory.whisker_exchange]
  simp only [Category.assoc, ← MonoidalCategory.whisker_exchange_assoc]
  rfl

end HodgeAtoms.Stack
