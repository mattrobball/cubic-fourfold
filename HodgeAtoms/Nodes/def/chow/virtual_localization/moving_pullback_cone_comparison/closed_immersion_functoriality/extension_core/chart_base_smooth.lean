module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
attribute [local instance] CategoryTheory.uliftCategory
local notation "SM" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
set_option quotPrecheck false in
local notation "ev" W:arg F:arg => Cat.Hom.toFunctor ((F).app ⟨W⟩)
local notation "cell" W:arg e:arg => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩)

/-- Transport smoothness of an atlas comparison across the identity
base maps of two Cartesian presentations. -/
theorem coneSpecialization_chartBaseSmooth {S T : StackInGroupoids.{u}}
    (k : T.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {A B : SmoothAtlas S.toSchPseudofunctor} {C D : SmoothAtlas T.toSchPseudofunctor}
    (i : B.U ⟶ A.U) (j : D.U ⟶ C.U) (g : C.U ⟶ A.U) (h : D.U ⟶ B.U)
    (ei : SM i ≫ A.map ≅ B.map ≫ 𝟙 S.toSchPseudofunctor)
    (ej : SM j ≫ C.map ≅ D.map ≫ 𝟙 T.toSchPseudofunctor)
    (eg : SM g ≫ A.map ≅ C.map ≫ k) (eh : SM h ≫ B.map ≅ D.map ≫ k)
    (hB : B = A) (hD : D = C)
    (hi : i = eqToHom (congrArg SmoothAtlas.U hB))
    (hj : j = eqToHom (congrArg SmoothAtlas.U hD))
    (r : SM h ≫ SM i ≅ SM j ≫ SM g)
    (hr : h ≫ i = j ≫ g)
    (w : ∀ (W : Scheme.{u}ᵒᵖ) (n : (schemeStack D.U).toSchPseudofunctor.obj ⟨W⟩),
      (cell W eh).inv.app n ≫ (cell W ei).inv.app ((ev W (SM h)).obj n) ≫
        (ev W A.map).map ((cell W r).hom.app n) =
      (ev W k).map ((cell W ej).inv.app n) ≫ (cell W eg).inv.app ((ev W (SM j)).obj n))
    (hl : IsSmoothAtlasLift k A C g eg) :
    let uA : (SM (𝟙 A.U) :
        (schemeStack A.U).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id A.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj A.U)
    let eA := Bicategory.whiskerRightIso uA A.map ≪≫
      (Bicategory.leftUnitor (a := (schemeStack A.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) A.map) ≪≫
      (Bicategory.rightUnitor (a := (schemeStack A.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) A.map).symm
    let uC : (SM (𝟙 C.U) :
        (schemeStack C.U).toSchPseudofunctor ⟶ (schemeStack C.U).toSchPseudofunctor) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id C.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj C.U)
    let eC := Bicategory.whiskerRightIso uC C.map ≪≫
      (Bicategory.leftUnitor (a := (schemeStack C.U).toSchPseudofunctor) (b := T.toSchPseudofunctor) C.map) ≪≫
      (Bicategory.rightUnitor (a := (schemeStack C.U).toSchPseudofunctor) (b := T.toSchPseudofunctor) C.map).symm
    HEq ei eA → HEq ej eC → IsSmoothAtlasLift k B D h eh := by
  subst B D
  rw [eqToHom_refl] at hi hj
  subst i j
  rw [Category.id_comp, Category.comp_id] at hr
  subst h
  intro uA eA uC eC heA heC
  rw [eq_of_heq heA, eq_of_heq heC] at w
  suffices eh = eg by rw [this]; exact hl
  suffices eh.symm = eg.symm from congrArg Iso.symm this
  ext ⟨W⟩ n
  have hw := w W n
  let m := (ev W (SM g)).obj n
  let a := (cell W uA).inv.app m
  let c := (cell W uC).inv.app n
  let b := (cell W r).hom.app n
  have ha : (cell W eA).inv.app m = (ev W A.map).map a := by
    simp only [eA, a, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
    erw [Pseudofunctor.StrongTrans.isoApp_inv eA]
    change (𝟙 _ ≫ 𝟙 _) ≫ (ev W A.map).map ((uA.inv.as.app ⟨W⟩).toNatTrans.app m) = _
    erw [Category.id_comp, Category.id_comp]
  have hc : (cell W eC).inv.app n = (ev W C.map).map c := by
    simp only [eC, c, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
    erw [Pseudofunctor.StrongTrans.isoApp_inv eC]
    change (𝟙 _ ≫ 𝟙 _) ≫ (ev W C.map).map ((uC.inv.as.app ⟨W⟩).toNatTrans.app n) = _
    erw [Category.id_comp, Category.id_comp]
  have hab : a ≫ b = (ev W (SM g)).map c :=
    Discrete.hom_eq (X := m.down) (Y := ((ev W (SM g)).obj ((ev W (SM (𝟙 C.U))).obj n)).down)
  have hn := (cell W eg).inv.naturality c
  erw [ha, hc, ← Functor.map_comp, hab] at hw
  change (ev W k).map ((ev W C.map).map c) ≫ _ =
    (cell W eg).inv.app n ≫ (ev W A.map).map ((ev W (SM g)).map c) at hn
  erw [hn] at hw
  simp only [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv] at hw
  exact (cancel_mono ((ev W A.map).map ((ev W (SM g)).map c))).mp hw

end HodgeAtoms.Stack
