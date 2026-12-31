module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.flf_dual_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.dual_inclusion_equivariance

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

local notation "pback" => Scheme.Modules.pullback
local notation "pf" => FiniteLocallyFreeSheaf.pullback
local notation "δ" => FiniteLocallyFreeSheaf.pullbackDualIso
local notation "ev" => FiniteLocallyFreeSheaf.evalIso
local notation "pc" => FiniteLocallyFreeSheaf.pullbackComp
local notation3 "D[" f "]" => CategoryTheory.Functor.map FiniteLocallyFreeSheaf.dualFunctor (Quiver.Hom.op f)
local notation3 "dm[" f "]" => CategoryTheory.NatTrans.app (CategoryTheory.MonoidalClosed.pre f) (𝟙_ _)

private noncomputable def flfObjIso {X Y : Scheme.{0}} (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) :
    ((pf f).obj E).obj ≅ (pback f).obj E.obj :=
  eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E)

private theorem flfObjIso_map {X Y : Scheme.{0}} (f : X ⟶ Y) {E F : FiniteLocallyFreeSheaf Y}
    (φ : E ⟶ F) :
    ((pf f).map φ).hom = (flfObjIso f E).hom ≫ (pback f).map φ.hom ≫ (flfObjIso f F).inv :=
  FiniteLocallyFreeSheaf.pullback_map_hom f φ

private noncomputable def flfObjIso₂ {X Y Z : Scheme.{0}} (a : X ⟶ Y) (θ : Y ⟶ Z)
    (F : FiniteLocallyFreeSheaf Z) :
    ((pf a).obj ((pf θ).obj F)).obj ≅ (pback a).obj ((pback θ).obj F.obj) :=
  flfObjIso a ((pf θ).obj F) ≪≫ (pback a).mapIso (flfObjIso θ F)

private theorem flfCompare_hom {D Z X : Scheme.{0}} (θ : D ⟶ Z) (a q : X ⟶ D)
    (h : a ≫ θ = q ≫ θ) (F : FiniteLocallyFreeSheaf Z)
    (h' : (pf (a ≫ θ)).obj F = (pf (q ≫ θ)).obj F) :
    ((pc a θ).hom.app F ≫ eqToHom h' ≫ (pc q θ).inv.app F).hom =
      (flfObjIso₂ a θ F).hom ≫
        ((Scheme.Modules.pullbackComp a θ).hom.app F.obj ≫
          (Scheme.Modules.pullbackCongr h).hom.app F.obj ≫
          (Scheme.Modules.pullbackComp q θ).inv.app F.obj) ≫ (flfObjIso₂ q θ F).inv := by
  have key : ∀ (b : X ⟶ Z) (hb : a ≫ θ = b) (h'' : (pf (a ≫ θ)).obj F = (pf b).obj F),
      (eqToHom h'').hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (a ≫ θ) F) ≫
        (Scheme.Modules.pullbackCongr hb).hom.app F.obj ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj b F).symm := by
    intro b hb h''
    subst hb
    have e1 : (Scheme.Modules.pullbackCongr (rfl : a ≫ θ = a ≫ θ)).hom.app F.obj = 𝟙 _ := by
      simp [Scheme.Modules.pullbackCongr]
    rw [e1, Category.id_comp, eqToHom_trans, eqToHom_refl]
    rfl
  simp only [ObjectProperty.FullSubcategory.comp_hom]
  rw [key _ h h', FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom,
    FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom]
  simp only [flfObjIso₂, flfObjIso, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, eqToIso.hom, eqToIso.inv, eqToHom_map, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem flfDual_comp' {X : Scheme.{0}} {E F G : FiniteLocallyFreeSheaf X} (x : E ⟶ F)
    (y : F ⟶ G) : D[x ≫ y] = D[y] ≫ D[x] := by
  rw [op_comp, Functor.map_comp]

private theorem middleCastChase {C : Type*} [Category C] {a b c d e : C} (x : a ⟶ b)
    (m : b ⟶ c) (I : d ≅ c) (s : c ⟶ e) :
    (x ≫ m ≫ I.inv) ≫ (I.hom ≫ s) = x ≫ m ≫ s := by
  simp

private theorem dualCastChase {X : Scheme.{0}} {a b : X.Modules} {P M : X.Modules} (hP : P = M)
    (h1 : a = b) (h2 : b = a) (d : a ⟶ SheafOfModules.dual P) :
    d = eqToHom h1 ≫ (eqToHom h2 ≫ d ≫ eqToHom (congrArg SheafOfModules.dual hP)) ≫
      dm[eqToHom hP] := by
  subst hP h1
  have e : dm[eqToHom (rfl : P = P)] = 𝟙 _ := by
    rw [eqToHom_refl, MonoidalClosed.pre_id, NatTrans.id_app]
  rw [e]
  exact ((Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id d))).symm

private theorem linearizedDualChase {C : Type*} [Category C]
    {x b c c' d e f g g' k l m n : C} (u : x ⟶ b) (v : b ⟶ c) (I : c' ≅ c) (w : c ⟶ d)
    (P : d ⟶ e) (R : e ⟶ f) (S : d ⟶ g) (Q : g ⟶ f) (y : b ⟶ k) (J : l ≅ k) (t : k ⟶ m)
    (K : n ≅ m) (z : m ⟶ g') (Q' : g' ⟶ g) (h3 : P ≫ R = S ≫ Q)
    (h : (v ≫ w) ≫ S = y ≫ t ≫ z ≫ Q') :
    (u ≫ v ≫ I.inv) ≫ (I.hom ≫ w ≫ P) ≫ R =
      (u ≫ y ≫ J.inv) ≫ (J.hom ≫ t ≫ K.inv) ≫ (K.hom ≫ z ≫ Q' ≫ Q) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h ⊢
  rw [h3, reassoc_of% h]

/-- One summand of the dualized inclusion: if the dual of the summand projection followed by
the quotient `s` is equivariant up to the global function `w`, then the inclusion followed by the
pulled back projection is equivariant up to `w`. -/
theorem tautologicalComponent_equivariant {D Z X : Scheme.{0}} (θ : D ⟶ Z) (a q : X ⟶ D)
    (h : a ≫ θ = q ≫ θ) (E F : FiniteLocallyFreeSheaf Z) (pr : E.obj ⟶ F.obj)
    (A B : FiniteLocallyFreeSheaf D) (dB : B.obj ⟶ SheafOfModules.dual A.obj)
    (s : (pback θ).obj (SheafOfModules.dual E.obj) ⟶ A.obj)
    (linA : (pback a).obj A.obj ≅ (pback q).obj A.obj)
    (linB : (pback a).obj B.obj ⟶ (pback q).obj B.obj)
    (w : Γ(X, ⊤))
    (hlinB : ((pback a).map dB ≫ (flfDualCompare a A).hom) ≫ dm[linA.inv] =
      linB ≫ (pback q).map dB ≫ (flfDualCompare q A).hom)
    (hs : (pback a).map ((pback θ).map dm[pr] ≫ s) ≫ linA.hom =
      ((Scheme.Modules.pullbackComp a θ).hom.app (SheafOfModules.dual F.obj) ≫
        (Scheme.Modules.pullbackCongr h).hom.app (SheafOfModules.dual F.obj) ≫
        (Scheme.Modules.pullbackComp q θ).inv.app (SheafOfModules.dual F.obj)) ≫
        Scheme.Modules.globalSectionsSmul
          ((pback q).obj ((pback θ).obj (SheafOfModules.dual F.obj))) w ≫
        (pback q).map ((pback θ).map dm[pr] ≫ s))
    (ι : B ⟶ (pf θ).obj E)
    (hι : ι = (ObjectProperty.homMk dB : B ⟶ A.dual) ≫
      D[(ObjectProperty.homMk
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj θ E.dual) ≫ s) :
          (pf θ).obj E.dual ⟶ A)] ≫
      (δ θ E.dual).inv ≫ (pf θ).map (ev E).inv) :
    (pback a).map ((ι.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj θ E)) ≫
          (pback θ).map pr) ≫
        (Scheme.Modules.pullbackComp a θ).hom.app F.obj ≫
        (Scheme.Modules.pullbackCongr h).hom.app F.obj ≫
        (Scheme.Modules.pullbackComp q θ).inv.app F.obj =
      linB ≫
        (pback q).map ((ι.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj θ E)) ≫
          (pback θ).map pr) ≫
        Scheme.Modules.globalSectionsSmul ((pback q).obj ((pback θ).obj F.obj)) w := by
  let prf : E ⟶ F := ObjectProperty.homMk pr
  let sf : (pf θ).obj E.dual ⟶ A :=
    ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj θ E.dual) ≫ s)
  let dBf : B ⟶ A.dual := ObjectProperty.homMk dB
  let dpr : F.dual ⟶ E.dual := D[prf]
  let sF : (pf θ).obj F.dual ⟶ A := (pf θ).map dpr ≫ sf
  let lA : (pf a).obj A ≅ (pf q).obj A :=
    ObjectProperty.isoMk _ (flfObjIso a A ≪≫ linA ≪≫ (flfObjIso q A).symm)
  let lB : (pf a).obj B ⟶ (pf q).obj B :=
    ObjectProperty.homMk ((flfObjIso a B).hom ≫ linB ≫ (flfObjIso q B).inv)
  have hD : ∀ {Y : Scheme.{0}} (G H : FiniteLocallyFreeSheaf Y) (f : G ⟶ H),
      (D[f]).hom = dm[f.hom] :=
    fun G H f => FiniteLocallyFreeSheaf.dualFunctor_map_hom f.op
  have hsFhom : sF.hom = (flfObjIso θ F.dual).hom ≫ (pback θ).map dm[pr] ≫ s := by
    have h1 : sF.hom = ((pf θ).map dpr).hom ≫ sf.hom := rfl
    have h2 : dpr.hom = dm[pr] := hD _ _ prf
    rw [h1, flfObjIso_map, h2]
    exact middleCastChase _ _ (flfObjIso θ E.dual) _
  have hlinB' : (pf a).map dBf ≫ (δ a A).hom ≫ D[lA.inv] =
      lB ≫ (pf q).map dBf ≫ (δ q A).hom := by
    apply ObjectProperty.hom_ext
    have e1 : ∀ (b : X ⟶ D), (δ b A).hom.hom =
        (flfObjIso b A.dual).hom ≫ (flfDualCompare b A).hom ≫ dm[(flfObjIso b A).hom] := by
      intro b
      have c : (flfDualCompare b A).hom =
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj b A.dual).symm ≫
            (δ b A).hom.hom ≫
            eqToHom (congrArg SheafOfModules.dual
              (FiniteLocallyFreeSheaf.pullback_obj_obj b A)) := rfl
      rw [c]
      exact dualCastChase (FiniteLocallyFreeSheaf.pullback_obj_obj b A)
        (FiniteLocallyFreeSheaf.pullback_obj_obj b A.dual)
        (FiniteLocallyFreeSheaf.pullback_obj_obj b A.dual).symm _
    have e2 : (D[lA.inv]).hom =
        dm[(flfObjIso q A).hom ≫ linA.inv ≫ (flfObjIso a A).inv] := by
      rw [hD]
      have : lA.inv.hom = (flfObjIso q A).hom ≫ linA.inv ≫ (flfObjIso a A).inv := by
        simp [lA]
      rw [this]
    have e3 : dm[(flfObjIso a A).hom] ≫
          dm[(flfObjIso q A).hom ≫ linA.inv ≫ (flfObjIso a A).inv] =
        dm[linA.inv] ≫ dm[(flfObjIso q A).hom] := by
      have m : ∀ {U V W : X.Modules} (x : U ⟶ V) (y : V ⟶ W),
          dm[y] ≫ dm[x] = dm[x ≫ y] := by
        intro U V W x y
        rw [MonoidalClosed.pre_map, NatTrans.comp_app]
      rw [m, m]
      congr 2
      simp
    have l1 : ((pf a).map dBf ≫ (δ a A).hom ≫ D[lA.inv]).hom =
        ((pf a).map dBf).hom ≫ (δ a A).hom.hom ≫ (D[lA.inv]).hom := rfl
    have l2 : (lB ≫ (pf q).map dBf ≫ (δ q A).hom).hom =
        lB.hom ≫ ((pf q).map dBf).hom ≫ (δ q A).hom.hom := rfl
    have l3 : lB.hom = (flfObjIso a B).hom ≫ linB ≫ (flfObjIso q B).inv := rfl
    have l4 : dBf.hom = dB := rfl
    rw [l1, l2, l3, e1 a, e1 q, e2, flfObjIso_map, flfObjIso_map, l4]
    exact linearizedDualChase _ _ _ _ _ _ _ _ _ _ _ _ _ _ e3 hlinB
  have hsF : (pf a).map sF ≫ lA.hom =
      ((pc a θ).hom.app F.dual ≫ eqToHom (by rw [h]) ≫ (pc q θ).inv.app F.dual) ≫
        (ObjectProperty.homMk (Scheme.Modules.globalSectionsSmul
          ((pf q).obj ((pf θ).obj F.dual)).obj w) :
            (pf q).obj ((pf θ).obj F.dual) ⟶ _) ≫ (pf q).map sF := by
    apply ObjectProperty.hom_ext
    have l1 : ((pf a).map sF ≫ lA.hom).hom = ((pf a).map sF).hom ≫ lA.hom.hom := rfl
    have l2 : ∀ (x : (pf a).obj ((pf θ).obj F.dual) ⟶ (pf q).obj ((pf θ).obj F.dual))
        (y : (pf q).obj ((pf θ).obj F.dual) ⟶ (pf q).obj ((pf θ).obj F.dual)),
        (x ≫ y ≫ (pf q).map sF).hom = x.hom ≫ y.hom ≫ ((pf q).map sF).hom :=
      fun _ _ => rfl
    have l3 : lA.hom.hom = (flfObjIso a A).hom ≫ linA.hom ≫ (flfObjIso q A).inv := rfl
    rw [l1, l2, l3, flfCompare_hom θ a q h, flfObjIso_map, flfObjIso_map]
    have l4 : ∀ (b : X ⟶ D), (flfObjIso b ((pf θ).obj F.dual)).hom ≫ (pback b).map sF.hom =
        (flfObjIso₂ b θ F.dual).hom ≫ (pback b).map ((pback θ).map dm[pr] ≫ s) := by
      intro b
      rw [hsFhom]
      exact (congrArg (_ ≫ ·) ((pback b).map_comp _ _)).trans (Category.assoc _ _ _).symm
    have l5 : (flfObjIso₂ q θ F.dual).inv ≫
          Scheme.Modules.globalSectionsSmul ((pf q).obj ((pf θ).obj F.dual)).obj w =
        Scheme.Modules.globalSectionsSmul _ w ≫ (flfObjIso₂ q θ F.dual).inv :=
      (Scheme.Modules.globalSectionsSmul_naturality _ w).symm
    have l6 : (flfObjIso₂ q θ F.dual).inv ≫ (flfObjIso q ((pf θ).obj F.dual)).hom ≫
        (pback q).map sF.hom = (pback q).map ((pback θ).map dm[pr] ≫ s) := by
      rw [l4 q, Iso.inv_hom_id_assoc]
    simp only [Category.assoc]
    rw [reassoc_of% (l4 a), Iso.inv_hom_id_assoc]
    erw [reassoc_of% l5, reassoc_of% l6]
    have := congrArg (fun t => (flfObjIso₂ a θ F.dual).hom ≫ t ≫ (flfObjIso q A).inv) hs
    simp only [Category.assoc] at this ⊢
    exact this
  have key := dualInclusion_equivariant θ a q h F A B dBf sF lA lB w hlinB' hsF
  have hnat : dBf ≫ D[sF] ≫ (δ θ F.dual).inv ≫ (pf θ).map (ev F).inv =
      ι ≫ (pf θ).map prf := by
    have n1 : D[sF] = D[sf] ≫ D[(pf θ).map dpr] := flfDual_comp' _ _
    have n0 := (Iso.eq_inv_comp (ev E)).2 (FiniteLocallyFreeSheaf.evalIso_naturality prf).symm
    have n2 : D[(pf θ).map dpr] ≫ (δ θ F.dual).inv =
        (δ θ E.dual).inv ≫ (pf θ).map ((ev E).inv ≫ prf ≫ (ev F).hom) :=
      (Iso.comp_inv_eq _).2 (((Iso.eq_inv_comp _).2
        ((FiniteLocallyFreeSheaf.pullbackDualIso_naturality θ dpr).symm.trans
          (congrArg (fun t => (pf θ).map t ≫ (δ θ F.dual).hom) n0))).trans
            (Category.assoc _ _ _).symm)
    have n4 : ((ev E).inv ≫ prf ≫ (ev F).hom) ≫ (ev F).inv = (ev E).inv ≫ prf := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have n3 : (pf θ).map ((ev E).inv ≫ prf ≫ (ev F).hom) ≫ (pf θ).map (ev F).inv =
        (pf θ).map (ev E).inv ≫ (pf θ).map prf :=
      ((pf θ).map_comp _ _).symm.trans ((congrArg (pf θ).map n4).trans ((pf θ).map_comp _ _))
    rw [hι, n1]
    have t : (D[sf] ≫ D[(pf θ).map dpr]) ≫ (δ θ F.dual).inv ≫ (pf θ).map (ev F).inv =
        (D[sf] ≫ (δ θ E.dual).inv ≫ (pf θ).map (ev E).inv) ≫ (pf θ).map prf :=
      (Category.assoc _ _ _).trans ((congrArg (D[sf] ≫ ·)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (pf θ).map (ev F).inv) n2).trans
          ((Category.assoc _ _ _).trans (congrArg ((δ θ E.dual).inv ≫ ·) n3))))).trans
        ((Category.assoc _ _ _).trans
          (congrArg (D[sf] ≫ ·) (Category.assoc _ _ _))).symm)
    exact (congrArg (dBf ≫ ·) t).trans (Category.assoc _ _ _).symm
  rw [hnat] at key
  have hm : (ι ≫ (pf θ).map prf).hom ≫ (flfObjIso θ F).hom =
      (ι.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj θ E)) ≫ (pback θ).map pr := by
    have h1 : (ι ≫ (pf θ).map prf).hom = ι.hom ≫ ((pf θ).map prf).hom := rfl
    rw [h1, flfObjIso_map]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  set κ := ι ≫ (pf θ).map prf with hκ
  have m1 : ∀ (b : X ⟶ D), (pback b).map (κ.hom ≫ (flfObjIso θ F).hom) =
      (flfObjIso b B).inv ≫ ((pf b).map κ).hom ≫ (flfObjIso₂ b θ F).hom := by
    intro b
    rw [flfObjIso_map]
    simp [flfObjIso₂]
  rw [← hm, m1 a, m1 q]
  have key' := congrArg (fun t => t.hom) key
  have k1 : ((pf a).map κ ≫ (pc a θ).hom.app F ≫ eqToHom (by rw [h]) ≫ (pc q θ).inv.app F).hom =
      ((pf a).map κ).hom ≫ ((pc a θ).hom.app F ≫ eqToHom (by rw [h]) ≫ (pc q θ).inv.app F).hom :=
    rfl
  have k2 : ∀ (x : (pf q).obj ((pf θ).obj F) ⟶ (pf q).obj ((pf θ).obj F)),
      (lB ≫ (pf q).map κ ≫ x).hom = lB.hom ≫ ((pf q).map κ).hom ≫ x.hom :=
    fun _ => rfl
  have l3 : lB.hom = (flfObjIso a B).hom ≫ linB ≫ (flfObjIso q B).inv := rfl
  rw [k1, k2, flfCompare_hom θ a q h, l3] at key'
  have n1 : (flfObjIso₂ q θ F).hom ≫
        Scheme.Modules.globalSectionsSmul ((pback q).obj ((pback θ).obj F.obj)) w =
      Scheme.Modules.globalSectionsSmul ((pf q).obj ((pf θ).obj F)).obj w ≫
        (flfObjIso₂ q θ F).hom :=
    (Scheme.Modules.globalSectionsSmul_naturality _ w).symm
  simp only [Category.assoc]
  rw [n1]
  have key'' := congrArg (fun t => (flfObjIso a B).inv ≫ t ≫ (flfObjIso₂ q θ F).hom) key'
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at key'' ⊢
  refine key''.trans ?_
  congr 3

end HodgeAtoms
