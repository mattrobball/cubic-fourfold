module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.GlobalSections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualizedSquare

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)
open scoped MonoidalCategory

namespace HodgeAtoms

local notation "pf" => FiniteLocallyFreeSheaf.pullback
local notation "δ" => FiniteLocallyFreeSheaf.pullbackDualIso
local notation "ev" => FiniteLocallyFreeSheaf.evalIso
local notation "pc" => FiniteLocallyFreeSheaf.pullbackComp
local notation3 "D[" f "]" => CategoryTheory.Functor.map FiniteLocallyFreeSheaf.dualFunctor (Quiver.Hom.op f)
local notation3 "σ[" F ", " w "]" =>
  (ObjectProperty.homMk (Scheme.Modules.globalSectionsSmul (CategoryTheory.ObjectProperty.FullSubcategory.obj F) w) :
    F ⟶ F)

private theorem flfSmul_naturality {X : Scheme.{0}} {F G : FiniteLocallyFreeSheaf X} (f : F ⟶ G)
    (w : Γ(X, ⊤)) : σ[F, w] ≫ f = f ≫ σ[G, w] := by
  apply ObjectProperty.hom_ext
  exact Scheme.Modules.globalSectionsSmul_naturality f.hom w

private theorem flfSmul_dual {X : Scheme.{0}} (F : FiniteLocallyFreeSheaf X) (w : Γ(X, ⊤)) :
    D[σ[F, w]] = σ[F.dual, w] := by
  apply ObjectProperty.hom_ext
  rw [FiniteLocallyFreeSheaf.dualFunctor_map_hom]
  exact (Scheme.Modules.pre_globalSectionsSmul _ _ w).trans
    (Scheme.Modules.ihom_map_globalSectionsSmul _ _ w)

private theorem flfDual_comp {X : Scheme.{0}} {E F G : FiniteLocallyFreeSheaf X} (x : E ⟶ F)
    (y : F ⟶ G) : D[x ≫ y] = D[y] ≫ D[x] := by
  rw [op_comp, Functor.map_comp]

private theorem flfDual_id {X : Scheme.{0}} (E : FiniteLocallyFreeSheaf X) :
    D[𝟙 E] = 𝟙 E.dual := by
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

private theorem flfCongr_naturality {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g)
    {F G : FiniteLocallyFreeSheaf Y} (φ : F ⟶ G) :
    (pf f).map φ ≫ eqToHom (by rw [h]) = eqToHom (by rw [h]) ≫ (pf g).map φ := by
  subst h
  exact (Category.comp_id _).trans (Category.id_comp _).symm

private theorem flfCongr_dual {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g)
    (E : FiniteLocallyFreeSheaf Y) :
    eqToHom (show (pf f).obj E.dual = (pf g).obj E.dual by rw [h]) ≫ (δ g E).hom =
      (δ f E).hom ≫ D[eqToHom (show (pf g).obj E = (pf f).obj E by rw [h])] := by
  subst h
  refine (Category.id_comp _).trans ?_
  refine ((δ f E).hom ≫= FiniteLocallyFreeSheaf.dualFunctor.map_id _).trans (Category.comp_id _)
    |>.symm

private theorem compareDualChase {C : Type*} [Category C]
    {A B E F G H I J : C} (dab : B ⟶ H) (Dca : H ⟶ I) (cai : B ⟶ A) (Pa : A ⟶ I)
    (cah : A ⟶ B) (dqb : E ⟶ J) (Dcq : J ⟶ G) (cqi : E ⟶ F) (Pq : F ⟶ G)
    (kc : B ⟶ E) (Dk : H ⟶ J) (Dai : I ⟶ H) (Dm : I ⟶ G)
    (ha : dab ≫ Dca = cai ≫ Pa) (hq : dqb ≫ Dcq = cqi ≫ Pq) (hc : kc ≫ dqb = dab ≫ Dk)
    (h1 : cah ≫ cai = 𝟙 A) (hDa : Dca ≫ Dai = 𝟙 H) (hDm : Dm = Dai ≫ Dk ≫ Dcq) :
    (cah ≫ kc ≫ cqi) ≫ Pq = Pa ≫ Dm := by
  have hPa : Pa = cah ≫ dab ≫ Dca := by rw [ha, reassoc_of% h1]
  rw [hPa, hDm]
  simp only [Category.assoc]
  rw [← hq, reassoc_of% hc, reassoc_of% hDa]

private theorem dualInclusionChase {C : Type*} [Category C]
    {o1 o2 o3 o4 o5 o6 p1 p2 p3 p4 : C}
    (adB : o1 ⟶ o2) (aDs : o2 ⟶ o3) (ai : o3 ⟶ o4) (aev : o4 ⟶ o5) (cF : o5 ⟶ o6)
    (lB : o1 ⟶ p1) (qdB : p1 ⟶ p2) (qDs : p2 ⟶ p3) (qi : p3 ⟶ p4) (qev : p4 ⟶ o6)
    (sF : o6 ⟶ o6)
    {x y z u : C} (cDD : o4 ⟶ p4) (δaA : o2 ⟶ x) (Das : x ⟶ y) (dai : y ⟶ o3)
    (Dci : y ⟶ z) (dqi : z ⟶ p3) (Dl : x ⟶ u) (Dqs : u ⟶ z) (sD : z ⟶ z) (δqA : p2 ⟶ u)
    (δqθ : p3 ⟶ z)
    (hev : aev ≫ cF = cDD ≫ qev) (ha : aDs = δaA ≫ Das ≫ dai)
    (hΦ : (dai ≫ ai) ≫ cDD = Dci ≫ (dqi ≫ qi)) (hD : Das ≫ Dci = Dl ≫ Dqs ≫ sD)
    (hlin : adB ≫ δaA ≫ Dl = lB ≫ qdB ≫ δqA) (hq : qDs ≫ δqθ = δqA ≫ Dqs)
    (hcan : δqθ ≫ dqi = 𝟙 p3) (hs : sD ≫ dqi ≫ qi ≫ qev = (dqi ≫ qi ≫ qev) ≫ sF) :
    (adB ≫ aDs ≫ ai ≫ aev) ≫ cF = lB ≫ (qdB ≫ qDs ≫ qi ≫ qev) ≫ sF := by
  simp only [Category.assoc] at hΦ hs ⊢
  rw [hev, ha]
  simp only [Category.assoc]
  rw [reassoc_of% hΦ, reassoc_of% hD, reassoc_of% hlin, hs, ← reassoc_of% hq,
    reassoc_of% hcan]

private theorem map_comp_four {C E : Type*} [Category C] [Category E] (F : C ⥤ E)
    {a b c d e : C} (x : a ⟶ b) (y : b ⟶ c) (z : c ⟶ d) (t : d ⟶ e) :
    F.map (x ≫ y ≫ z ≫ t) = F.map x ≫ F.map y ≫ F.map z ≫ F.map t := by
  simp only [Functor.map_comp]

private theorem pullbackInclusionChase {C : Type*} [Category C]
    {o1 o2 o3 o4 o5 o6 x y z p4 : C} (edB : o1 ⟶ o2) (eDQ : o2 ⟶ o3) (eδi : o3 ⟶ o4)
    (eev : o4 ⟶ o5) (cp : o5 ⟶ o6) (δeA : o2 ⟶ x) (DeQ : x ⟶ y) (dei : y ⟶ o3)
    (cDD : o4 ⟶ p4) (θev : p4 ⟶ o6) (Dci : y ⟶ z) (δθi : z ⟶ p4) (Dbig : x ⟶ z)
    (hnat : eDQ = δeA ≫ DeQ ≫ dei) (hev : eev ≫ cp = cDD ≫ θev)
    (hΦ : dei ≫ eδi ≫ cDD = Dci ≫ δθi) (hD : Dbig = DeQ ≫ Dci) :
    (edB ≫ eDQ ≫ eδi ≫ eev) ≫ cp = (edB ≫ δeA) ≫ Dbig ≫ δθi ≫ θev := by
  simp only [Category.assoc]
  rw [hev, hnat, hD]
  simp only [Category.assoc]
  rw [reassoc_of% hΦ]

private theorem compositeDualChase {C : Type*} [Category C] {A B E F G : C}
    (d : A ⟶ B) (di : B ⟶ A) (Dc : B ⟶ E) (Dci : E ⟶ B) (ch : F ⟶ A) (ci : A ⟶ F)
    (m : F ⟶ G) (mi : G ⟶ F) (n : G ⟶ E) (ni : E ⟶ G) (h : d ≫ Dc = ci ≫ m ≫ n)
    (hc : ch ≫ ci = 𝟙 F) (hd : d ≫ di = 𝟙 A) (hm : mi ≫ m = 𝟙 G) (hn : ni ≫ n = 𝟙 E)
    (hD : Dc ≫ Dci = 𝟙 B) : ni ≫ mi ≫ ch = Dci ≫ di := by
  have h' : ch ≫ d ≫ Dc = m ≫ n := by rw [h, reassoc_of% hc]
  have key : ch ≫ d = m ≫ n ≫ Dci := by
    rw [← reassoc_of% h', hD, Category.comp_id]
  have e : ch = m ≫ n ≫ Dci ≫ di := by
    rw [← reassoc_of% key, hd, Category.comp_id]
  rw [e, reassoc_of% hm, reassoc_of% hn]

private theorem dualEqChase {C : Type*} [Category C] {B P Q R T U V W : C}
    (j : B ⟶ P) (πev : P ⟶ Q) (δ' : Q ⟶ R) (δi : R ⟶ Q) (πevi : Q ⟶ P) (evP : P ⟶ T)
    (Dδ : T ⟶ R) (evB : B ⟶ U) (DDj : U ⟶ T) (dB : B ⟶ V) (evDA : V ⟶ W) (DDdB : U ⟶ W)
    {X : C} (DevA : W ⟶ X) (DQ : X ⟶ R) (DQ' : V ⟶ R) (hX : X = V) (hDQ : DQ' = eqToHom hX.symm ≫ DQ)
    (hpe : πev ≫ δ' = evP ≫ Dδ) (hj : j ≫ evP = evB ≫ DDj)
    (hD : DDj ≫ Dδ = DDdB ≫ DevA ≫ DQ) (hdB : dB ≫ evDA = evB ≫ DDdB)
    (htri : evDA ≫ DevA = eqToHom hX.symm) (h1 : δ' ≫ δi = 𝟙 Q) (h2 : πev ≫ πevi = 𝟙 P) :
    j = dB ≫ DQ' ≫ δi ≫ πevi := by
  have key : j ≫ πev ≫ δ' = dB ≫ DQ' := by
    rw [hpe, reassoc_of% hj, hD, ← reassoc_of% hdB, reassoc_of% htri, hDQ]
  rw [← reassoc_of% key, reassoc_of% h1, h2, Category.comp_id]

/-- The comparison of the two iterated pullbacks along `a` and `q` of a map `θ` which they
equalize commutes with maps of sheaves. -/
theorem pullbackCompare_naturality {D Z X : Scheme.{0}} (θ : D ⟶ Z) (a q : X ⟶ D)
    (h : a ≫ θ = q ≫ θ) {F G : FiniteLocallyFreeSheaf Z} (φ : F ⟶ G) :
    (pf a).map ((pf θ).map φ) ≫
        (pc a θ).hom.app G ≫ eqToHom (by rw [h]) ≫ (pc q θ).inv.app G =
      ((pc a θ).hom.app F ≫ eqToHom (by rw [h]) ≫ (pc q θ).inv.app F) ≫
        (pf q).map ((pf θ).map φ) :=
  ((pc a θ).hom.naturality_assoc φ _).trans <|
    ((pc a θ).hom.app F ≫= ((reassoc_of% (flfCongr_naturality h φ)) _)).trans <|
      ((pc a θ).hom.app F ≫= eqToHom (by rw [h]) ≫= (pc q θ).inv.naturality φ).trans <|
        by simp only [Category.assoc]; rfl

/-- The comparison of the two iterated pullbacks is compatible with pullback of duals. -/
theorem pullbackCompare_dual {D Z X : Scheme.{0}} (θ : D ⟶ Z) (a q : X ⟶ D)
    (h : a ≫ θ = q ≫ θ) (G : FiniteLocallyFreeSheaf Z) :
    ((pc a θ).hom.app G.dual ≫ eqToHom (by rw [h]) ≫ (pc q θ).inv.app G.dual) ≫
        (pf q).map (δ θ G).hom ≫ (δ q ((pf θ).obj G)).hom =
      ((pf a).map (δ θ G).hom ≫ (δ a ((pf θ).obj G)).hom) ≫
        D[(pc q θ).hom.app G ≫ eqToHom (show (pf (q ≫ θ)).obj G = (pf (a ≫ θ)).obj G by rw [h]) ≫
          (pc a θ).inv.app G] := by
  refine compareDualChase (δ (a ≫ θ) G).hom D[(pc a θ).hom.app G] ((pc a θ).inv.app G.dual) _
    ((pc a θ).hom.app G.dual) (δ (q ≫ θ) G).hom D[(pc q θ).hom.app G]
    ((pc q θ).inv.app G.dual) _ (eqToHom (by rw [h]))
    D[eqToHom (show (pf (q ≫ θ)).obj G = (pf (a ≫ θ)).obj G by rw [h])]
    D[(pc a θ).inv.app G] _ (FiniteLocallyFreeSheaf.pullbackDualIso_hom_comp a θ G)
    (FiniteLocallyFreeSheaf.pullbackDualIso_hom_comp q θ G) (flfCongr_dual h G)
    ((pc a θ).hom_inv_id_app G.dual) ?_ ?_
  · exact (flfDual_comp _ _).symm.trans
      ((congrArg (fun t => D[t]) ((pc a θ).inv_hom_id_app G)).trans (flfDual_id _))
  · exact (flfDual_comp _ _).trans
      ((congrArg (· ≫ _) (flfDual_comp _ _)).trans (Category.assoc _ _ _))

/-- Dualizing an equivariant (up to a global function `w`) quotient map gives an equivariant
(up to `w`) inclusion. -/
theorem dualInclusion_equivariant {D Z X : Scheme.{0}} (θ : D ⟶ Z) (a q : X ⟶ D)
    (h : a ≫ θ = q ≫ θ) (F : FiniteLocallyFreeSheaf Z) (A B : FiniteLocallyFreeSheaf D)
    (dB : B ⟶ A.dual) (s : (pf θ).obj F.dual ⟶ A)
    (linA : (pf a).obj A ≅ (pf q).obj A) (linB : (pf a).obj B ⟶ (pf q).obj B)
    (w : Γ(X, ⊤))
    (hlinB : (pf a).map dB ≫ (δ a A).hom ≫ D[linA.inv] = linB ≫ (pf q).map dB ≫ (δ q A).hom)
    (hs : (pf a).map s ≫ linA.hom =
      ((pc a θ).hom.app F.dual ≫ eqToHom (by rw [h]) ≫ (pc q θ).inv.app F.dual) ≫
        σ[(pf q).obj ((pf θ).obj F.dual), w] ≫ (pf q).map s) :
    (pf a).map (dB ≫ D[s] ≫ (δ θ F.dual).inv ≫ (pf θ).map (ev F).inv) ≫
        (pc a θ).hom.app F ≫ eqToHom (by rw [h]) ≫ (pc q θ).inv.app F =
      linB ≫ (pf q).map (dB ≫ D[s] ≫ (δ θ F.dual).inv ≫ (pf θ).map (ev F).inv) ≫
        σ[(pf q).obj ((pf θ).obj F), w] := by
  let cmp : (G : FiniteLocallyFreeSheaf Z) →
      ((pf a).obj ((pf θ).obj G) ≅ (pf q).obj ((pf θ).obj G)) := fun G =>
    (pc a θ).app G ≪≫ eqToIso (by rw [h]) ≪≫ ((pc q θ).app G).symm
  have hcmpinv : (cmp F.dual).inv = (pc q θ).hom.app F.dual ≫
      eqToHom (show (pf (q ≫ θ)).obj F.dual = (pf (a ≫ θ)).obj F.dual by rw [h]) ≫
      (pc a θ).inv.app F.dual := Category.assoc _ _ _
  let Φa := (pf a).mapIso (δ θ F.dual) ≪≫ δ a ((pf θ).obj F.dual)
  let Φq := (pf q).mapIso (δ θ F.dual) ≪≫ δ q ((pf θ).obj F.dual)
  have hΦ : Φa.inv ≫ (cmp F.dual.dual).hom = D[(cmp F.dual).inv] ≫ Φq.inv := by
    refine (Iso.inv_comp_eq Φa).2 ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine (Iso.eq_comp_inv Φq).2 ?_
    exact (pullbackCompare_dual θ a q h F.dual).trans
      (congrArg (fun t => Φa.hom ≫ D[t]) hcmpinv.symm)
  have hs' : (cmp F.dual).inv ≫ (pf a).map s =
      σ[(pf q).obj ((pf θ).obj F.dual), w] ≫ (pf q).map s ≫ linA.inv := by
    refine (Iso.inv_comp_eq _).2 ?_
    refine Eq.trans ?_ (congrArg ((cmp F.dual).hom ≫ ·) (Category.assoc _ _ _))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact (Iso.eq_comp_inv linA).2 (hs.trans (Category.assoc _ _ _).symm |>.trans rfl)
  have hD : D[(pf a).map s] ≫ D[(cmp F.dual).inv] =
      D[linA.inv] ≫ D[(pf q).map s] ≫ σ[((pf q).obj ((pf θ).obj F.dual)).dual, w] := by
    exact (flfDual_comp _ _).symm.trans ((congrArg (fun t => D[t]) hs').trans
      ((flfDual_comp _ _).trans ((congrArg₂ (· ≫ ·) (flfDual_comp _ _) (flfSmul_dual _ _)).trans
        (Category.assoc _ _ _))))
  have hnat : (pf a).map D[s] =
      (δ a A).hom ≫ D[(pf a).map s] ≫ (δ a ((pf θ).obj F.dual)).inv :=
    ((Iso.eq_comp_inv _).2 (FiniteLocallyFreeSheaf.pullbackDualIso_naturality a s)).trans
      (Category.assoc _ _ _)
  have hev : (pf a).map ((pf θ).map (ev F).inv) ≫ (cmp F).hom =
      (cmp F.dual.dual).hom ≫ (pf q).map ((pf θ).map (ev F).inv) :=
    pullbackCompare_naturality θ a q h (ev F).inv
  have hw : σ[((pf q).obj ((pf θ).obj F.dual)).dual, w] ≫ (δ q ((pf θ).obj F.dual)).inv ≫
      (pf q).map (δ θ F.dual).inv ≫ (pf q).map ((pf θ).map (ev F).inv) =
      ((δ q ((pf θ).obj F.dual)).inv ≫ (pf q).map (δ θ F.dual).inv ≫
        (pf q).map ((pf θ).map (ev F).inv)) ≫ σ[(pf q).obj ((pf θ).obj F), w] :=
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      (flfSmul_naturality (Φq.inv ≫ (pf q).map ((pf θ).map (ev F).inv)) w)).trans
      (congrArg (· ≫ _) (Category.assoc _ _ _))
  refine (congrArg (· ≫ _) (map_comp_four (pf a) dB D[s] (δ θ F.dual).inv
    ((pf θ).map (ev F).inv))).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => linB ≫ t ≫ σ[(pf q).obj ((pf θ).obj F), w])
    (map_comp_four (pf q) dB D[s] (δ θ F.dual).inv ((pf θ).map (ev F).inv))).symm
  exact dualInclusionChase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hev hnat hΦ hD hlinB (FiniteLocallyFreeSheaf.pullbackDualIso_naturality q s)
    (δ q ((pf θ).obj F.dual)).hom_inv_id hw

/-- Pulling back a dualized inclusion along `e` gives the dualized inclusion of the pulled back
quotient. -/
theorem dualInclusion_pullback {D P Z : Scheme.{0}} (e : D ⟶ P) (π : P ⟶ Z) (θ : D ⟶ Z)
    (hθ : e ≫ π = θ) (F : FiniteLocallyFreeSheaf Z) (A B : FiniteLocallyFreeSheaf P)
    (dB : B ⟶ A.dual) (Q : (pf π).obj F.dual ⟶ A) :
    (pf e).map (dB ≫ D[Q] ≫ (δ π F.dual).inv ≫ (pf π).map (ev F).inv) ≫
        (pc e π).hom.app F ≫ eqToHom (by rw [hθ]) =
      ((pf e).map dB ≫ (δ e A).hom) ≫
        D[eqToHom (show (pf θ).obj F.dual = (pf (e ≫ π)).obj F.dual by rw [hθ]) ≫
          (pc e π).inv.app F.dual ≫ (pf e).map Q] ≫
        (δ θ F.dual).inv ≫ (pf θ).map (ev F).inv := by
  subst hθ
  have hnat : (pf e).map D[Q] =
      (δ e A).hom ≫ D[(pf e).map Q] ≫ (δ e ((pf π).obj F.dual)).inv :=
    ((Iso.eq_comp_inv _).2 (FiniteLocallyFreeSheaf.pullbackDualIso_naturality e Q)).trans
      (Category.assoc _ _ _)
  have hev : (pf e).map ((pf π).map (ev F).inv) ≫ (pc e π).hom.app F =
      (pc e π).hom.app F.dual.dual ≫ (pf (e ≫ π)).map (ev F).inv :=
    (pc e π).hom.naturality (ev F).inv
  have hΦ : (δ e ((pf π).obj F.dual)).inv ≫ (pf e).map (δ π F.dual).inv ≫
      (pc e π).hom.app F.dual.dual =
      D[(pc e π).inv.app F.dual] ≫ (δ (e ≫ π) F.dual).inv := by
    refine compositeDualChase (δ (e ≫ π) F.dual).hom _ D[(pc e π).hom.app F.dual]
      D[(pc e π).inv.app F.dual] ((pc e π).hom.app F.dual.dual) ((pc e π).inv.app F.dual.dual)
      ((pf e).map (δ π F.dual).hom) _ (δ e ((pf π).obj F.dual)).hom _
      (FiniteLocallyFreeSheaf.pullbackDualIso_hom_comp e π F.dual)
      ((pc e π).hom_inv_id_app F.dual.dual) (δ (e ≫ π) F.dual).hom_inv_id
      ((pf e).mapIso (δ π F.dual)).inv_hom_id (δ e ((pf π).obj F.dual)).inv_hom_id ?_
    exact (flfDual_comp _ _).symm.trans
      ((congrArg (fun t => D[t]) ((pc e π).inv_hom_id_app F.dual)).trans (flfDual_id _))
  refine (congrArg₂ (· ≫ ·) (map_comp_four (pf e) _ _ _ _) (Category.comp_id _)).trans ?_
  refine pullbackInclusionChase _ _ _ _ _ _ _ _ _ _ _ _ _ hnat hev hΦ ?_
  exact (congrArg (fun t => D[t]) (Category.id_comp _)).trans (flfDual_comp _ _)

/-- A map `j` from a line `B` into a pullback whose dual is the quotient `Q` followed by
evaluation is the dualized inclusion of `Q`. -/
theorem dualInclusion_of_dual_eq {P Z : Scheme.{0}} (π : P ⟶ Z) (F : FiniteLocallyFreeSheaf Z)
    (A B : FiniteLocallyFreeSheaf P) (dB : B ⟶ A.dual) (j : B ⟶ (pf π).obj F)
    (Q : (pf π).obj F.dual ⟶ A)
    (hj : (δ π F).hom ≫ D[j] = Q ≫ (ev A).hom ≫
      FiniteLocallyFreeSheaf.dualFunctor.map (X := Opposite.op A.dual) (Y := Opposite.op B)
        dB.op) :
    j = dB ≫ D[Q] ≫ (δ π F.dual).inv ≫ (pf π).map (ev F).inv := by
  have hev := FiniteLocallyFreeSheaf.evalIso_naturality j
  have hpe := Stack.pullback_evalIso_pullbackDualIso π F
  have hdB := FiniteLocallyFreeSheaf.evalIso_naturality dB
  have htri := FiniteLocallyFreeSheaf.evalIso_hom_dual_comp_dualFunctor_map A
  have h1 := (flfDual_comp (δ π F).hom D[j]).symm.trans ((congrArg (fun t => D[t]) hj).trans
    (flfDual_comp _ _))
  exact dualEqChase j ((pf π).map (ev F).hom) (δ π F.dual).hom (δ π F.dual).inv
    ((pf π).map (ev F).inv) _ _ _ _ dB _ _ _ _ D[Q] rfl (Category.id_comp _).symm hpe hev
    (h1.trans ((congrArg (· ≫ _) (flfDual_comp _ _)).trans (Category.assoc _ _ _))) hdB
    htri (δ π F.dual).hom_inv_id ((pf π).mapIso (ev F)).hom_inv_id

end HodgeAtoms
