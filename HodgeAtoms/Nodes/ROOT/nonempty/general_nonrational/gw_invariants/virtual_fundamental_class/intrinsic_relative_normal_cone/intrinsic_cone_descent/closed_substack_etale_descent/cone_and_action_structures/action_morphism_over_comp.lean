module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_morphism_over

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "onTest(" φ ", " T ")" => (((φ).hom.as.app ⟨op T⟩).toNatTrans.app)
local notation "res(" Z ", " f ")" => ((Z).toSchPseudofunctor.map (f).op.toLoc).toFunctor
local notation "resNat(" φ ", " f ")" => (((φ).naturality (f).op.toLoc).hom.toNatTrans.app)

variable {S : Scheme.{u}} {X Y V Z Z' W : StackInGroupoids.{u}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {π' : Z'.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {πW : W.toSchPseudofunctor ⟶ V.toSchPseudofunctor}
    {pV : V.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z π p}
    {g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {A' : PointedContractingA1Action Y Z' π' pY}
    {s : V.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {B : PointedContractingA1Action V W πW pV}

/-- Pasting of the three squares which show that composite action comparisons lie over the
composite base map. -/
private theorem paste_over {C D : Type*} [Category C] [Category D] (G : D ⥤ C)
    {x₀ x₁ x₂ x₃ y₂ : C} {d₀ d₁ d₂ d₃ e₁ : D}
    (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂) (c : x₂ ⟶ x₃) (d : x₃ ⟶ G.obj d₂)
    (o₁ : x₁ ⟶ G.obj d₀) (c₁ : G.obj d₀ ⟶ G.obj d₂) (o₂ : x₀ ⟶ y₂) (m : y₂ ⟶ G.obj d₀)
    (e : d₂ ⟶ d₃) (rest : d₁ ⟶ e₁) (n : e₁ ⟶ d₃) (hy : y₂ = G.obj d₁)
    {m₀ : d₁ ⟶ d₀} {c₀ : d₀ ⟶ d₂} (hm : HEq m (G.map m₀)) (hc : c₁ = G.map c₀)
    (hP : b ≫ c ≫ d = o₁ ≫ c₁) (hn : a ≫ o₁ = o₂ ≫ m) (hQ : m₀ ≫ c₀ ≫ e = rest ≫ n) :
    (a ≫ b) ≫ c ≫ d ≫ G.map e = (o₂ ≫ eqToHom hy ≫ G.map rest) ≫ G.map n := by
  subst hy
  cases eq_of_heq hm
  subst hc
  rw [Category.assoc, reassoc_of% hP, reassoc_of% hn, eqToHom_refl, Category.id_comp,
    Category.assoc, ← G.map_comp, ← G.map_comp, ← G.map_comp, hQ]

/-- Pasting of the unit laws of two composable action morphisms. -/
private theorem paste_unit {C D : Type*} [Category C] [Category D] (F : D ⥤ C)
    {x y z : D} {u : C} (a : x ⟶ y) (b : y ⟶ z) {d : x ⟶ z} (c : F.obj z ⟶ u) {e : F.obj x ⟶ u}
    (h1 : a ≫ b = d) (h2 : F.map d ≫ c = e) : F.map a ≫ F.map b ≫ c = e := by
  rw [← F.map_comp_assoc, h1, h2]

/-- Pasting of the zero laws of two composable action morphisms. -/
private theorem paste_zero {C D E E' : Type*} [Category C] [Category D] [Category E]
    [Category E'] (F : D ⥤ C) (Z : E ⥤ D) (G : E ⥤ E') (K : E' ⥤ C)
    {x y x' : D} {e₁ e₂ : E} {v : C} (a : x ⟶ y) (b : y ⟶ Z.obj e₂) (m : x ⟶ x')
    (a' : x' ⟶ Z.obj e₁) (q : e₁ ⟶ e₂) (z : F.obj (Z.obj e₂) ⟶ K.obj (G.obj e₂))
    (z₁ : F.obj (Z.obj e₁) ⟶ K.obj (G.obj e₁)) (n : F.obj x' ⟶ v) {w : E'} (z₀ : v ⟶ K.obj w)
    (o : w ⟶ G.obj e₁) (hQ : a ≫ b = m ≫ a' ≫ Z.map q)
    (hn : F.map (Z.map q) ≫ z = z₁ ≫ K.map (G.map q))
    (hP : F.map a' ≫ z₁ = n ≫ z₀ ≫ K.map o) :
    F.map a ≫ F.map b ≫ z = (F.map m ≫ n) ≫ z₀ ≫ K.map (o ≫ G.map q) := by
  rw [← F.map_comp_assoc, hQ]
  simp only [F.map_comp, K.map_comp, Category.assoc]
  rw [hn, reassoc_of% hP]

/-- Pasting of the associativity laws of two composable action morphisms. -/
private theorem paste_assoc {C D : Type*} [Category C] [Category D] (F : D ⥤ C) (H : D ⥤ D)
    (K : C ⥤ C) {x y₁ y₂ t t' : D} {u y₃ : C} (a : x ⟶ y₁) (n₁ : F.obj y₁ ⟶ u)
    (c : u ⟶ K.obj y₃) (b : x ⟶ y₂) (m : y₂ ⟶ H.obj t) (n₂ : F.obj (H.obj t) ⟶ K.obj (F.obj t))
    (m' : t ⟶ t') (n₃ : F.obj t' ⟶ y₃) (c' : y₁ ⟶ H.obj t')
    (n₄ : F.obj (H.obj t') ⟶ K.obj (F.obj t'))
    (hP : n₁ ≫ c = F.map c' ≫ n₄ ≫ K.map n₃) (hQ : a ≫ c' = b ≫ m ≫ H.map m')
    (hn : F.map (H.map m') ≫ n₄ = n₂ ≫ K.map (F.map m')) :
    (F.map a ≫ n₁) ≫ c = F.map b ≫ (F.map m ≫ n₂) ≫ K.map (F.map m' ≫ n₃) := by
  rw [Category.assoc, hP, ← F.map_comp_assoc, hQ]
  simp only [F.map_comp, K.map_comp, Category.assoc]
  rw [reassoc_of% hn]

/-- Pasting of the restriction laws of two composable action morphisms. -/
private theorem paste_natural {C C' D D' : Type*} [Category C] [Category C'] [Category D]
    [Category D'] (F' : D' ⥤ C') (F : D ⥤ C) (R : C ⥤ C') (R' : D ⥤ D') (H' : D' ⥤ D')
    (K' : C' ⥤ C') {x₀ x₁ t₂ t : D'} {y y' : D} {v : C'} {u : C}
    (pb : x₀ ⟶ x₁) (rQ : x₁ ⟶ R'.obj y) (m : y ⟶ y') (n : F.obj y' ⟶ u)
    (m₂ : x₀ ⟶ H'.obj t₂) (rQw : t₂ ⟶ t) (pa' : H'.obj t ⟶ R'.obj y')
    (rP₁ : F'.obj (R'.obj y) ⟶ R.obj (F.obj y)) (rPA : F'.obj (R'.obj y') ⟶ R.obj (F.obj y'))
    (n₂ : F'.obj (H'.obj t₂) ⟶ K'.obj (F'.obj t₂)) (n₃ : F'.obj (H'.obj t) ⟶ K'.obj (F'.obj t))
    (rPw : F'.obj t ⟶ v) (pa : K'.obj v ⟶ R.obj u)
    (hQ : pb ≫ rQ ≫ R'.map m = m₂ ≫ H'.map rQw ≫ pa')
    (hrP : F'.map (R'.map m) ≫ rPA = rP₁ ≫ R.map (F.map m))
    (hP : F'.map pa' ≫ rPA ≫ R.map n = n₃ ≫ K'.map rPw ≫ pa)
    (hmP : F'.map (H'.map rQw) ≫ n₃ = n₂ ≫ K'.map (F'.map rQw)) :
    F'.map pb ≫ (F'.map rQ ≫ rP₁) ≫ R.map (F.map m ≫ n) =
      (F'.map m₂ ≫ n₂) ≫ K'.map (F'.map rQw ≫ rPw) ≫ pa := by
  simp only [K'.map_comp, R.map_comp, Category.assoc]
  rw [← reassoc_of% hrP, ← F'.map_comp_assoc, ← F'.map_comp_assoc, Category.assoc, hQ]
  simp only [F'.map_comp, Category.assoc]
  rw [hP, reassoc_of% hmP]

/-- Composite of morphisms of actions over composable maps of the bases. -/
@[blueprint "action_morphism_over_comp"]
noncomputable def ActionMorphismOver.comp (P : ActionMorphismOver A g A')
    (Q : ActionMorphismOver A' s B) : ActionMorphismOver A (s ≫ g) B where
  q := Q.q ≫ P.q
  over := α_ Q.q P.q π ≪≫ whiskerLeftIso Q.q P.over ≪≫ (α_ Q.q π' g).symm ≪≫
    whiskerRightIso Q.over g ≪≫ α_ πW s g
  zeroMod := (α_ B.zeroSection Q.q P.q).symm ≪≫ whiskerRightIso Q.zeroMod P.q ≪≫
    α_ s A'.zeroSection P.q ≪≫ whiskerLeftIso s P.zeroMod ≪≫ (α_ s g A.zeroSection).symm
  actMod T r := NatIso.ofComponents
    (fun w => (atTest(P.q, T)).mapIso ((Q.actMod T r).app w) ≪≫
      (P.actMod T r).app (atTest(Q.q, T).obj w))
    (fun {x y} φ => by
      have h1 := (Q.actMod T r).hom.naturality φ
      have h2 := (P.actMod T r).hom.naturality (atTest(Q.q, T).map φ)
      simp only [Functor.comp_map] at h1 h2
      change atTest(P.q, T).map (atTest(Q.q, T).map ((B.m T r).map φ)) ≫
          atTest(P.q, T).map ((Q.actMod T r).hom.app y) ≫
            (P.actMod T r).hom.app (atTest(Q.q, T).obj y) =
        (atTest(P.q, T).map ((Q.actMod T r).hom.app x) ≫
            (P.actMod T r).hom.app (atTest(Q.q, T).obj x)) ≫
          (A.m T r).map (atTest(P.q, T).map (atTest(Q.q, T).map φ))
      rw [← Category.assoc, ← Functor.map_comp, h1, Functor.map_comp, Category.assoc, h2,
        Category.assoc])
  zeroMod_over T y := by
    have hover : onTest(α_ Q.q P.q π ≪≫ whiskerLeftIso Q.q P.over ≪≫ (α_ Q.q π' g).symm ≪≫
          whiskerRightIso Q.over g ≪≫ α_ πW s g, T) (atTest(B.zeroSection, T).obj y) =
        onTest(P.over, T) (atTest(Q.q, T).obj (atTest(B.zeroSection, T).obj y)) ≫
          atTest(g, T).map (onTest(Q.over, T) (atTest(B.zeroSection, T).obj y)) := by
      change 𝟙 _ ≫ onTest(P.over, T) (atTest(Q.q, T).obj (atTest(B.zeroSection, T).obj y)) ≫ 𝟙 _ ≫
        atTest(g, T).map (onTest(Q.over, T) (atTest(B.zeroSection, T).obj y)) ≫ 𝟙 _ = _
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
    have hzero : onTest((α_ B.zeroSection Q.q P.q).symm ≪≫ whiskerRightIso Q.zeroMod P.q ≪≫
          α_ s A'.zeroSection P.q ≪≫ whiskerLeftIso s P.zeroMod ≪≫
            (α_ s g A.zeroSection).symm, T) y =
        atTest(P.q, T).map (onTest(Q.zeroMod, T) y) ≫
          onTest(P.zeroMod, T) (atTest(s, T).obj y) := by
      change 𝟙 _ ≫ atTest(P.q, T).map (onTest(Q.zeroMod, T) y) ≫ 𝟙 _ ≫
        onTest(P.zeroMod, T) (atTest(s, T).obj y) ≫ 𝟙 _ = _
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
    rw [hover, hzero]
    refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    have hP := P.zeroMod_over T (atTest(s, T).obj y)
    have hQ := Q.zeroMod_over T y
    have hn := (P.over.hom.as.app ⟨op T⟩).toNatTrans.naturality (onTest(Q.zeroMod, T) y)
    change atTest(π, T).map (atTest(P.q, T).map (onTest(Q.zeroMod, T) y)) ≫
        onTest(P.over, T) (atTest(A'.zeroSection, T).obj (atTest(s, T).obj y)) =
      onTest(P.over, T) (atTest(Q.q, T).obj (atTest(B.zeroSection, T).obj y)) ≫
        atTest(g, T).map (atTest(π', T).map (onTest(Q.zeroMod, T) y)) at hn
    refine (congrArg _ hP).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) hn).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg _ ?_
    refine (Functor.map_comp _ _ _).symm.trans ?_
    refine (congrArg _ hQ).trans ?_
    exact Functor.map_comp _ _ _
  actMod_over T r w := by
    have hover : ∀ x : W.toSchPseudofunctor.obj ⟨op T⟩,
        onTest(α_ Q.q P.q π ≪≫ whiskerLeftIso Q.q P.over ≪≫ (α_ Q.q π' g).symm ≪≫
          whiskerRightIso Q.over g ≪≫ α_ πW s g, T) x =
        onTest(P.over, T) (atTest(Q.q, T).obj x) ≫ atTest(g, T).map (onTest(Q.over, T) x) := by
      intro x
      change 𝟙 _ ≫ onTest(P.over, T) (atTest(Q.q, T).obj x) ≫ 𝟙 _ ≫
        atTest(g, T).map (onTest(Q.over, T) x) ≫ 𝟙 _ = _
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
    rw [hover, hover]
    change atTest(π, T).map (atTest(P.q, T).map ((Q.actMod T r).hom.app w) ≫
          (P.actMod T r).hom.app (atTest(Q.q, T).obj w)) ≫
        scalarOverAt π p A.action A.action_over T r
          (atTest(P.q, T).obj (atTest(Q.q, T).obj w)) ≫
        onTest(P.over, T) (atTest(Q.q, T).obj w) ≫ atTest(g, T).map (onTest(Q.over, T) w) =
      (onTest(P.over, T) (atTest(Q.q, T).obj ((B.m T r).obj w)) ≫
          atTest(g, T).map (onTest(Q.over, T) ((B.m T r).obj w))) ≫
        atTest(g, T).map (atTest(s, T).map (scalarOverAt πW pV B.action B.action_over T r w))
    have hP := P.actMod_over T r (atTest(Q.q, T).obj w)
    have hQ := Q.actMod_over T r w
    have hn := (P.over.hom.as.app ⟨op T⟩).toNatTrans.naturality ((Q.actMod T r).hom.app w)
    change atTest(π, T).map (atTest(P.q, T).map ((Q.actMod T r).hom.app w)) ≫
        onTest(P.over, T) ((A'.m T r).obj (atTest(Q.q, T).obj w)) =
      onTest(P.over, T) (atTest(Q.q, T).obj ((B.m T r).obj w)) ≫
        atTest(g, T).map (atTest(π', T).map ((Q.actMod T r).hom.app w)) at hn
    refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ?_
    refine (paste_over (atTest(g, T)) _ _ _ _ _ _ _ _ _ _ _ rfl HEq.rfl rfl hP hn hQ).trans ?_
    rw [eqToHom_refl, Category.id_comp]
    rfl
  respectUnit T w := by
    have h1 := Q.respectUnit T w
    have h2 := P.respectUnit T (atTest(Q.q, T).obj w)
    change atTest(P.q, T).map (atTest(Q.q, T).map ((B.unitIso T).hom.app w)) ≫
        atTest(P.q, T).map ((Q.actMod T 1).hom.app w) ≫
          (P.actMod T 1).hom.app (atTest(Q.q, T).obj w) =
      (A.unitIso T).hom.app (atTest(P.q, T).obj (atTest(Q.q, T).obj w))
    exact paste_unit (atTest(P.q, T)) _ _ _ h1 h2
  respectZero T w := by
    have hover : onTest(α_ Q.q P.q π ≪≫ whiskerLeftIso Q.q P.over ≪≫ (α_ Q.q π' g).symm ≪≫
          whiskerRightIso Q.over g ≪≫ α_ πW s g, T) w =
        onTest(P.over, T) (atTest(Q.q, T).obj w) ≫ atTest(g, T).map (onTest(Q.over, T) w) := by
      change 𝟙 _ ≫ onTest(P.over, T) (atTest(Q.q, T).obj w) ≫ 𝟙 _ ≫
        atTest(g, T).map (onTest(Q.over, T) w) ≫ 𝟙 _ = _
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
    have hzero : ∀ y : V.toSchPseudofunctor.obj ⟨op T⟩,
        onTest((α_ B.zeroSection Q.q P.q).symm ≪≫ whiskerRightIso Q.zeroMod P.q ≪≫
          α_ s A'.zeroSection P.q ≪≫ whiskerLeftIso s P.zeroMod ≪≫
            (α_ s g A.zeroSection).symm, T) y =
        atTest(P.q, T).map (onTest(Q.zeroMod, T) y) ≫
          onTest(P.zeroMod, T) (atTest(s, T).obj y) := by
      intro y
      change 𝟙 _ ≫ atTest(P.q, T).map (onTest(Q.zeroMod, T) y) ≫ 𝟙 _ ≫
        onTest(P.zeroMod, T) (atTest(s, T).obj y) ≫ 𝟙 _ = _
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
    rw [hover, hzero]
    change atTest(P.q, T).map (atTest(Q.q, T).map ((B.zeroIso T).hom.app w)) ≫
        atTest(P.q, T).map (onTest(Q.zeroMod, T) (atTest(πW, T).obj w)) ≫
          onTest(P.zeroMod, T) (atTest(s, T).obj (atTest(πW, T).obj w)) =
      (atTest(P.q, T).map ((Q.actMod T 0).hom.app w) ≫
          (P.actMod T 0).hom.app (atTest(Q.q, T).obj w)) ≫
        (A.zeroIso T).hom.app (atTest(P.q, T).obj (atTest(Q.q, T).obj w)) ≫
          atTest(A.zeroSection, T).map (onTest(P.over, T) (atTest(Q.q, T).obj w) ≫
            atTest(g, T).map (onTest(Q.over, T) w))
    have hn := (P.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.naturality (onTest(Q.over, T) w)
    exact paste_zero (atTest(P.q, T)) (atTest(A'.zeroSection, T)) (atTest(g, T))
      (atTest(A.zeroSection, T)) _ _ _ _ _ _ _ _ _ _ (Q.respectZero T w) hn
      (P.respectZero T (atTest(Q.q, T).obj w))
  respectAssoc T r t w := by
    have hn := (P.actMod T r).hom.naturality ((Q.actMod T t).hom.app w)
    change (atTest(P.q, T).map ((Q.actMod T (r * t)).hom.app w) ≫
          (P.actMod T (r * t)).hom.app (atTest(Q.q, T).obj w)) ≫
        (A.assocIso T r t).hom.app (atTest(P.q, T).obj (atTest(Q.q, T).obj w)) =
      atTest(P.q, T).map (atTest(Q.q, T).map ((B.assocIso T r t).hom.app w)) ≫
        (atTest(P.q, T).map ((Q.actMod T r).hom.app ((B.m T t).obj w)) ≫
          (P.actMod T r).hom.app (atTest(Q.q, T).obj ((B.m T t).obj w))) ≫
          (A.m T r).map (atTest(P.q, T).map ((Q.actMod T t).hom.app w) ≫
            (P.actMod T t).hom.app (atTest(Q.q, T).obj w))
    exact paste_assoc (atTest(P.q, T)) (A'.m T r) (A.m T r) _ _ _ _ _ _ _ _ _ _
      (P.respectAssoc T r t (atTest(Q.q, T).obj w)) (Q.respectAssoc T r t w) hn
  actMod_natural {T T'} f r w := by
    have hrP := (P.q.naturality f.op.toLoc).hom.toNatTrans.naturality ((Q.actMod T r).hom.app w)
    have hmP := (P.actMod T' (f.appTop r)).hom.naturality (resNat(Q.q, f) w)
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    exact paste_natural (atTest(P.q, T')) (atTest(P.q, T)) (res(Z, f)) (res(Z', f))
      (A'.m T' (f.appTop r)) (A.m T' (f.appTop r)) _ _ _ _ _ _ _ _ _ _ _ _ _
      (Q.actMod_natural f r w) hrP (P.actMod_natural f r (atTest(Q.q, T).obj w)) hmP

/-- The composite comparison has the composite underlying morphism, and over the base it is the
pasting of the two comparisons. -/
theorem ActionMorphismOver.exists_comp (P : ActionMorphismOver A g A')
    (Q : ActionMorphismOver A' s B) :
    ∃ (R : ActionMorphismOver A (s ≫ g) B) (hq : R.q = Q.q ≫ P.q),
      ∀ (T : Scheme.{u}) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
        onTest(R.over, T) w = eqToHom (by rw [hq]; rfl) ≫
          onTest(P.over, T) (atTest(Q.q, T).obj w) ≫ atTest(g, T).map (onTest(Q.over, T) w) := by
  refine ⟨P.comp Q, rfl, fun T w => ?_⟩
  change 𝟙 _ ≫ onTest(P.over, T) (atTest(Q.q, T).obj w) ≫ 𝟙 _ ≫
    atTest(g, T).map (onTest(Q.over, T) w) ≫ 𝟙 _ = _
  erw [Category.id_comp, Category.id_comp, Category.comp_id, Category.id_comp]

end HodgeAtoms.Cones
