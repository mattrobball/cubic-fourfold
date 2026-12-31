module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.variable_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.pullback_transports
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open scoped MonObj

namespace HodgeAtoms

section Abstract

/-! The two laws of a linearization survive pullback along a map of sources. They are proved for an
unspecified pullback operation `pb` with its comparison isomorphisms, so that checking them never
unfolds the construction of the pullback of sheaves of modules. -/

variable (pb : ∀ {T P : Scheme}, (T ⟶ P) → (P.Modules ⥤ T.Modules))
  (pc : ∀ {T P Q : Scheme} (f : T ⟶ P) (g : P ⟶ Q), pb g ⋙ pb f ≅ pb (f ≫ g))
  (pid : ∀ X : Scheme, pb (𝟙 X) ≅ 𝟭 X.Modules)
  (pg : ∀ {T P : Scheme} {f g : T ⟶ P}, f = g → (pb f ≅ pb g))
  {X P T : Scheme} {E : X.Modules}

private theorem heq_conj {C : Type*} [Category C] {W X Y Z : C} (h : W = X) (f : X ⟶ Y)
    (h' : Y = Z) : HEq f (eqToHom h ≫ f ≫ eqToHom h') := by
  subst h h'
  simp

/-- The morphism between pullbacks of `E` obtained by pulling `φ` back along `t`. -/
private def pulledHom (x y : P ⟶ X) (φ : (pb x).obj E ⟶ (pb y).obj E)
    (t : T ⟶ P) : (pb (t ≫ x)).obj E ⟶ (pb (t ≫ y)).obj E :=
  (pc t x).inv.app E ≫ (pb t).map φ ≫ (pc t y).hom.app E

/-- The pullback of an isomorphism between pullbacks of `E` along `k`. -/
private def restrictIso (a q : P ⟶ X) (ψ : (pb a).obj E ≅ (pb q).obj E)
    (k : T ⟶ P) : (pb (k ≫ a)).obj E ≅ (pb (k ≫ q)).obj E :=
  (pc k a).symm.app E ≪≫ (pb k).mapIso ψ ≪≫ (pc k q).app E

private theorem restrictIso_hom (a q : P ⟶ X) (ψ : (pb a).obj E ≅ (pb q).obj E)
    (k : T ⟶ P) : (restrictIso pb pc a q ψ k).hom = pulledHom pb pc a q ψ.hom k :=
  rfl

private theorem pulledHom_comp (x y z : P ⟶ X) (φ : (pb x).obj E ⟶ (pb y).obj E)
    (ψ : (pb y).obj E ⟶ (pb z).obj E) (t : T ⟶ P) :
    pulledHom pb pc x z (φ ≫ ψ) t = pulledHom pb pc x y φ t ≫ pulledHom pb pc y z ψ t := by
  simp only [pulledHom, Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]

private theorem pulledHom_eqToHom (x y : P ⟶ X) (h : x = y) (t : T ⟶ P) :
    pulledHom pb pc x y (eqToHom (congrArg (fun f => (pb f).obj E) h)) t =
      eqToHom (congrArg (fun f => (pb (t ≫ f)).obj E) h) := by
  subst h
  simp [pulledHom]

private theorem pulledHom_heq_congr (x y : P ⟶ X) (φ : (pb x).obj E ⟶ (pb y).obj E)
    {t t' : T ⟶ P} (h : t = t') : HEq (pulledHom pb pc x y φ t) (pulledHom pb pc x y φ t') := by
  subst h
  rfl

private theorem restrict_unit
    (hpg : ∀ {T P : Scheme} {f g : T ⟶ P} (h : f = g) (F : P.Modules),
      (pg h).hom.app F = eqToHom (congrArg (fun f => (pb f).obj F) h))
    (hmid : ∀ {Q T P X : Scheme} {E : X.Modules} (x y : P ⟶ X)
      (φ : (pb x).obj E ⟶ (pb y).obj E) (k : Q ⟶ P) (t : T ⟶ Q),
      HEq (pulledHom pb pc (k ≫ x) (k ≫ y) (pulledHom pb pc x y φ k) t)
        (pulledHom pb pc x y φ (t ≫ k)))
    {P' : Scheme} (a q : P ⟶ X)
    (ψ : (pb a).obj E ≅ (pb q).obj E) (k : P' ⟶ P) (u : X ⟶ P) (u' : X ⟶ P')
    {E' : X.Modules} (inn : E' ⟶ (pb (𝟙 X)).obj E) (out : (pb (𝟙 X)).obj E ⟶ E')
    (idm : E' ⟶ E')
    (hu : u' ≫ k = u) (hua : u ≫ a = 𝟙 X) (huq : u ≫ q = 𝟙 X)
    (hua' : u' ≫ (k ≫ a) = 𝟙 X) (huq' : u' ≫ (k ≫ q) = 𝟙 X)
    (h : inn ≫ (pg hua.symm).hom.app E ≫
      (pc u a).inv.app E ≫ (pb u).map ψ.hom ≫ (pc u q).hom.app E ≫
      (pg huq).hom.app E ≫ out = idm) :
    inn ≫ (pg hua'.symm).hom.app E ≫
      (pc u' (k ≫ a)).inv.app E ≫ (pb u').map (restrictIso pb pc a q ψ k).hom ≫
      (pc u' (k ≫ q)).hom.app E ≫ (pg huq').hom.app E ≫ out = idm := by
  have h1 : HEq (pulledHom pb pc (k ≫ a) (k ≫ q) (pulledHom pb pc a q ψ.hom k) u')
      (pulledHom pb pc a q ψ.hom u) :=
    (hmid a q ψ.hom k u').trans (pulledHom_heq_congr pb pc a q ψ.hom hu)
  have h2 : pulledHom pb pc (k ≫ a) (k ≫ q) (pulledHom pb pc a q ψ.hom k) u' =
      eqToHom (congrArg (fun f => (pb f).obj E) (hua'.trans hua.symm)) ≫
        pulledHom pb pc a q ψ.hom u ≫
        eqToHom (congrArg (fun f => (pb f).obj E) (huq.trans huq'.symm)) :=
    eq_of_heq (h1.trans (heq_conj _ _ _))
  have expand (s : X ⟶ P) (hsa : s ≫ a = 𝟙 X) (hsq : s ≫ q = 𝟙 X) :
      (pg hsa.symm).hom.app E ≫ (pc s a).inv.app E ≫ (pb s).map ψ.hom ≫
          (pc s q).hom.app E ≫ (pg hsq).hom.app E ≫ out =
        eqToHom (congrArg (fun f => (pb f).obj E) hsa.symm) ≫
          pulledHom pb pc a q ψ.hom s ≫
          eqToHom (congrArg (fun f => (pb f).obj E) hsq) ≫ out := by
    simp only [pulledHom, hpg, Category.assoc]
  have expand' : (pg hua'.symm).hom.app E ≫
      (pc u' (k ≫ a)).inv.app E ≫ (pb u').map (restrictIso pb pc a q ψ k).hom ≫
        (pc u' (k ≫ q)).hom.app E ≫ (pg huq').hom.app E ≫ out =
      eqToHom (congrArg (fun f => (pb f).obj E) hua'.symm) ≫
        pulledHom pb pc (k ≫ a) (k ≫ q) (pulledHom pb pc a q ψ.hom k) u' ≫
        eqToHom (congrArg (fun f => (pb f).obj E) huq') ≫ out := by
    rw [← restrictIso_hom pb pc a q ψ k]
    simp only [pulledHom, hpg, Category.assoc]
  rw [expand u hua huq] at h
  rw [expand', h2]
  simp only [Category.assoc, eqToHom_trans_assoc]
  exact h

private theorem cocycle_of_heq {C : Type*} [Category C]
    {X1 Y1 Z1 X2 Y2 X3 X1' Y1' Z1' X2' Y2' X3' : C}
    (M : X1 ⟶ Y1) (B : X2 ⟶ Y2) (R : X3 ⟶ Z1)
    (M0 : X1' ⟶ Y1') (B0 : X2' ⟶ Y2') (R0 : X3' ⟶ Z1')
    (hX1 : X1 = X1') (hY1 : Y1 = Y1') (hZ1 : Z1 = Z1') (hX2 : X2 = X2') (hY2 : Y2 = Y2')
    (hX3 : X3 = X3') (hM : HEq M M0) (hB : HEq B B0) (hR : HEq R R0)
    (e1 : Y1 = Z1) (e2 : X1 = X2) (e3 : Y2 = X3) (e1' : Y1' = Z1') (e2' : X1' = X2')
    (e3' : Y2' = X3')
    (h : M0 ≫ eqToHom e1' = eqToHom e2' ≫ B0 ≫ eqToHom e3' ≫ R0) :
    M ≫ eqToHom e1 = eqToHom e2 ≫ B ≫ eqToHom e3 ≫ R := by
  subst hX1 hY1 hZ1 hX2 hY2 hX3
  cases hM
  cases hB
  cases hR
  exact h

private theorem restrict_cocycle
    (hpg : ∀ {T P : Scheme} {f g : T ⟶ P} (h : f = g) (F : P.Modules),
      (pg h).hom.app F = eqToHom (congrArg (fun f => (pb f).obj F) h))
    (hmid : ∀ {Q T P X : Scheme} {E : X.Modules} (x y : P ⟶ X)
      (φ : (pb x).obj E ⟶ (pb y).obj E) (k : Q ⟶ P) (t : T ⟶ Q),
      HEq (pulledHom pb pc (k ≫ x) (k ≫ y) (pulledHom pb pc x y φ k) t)
        (pulledHom pb pc x y φ (t ≫ k)))
    {P' V V' : Scheme} (a q : P ⟶ X)
    (ψ : (pb a).obj E ≅ (pb q).obj E) (k : P' ⟶ P) (k3 : V' ⟶ V)
    (m b r : V ⟶ P) (m' b' r' : V' ⟶ P') (hm : m' ≫ k = k3 ≫ m) (hb : b' ≫ k = k3 ≫ b)
    (hr : r' ≫ k = k3 ≫ r) (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q)
    (hma' : m' ≫ (k ≫ a) = b' ≫ (k ≫ a)) (hbq' : b' ≫ (k ≫ q) = r' ≫ (k ≫ a))
    (hmq' : m' ≫ (k ≫ q) = r' ≫ (k ≫ q))
    (h : (pc m a).inv.app E ≫ (pb m).map ψ.hom ≫ (pc m q).hom.app E ≫ (pg hmq).hom.app E =
      (pg hma).hom.app E ≫ (pc b a).inv.app E ≫ (pb b).map ψ.hom ≫
        (pc b q).hom.app E ≫ (pg hbq).hom.app E ≫
        (pc r a).inv.app E ≫ (pb r).map ψ.hom ≫ (pc r q).hom.app E) :
    (pc m' (k ≫ a)).inv.app E ≫ (pb m').map (restrictIso pb pc a q ψ k).hom ≫
        (pc m' (k ≫ q)).hom.app E ≫ (pg hmq').hom.app E =
      (pg hma').hom.app E ≫ (pc b' (k ≫ a)).inv.app E ≫
        (pb b').map (restrictIso pb pc a q ψ k).hom ≫
        (pc b' (k ≫ q)).hom.app E ≫ (pg hbq').hom.app E ≫
        (pc r' (k ≫ a)).inv.app E ≫ (pb r').map (restrictIso pb pc a q ψ k).hom ≫
        (pc r' (k ≫ q)).hom.app E := by
  have cocycle : pulledHom pb pc a q ψ.hom m ≫
        eqToHom (congrArg (fun f => (pb f).obj E) hmq) =
      eqToHom (congrArg (fun f => (pb f).obj E) hma) ≫ pulledHom pb pc a q ψ.hom b ≫
        eqToHom (congrArg (fun f => (pb f).obj E) hbq) ≫ pulledHom pb pc a q ψ.hom r := by
    simp only [hpg] at h
    simp only [pulledHom, Category.assoc]
    exact h
  have hT := congrArg (fun z => pulledHom pb pc (m ≫ a) (r ≫ q) z k3) cocycle
  rw [pulledHom_comp pb pc (m ≫ a) (m ≫ q) (r ≫ q),
    pulledHom_comp pb pc (m ≫ a) (b ≫ a) (r ≫ q),
    pulledHom_comp pb pc (b ≫ a) (b ≫ q) (r ≫ q),
    pulledHom_comp pb pc (b ≫ q) (r ≫ a) (r ≫ q),
    pulledHom_eqToHom pb pc (m ≫ q) (r ≫ q) hmq,
    pulledHom_eqToHom pb pc (m ≫ a) (b ≫ a) hma,
    pulledHom_eqToHom pb pc (b ≫ q) (r ≫ a) hbq] at hT
  have obj {f g : V' ⟶ X} (h : f = g) : (pb f).obj E = (pb g).obj E :=
    congrArg (fun f => (pb f).obj E) h
  have ea (s' : V' ⟶ P') (s : V ⟶ P) (hs : s' ≫ k = k3 ≫ s) : s' ≫ (k ≫ a) = k3 ≫ (s ≫ a) := by
    rw [← Category.assoc, hs, Category.assoc]
  have eq (s' : V' ⟶ P') (s : V ⟶ P) (hs : s' ≫ k = k3 ≫ s) : s' ≫ (k ≫ q) = k3 ≫ (s ≫ q) := by
    rw [← Category.assoc, hs, Category.assoc]
  have key (s' : V' ⟶ P') (s : V ⟶ P) (hs : s' ≫ k = k3 ≫ s) :
      HEq (pulledHom pb pc (k ≫ a) (k ≫ q) (pulledHom pb pc a q ψ.hom k) s')
        (pulledHom pb pc (s ≫ a) (s ≫ q) (pulledHom pb pc a q ψ.hom s) k3) :=
    (hmid a q ψ.hom k s').trans
      ((pulledHom_heq_congr pb pc a q ψ.hom hs).trans (hmid a q ψ.hom s k3).symm)
  have res : pulledHom pb pc (k ≫ a) (k ≫ q) (pulledHom pb pc a q ψ.hom k) m' ≫
        eqToHom (obj hmq') =
      eqToHom (obj hma') ≫
        pulledHom pb pc (k ≫ a) (k ≫ q) (pulledHom pb pc a q ψ.hom k) b' ≫
        eqToHom (obj hbq') ≫
        pulledHom pb pc (k ≫ a) (k ≫ q) (pulledHom pb pc a q ψ.hom k) r' :=
    cocycle_of_heq _ _ _ _ _ _
      (obj (ea m' m hm)) (obj (eq m' m hm)) (obj (eq r' r hr))
      (obj (ea b' b hb)) (obj (eq b' b hb)) (obj (ea r' r hr))
      (key m' m hm) (key b' b hb) (key r' r hr)
      (obj hmq') (obj hma') (obj hbq') _ _ _ hT
  rw [restrictIso_hom]
  simp only [hpg]
  simp only [pulledHom, Category.assoc] at res ⊢
  exact res

end Abstract

private theorem pullback_congr_app {T P : Scheme} {f g : T ⟶ P} (h : f = g) (F : P.Modules) :
    (pullbackCongr h).hom.app F = eqToHom (congrArg (fun f => (pullback f).obj F) h) := by
  simp only [pullbackCongr, eqToIso.hom, eqToHom_app]

private theorem pulledHom_pulledHom {Q T P X : Scheme} {E : X.Modules} (x y : P ⟶ X)
    (φ : (pullback x).obj E ⟶ (pullback y).obj E) (k : Q ⟶ P) (t : T ⟶ Q) :
    HEq (pulledHom @pullback @pullbackComp (k ≫ x) (k ≫ y)
        (pulledHom @pullback @pullbackComp x y φ k) t)
      (pulledHom @pullback @pullbackComp x y φ (t ≫ k)) := by
  have h : pulledHom @pullback @pullbackComp x y φ (t ≫ k) =
      eqToHom (congrArg (fun f => (pullback f).obj E) (Category.assoc t k x)) ≫
        pulledHom @pullback @pullbackComp (k ≫ x) (k ≫ y)
          (pulledHom @pullback @pullbackComp x y φ k) t ≫
        eqToHom (congrArg (fun f => (pullback f).obj E) (Category.assoc t k y).symm) :=
    pullbackMidRebracket t k x y E φ
  generalize pulledHom @pullback @pullbackComp (k ≫ x) (k ≫ y)
    (pulledHom @pullback @pullbackComp x y φ k) t = G at h ⊢
  generalize pulledHom @pullback @pullbackComp x y φ (t ≫ k) = F at h ⊢
  subst h
  exact heq_conj _ _ _

private theorem forget_map_triangle {S : Scheme} {A B C : Over S} (x : A ⟶ B) (y : B ⟶ C)
    (z : A ⟶ C) (h : x ≫ y = z) :
    (Over.forget S).map x ≫ (Over.forget S).map y = (Over.forget S).map z :=
  congrArg (Over.forget S).map h

private theorem forget_map_square {S : Scheme} {A B B' C : Over S} (x : A ⟶ B) (y : B ⟶ C)
    (w : A ⟶ B') (z : B' ⟶ C) (h : x ≫ y = w ≫ z) :
    (Over.forget S).map x ≫ (Over.forget S).map y =
      (Over.forget S).map w ≫ (Over.forget S).map z :=
  congrArg (Over.forget S).map h

/-- A coherent linearization restricts along a morphism of group schemes: the restricted
isomorphism is the pullback of the given one along the morphism of products. -/
@[blueprint "HodgeAtoms.CoherentLinearizationGeneral.exists_restrictGroup"]
theorem CoherentLinearizationGeneral.exists_restrictGroup
    {S : Scheme} {G H : Over S} [GrpObj G] [GrpObj H] (f : H ⟶ G) [IsMonHom f]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)] {E : X.Modules}
    (lin : CoherentLinearizationGeneral (G := G) p E) :
    letI : ModObj H (Over.mk p) := Mod.scalarRestriction f (Over.mk p)
    let k := (Over.forget S).map (f ▷ Over.mk p)
    let a := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))
    let q := (Over.forget S).map (snd G (Over.mk p))
    ∃ lin' : CoherentLinearizationGeneral (G := H) p E,
      ∀ C : (∀ a q : (Over.forget S).obj (H ⊗ Over.mk p) ⟶
          (Over.forget S).obj (Over.mk p),
        ((pullback a).obj E ≅ (pullback q).obj E) → Prop),
        C (k ≫ a) (k ≫ q) ((pullbackComp k a).symm.app E ≪≫
          (pullback k).mapIso lin.pullbackIso ≪≫ (pullbackComp k q).app E) →
        C ((Over.forget S).map (ModObj.smul (M := H) (X := Over.mk p)))
          ((Over.forget S).map (snd H (Over.mk p))) lin'.pullbackIso := by
  let : ModObj H (Over.mk p) := Mod.scalarRestriction f (Over.mk p)
  intro k a q
  have hsmul : ModObj.smul (M := H) (X := Over.mk p) =
      (f ▷ Over.mk p) ≫ ModObj.smul (M := G) (X := Over.mk p) := rfl
  obtain ⟨kv, hk⟩ : ∃ t : (Over.forget S).obj (H ⊗ Over.mk p) ⟶
      (Over.forget S).obj (G ⊗ Over.mk p), t = k := ⟨_, rfl⟩
  obtain ⟨aG, haG⟩ : ∃ t : (Over.forget S).obj (G ⊗ Over.mk p) ⟶
      (Over.forget S).obj (Over.mk p), t = a := ⟨_, rfl⟩
  obtain ⟨qG, hqG⟩ : ∃ t : (Over.forget S).obj (G ⊗ Over.mk p) ⟶
      (Over.forget S).obj (Over.mk p), t = q := ⟨_, rfl⟩
  obtain ⟨k3, hk3⟩ : ∃ t : (Over.forget S).obj ((H ⊗ H) ⊗ Over.mk p) ⟶
      (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk p),
      t = (Over.forget S).map ((f ⊗ₘ f) ▷ Over.mk p) := ⟨_, rfl⟩
  obtain ⟨uG, huG⟩ : ∃ t : (Over.forget S).obj (Over.mk p) ⟶ (Over.forget S).obj (G ⊗ Over.mk p),
      t = (Over.forget S).map ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ (Over.mk p))) := ⟨_, rfl⟩
  obtain ⟨mG, hmG⟩ : ∃ t : (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk p) ⟶
      (Over.forget S).obj (G ⊗ Over.mk p),
      t = (Over.forget S).map (μ[G] ▷ (Over.mk p)) := ⟨_, rfl⟩
  obtain ⟨bG, hbG⟩ : ∃ t : (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk p) ⟶
      (Over.forget S).obj (G ⊗ Over.mk p),
      t = (Over.forget S).map ((α_ G G (Over.mk p)).hom ≫
        (G ◁ ModObj.smul (M := G) (X := Over.mk p))) := ⟨_, rfl⟩
  obtain ⟨rG, hrG⟩ : ∃ t : (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk p) ⟶
      (Over.forget S).obj (G ⊗ Over.mk p),
      t = (Over.forget S).map ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p))) := ⟨_, rfl⟩
  obtain ⟨uH, huH⟩ : ∃ t : (Over.forget S).obj (Over.mk p) ⟶ (Over.forget S).obj (H ⊗ Over.mk p),
      t = (Over.forget S).map ((λ_ (Over.mk p)).inv ≫ (η[H] ▷ (Over.mk p))) := ⟨_, rfl⟩
  obtain ⟨mH, hmH⟩ : ∃ t : (Over.forget S).obj ((H ⊗ H) ⊗ Over.mk p) ⟶
      (Over.forget S).obj (H ⊗ Over.mk p),
      t = (Over.forget S).map (μ[H] ▷ (Over.mk p)) := ⟨_, rfl⟩
  obtain ⟨bH, hbH⟩ : ∃ t : (Over.forget S).obj ((H ⊗ H) ⊗ Over.mk p) ⟶
      (Over.forget S).obj (H ⊗ Over.mk p),
      t = (Over.forget S).map ((α_ H H (Over.mk p)).hom ≫
        (H ◁ ModObj.smul (M := H) (X := Over.mk p))) := ⟨_, rfl⟩
  obtain ⟨rH, hrH⟩ : ∃ t : (Over.forget S).obj ((H ⊗ H) ⊗ Over.mk p) ⟶
      (Over.forget S).obj (H ⊗ Over.mk p),
      t = (Over.forget S).map ((α_ H H (Over.mk p)).hom ≫ snd H (H ⊗ (Over.mk p))) := ⟨_, rfl⟩
  have hk' : kv = (Over.forget S).map (f ▷ Over.mk p) := hk
  have haG' : aG = (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) := haG
  have hqG' : qG = (Over.forget S).map (snd G (Over.mk p)) := hqG
  have hq : kv ≫ qG = (Over.forget S).map (snd H (Over.mk p)) := by
    rw [hk', hqG']
    exact forget_map_triangle _ _ _ (whiskerRight_snd f (Over.mk p))
  have ha : kv ≫ aG = (Over.forget S).map (ModObj.smul (M := H) (X := Over.mk p)) := by
    rw [hk', haG']
    exact forget_map_triangle _ _ _ hsmul.symm
  have hu : uH ≫ kv = uG := by
    rw [huH, hk', huG]
    refine forget_map_triangle _ _ _ ?_
    rw [Category.assoc, ← comp_whiskerRight, IsMonHom.one_hom]
  have hm : mH ≫ kv = k3 ≫ mG := by
    rw [hmH, hk', hk3, hmG]
    refine forget_map_square _ _ _ _ ?_
    rw [← comp_whiskerRight, ← comp_whiskerRight, IsMonHom.mul_hom]
  have hb : bH ≫ kv = k3 ≫ bG := by
    rw [hbH, hk', hk3, hbG]
    refine forget_map_square _ _ _ _ ?_
    rw [hsmul]
    simp only [tensorHom_def, comp_whiskerRight, Category.assoc,
      MonoidalCategory.whiskerLeft_comp]
    conv_rhs =>
      rw [associator_naturality_middle_assoc, associator_naturality_left_assoc]
    conv_lhs => rw [whisker_exchange, whisker_exchange_assoc]
  have hr : rH ≫ kv = k3 ≫ rG := by
    rw [hrH, hk', hk3, hrG]
    refine forget_map_square _ _ _ _ ?_
    simp only [tensorHom_def, comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc, associator_naturality_left_assoc,
      whiskerLeft_snd, whiskerRight_snd_assoc]
  have huaG : uG ≫ aG = 𝟙 X := by
    rw [huG, haG']
    change ((((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) ≫
      ModObj.smul (M := G) (X := Over.mk p)).left) = 𝟙 X
    rw [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]
    rfl
  have huqG : uG ≫ qG = 𝟙 X := by
    rw [huG, hqG']
    change ((((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) ≫ snd G (Over.mk p)).left) = 𝟙 X
    rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
    rfl
  have hmaG : mG ≫ aG = bG ≫ aG := by
    rw [hmG, haG', hbG]
    refine forget_map_square _ _ _ _ ?_
    rw [ModObj.mul_smul_self, Category.assoc]
  have hbqG : bG ≫ qG = rG ≫ aG := by
    rw [hbG, hqG', hrG, haG']
    refine forget_map_square _ _ _ _ ?_
    simp only [Category.assoc, whiskerLeft_snd]
  have hmqG : mG ≫ qG = rG ≫ qG := by
    rw [hmG, hqG', hrG]
    refine forget_map_square _ _ _ _ ?_
    simp only [Category.assoc, whiskerRight_snd, associator_hom_snd_snd]
  have hua : uH ≫ (kv ≫ aG) = 𝟙 X := by rw [← Category.assoc, hu, huaG]
  have huq : uH ≫ (kv ≫ qG) = 𝟙 X := by rw [← Category.assoc, hu, huqG]
  have hma : mH ≫ (kv ≫ aG) = bH ≫ (kv ≫ aG) := by
    rw [← Category.assoc, ← Category.assoc, hm, hb, Category.assoc, Category.assoc, hmaG]
  have hbq : bH ≫ (kv ≫ qG) = rH ≫ (kv ≫ aG) := by
    rw [← Category.assoc, ← Category.assoc, hb, hr, Category.assoc, Category.assoc, hbqG]
  have hmq : mH ≫ (kv ≫ qG) = rH ≫ (kv ≫ qG) := by
    rw [← Category.assoc, ← Category.assoc, hm, hr, Category.assoc, Category.assoc, hmqG]
  obtain ⟨ψ, hψ, unitG, cocG⟩ := CoherentLinearizationGeneral.laws_of_eq p
    (a := aG) (q := qG) (u := uG) (m := mG) (b := bG) (r := rG)
    haG' hqG' huG hmG hbG hrG huaG huqG hmaG hbqG hmqG lin
  have unitH := restrict_unit @pullback @pullbackComp @pullbackCongr
    @pullback_congr_app @pulledHom_pulledHom (X := (Over.forget S).obj (Over.mk p)) (E := E)
    aG qG ψ kv uG uH ((pullbackId X).inv.app E) ((pullbackId X).hom.app E) (𝟙 E) hu huaG huqG hua huq unitG
  have cocH := restrict_cocycle @pullback @pullbackComp @pullbackCongr
    @pullback_congr_app @pulledHom_pulledHom (X := (Over.forget S).obj (Over.mk p)) (E := E)
    aG qG ψ kv k3 mG bG rG mH bH rH hm hb hr hmaG hbqG hmqG hma hbq hmq cocG
  obtain ⟨lin', hlin'⟩ := CoherentLinearizationGeneral.exists_of_laws (G := H) p
    (a := kv ≫ aG) (q := kv ≫ qG) (u := uH) (m := mH) (b := bH) (r := rH)
    ha hq huH hmH hbH hrH hua huq hma hbq hmq lin.isCoherent
    (restrictIso @pullback @pullbackComp aG qG ψ kv) unitH cocH
  refine ⟨lin', fun C hC => hlin' C ?_⟩
  have hψC := hψ (fun a₀ q₀ φ₀ => C (kv ≫ a₀) (kv ≫ q₀)
    (restrictIso @pullback @pullbackComp a₀ q₀ φ₀ kv))
  refine hψC ?_
  subst hk
  exact hC

end HodgeAtoms
