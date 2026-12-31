module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Yoneda

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

/-- Restriction of the comparison morphism attached to a lift. Let `Θ u : c (iM u) ⟶ p₀ u` be
compatible with restriction, let `q : X ⟶ c y` and `q' : X' ⟶ c' y'` be compatible with
restriction, and let `e : iM u ≅ y`. Then the comparison `X' ⟶ p₀' (fA u)` built from `q'` and the
restriction of `e` is the restriction of the comparison built from `q` and `e`. -/
theorem lift_comparison_restrict {E E' K K' : Type*}
    [Category* E] [Category* E'] [Category* K] [Category* K']
    {fE : E ⥤ E'} {fK : K ⥤ K'} {c : E ⥤ K} {c' : E' ⥤ K'}
    (cn : ∀ x, c'.obj (fE.obj x) ⟶ fK.obj (c.obj x))
    (hcn : ∀ {x x' : E} (g : x ⟶ x'), c'.map (fE.map g) ≫ cn x' = cn x ≫ fK.map (c.map g))
    {iu : E} {iu' : E'} {k : K} {k' : K'} (iMn : iu' ≅ fE.obj iu) (p₀n : k' ⟶ fK.obj k)
    (Θ : c.obj iu ⟶ k) (Θ' : c'.obj iu' ⟶ k')
    (hΘ : Θ' ≫ p₀n = c'.map iMn.hom ≫ cn iu ≫ fK.map Θ)
    {X : K} {X' : K'} {y : E} {y' : E'} (q : X ⟶ c.obj y) (q' : X' ⟶ c'.obj y')
    (μ : y' ≅ fE.obj y) (m : X' ⟶ fK.obj X)
    (hq : q' ≫ c'.map μ.hom ≫ cn y = m ≫ fK.map q)
    (e : iu ≅ y) (e' : iu' ≅ y') (he : e'.hom ≫ μ.hom = iMn.hom ≫ fE.map e.hom) :
    (q' ≫ c'.map e'.inv ≫ Θ') ≫ p₀n = m ≫ fK.map (q ≫ c.map e.inv ≫ Θ) := by
  have h1 : e'.inv ≫ iMn.hom = μ.hom ≫ fE.map e.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, he, Category.assoc, ← fE.map_comp, e.hom_inv_id,
      fE.map_id, Category.comp_id]
  calc (q' ≫ c'.map e'.inv ≫ Θ') ≫ p₀n
      = q' ≫ c'.map (e'.inv ≫ iMn.hom) ≫ cn iu ≫ fK.map Θ := by
        simp only [Category.assoc, hΘ, c'.map_comp]
    _ = (q' ≫ c'.map μ.hom ≫ cn y) ≫ fK.map (c.map e.inv) ≫ fK.map Θ := by
        rw [h1, c'.map_comp]
        simp only [Category.assoc]
        rw [reassoc_of% (hcn e.inv)]
    _ = m ≫ fK.map (q ≫ c.map e.inv ≫ Θ) := by
        rw [hq]
        simp only [Category.assoc, fK.map_comp]

/-- Restriction of the comparison `X ⟶ c y` attached to an object `(y, w, ζ : c y ≅ τ w)` of a
2-fibre product over a base with only trivial isomorphisms. -/
theorem fibre_comparison_restrict {E E' K K' D D' : Type*} [Category* E] [Category* E']
    [Category* K] [Category* K'] [Category* D] [Category* D']
    [∀ x y : D', Subsingleton (x ⟶ y)]
    {fE : E ⥤ E'} {fK : K ⥤ K'} {fD : D ⥤ D'} {c : E ⥤ K} {c' : E' ⥤ K'} {τ : D ⥤ K}
    {τ' : D' ⥤ K'} (cn : ∀ x, c'.obj (fE.obj x) ⟶ fK.obj (c.obj x))
    (τn : ∀ x, τ'.obj (fD.obj x) ⟶ fK.obj (τ.obj x))
    (hτn : ∀ {x x' : D} (g : x ⟶ x'), τ'.map (fD.map g) ≫ τn x' = τn x ≫ fK.map (τ.map g))
    {X : K} {X' : K'} {w₀ w : D} {w₀' w' : D'} {y : E} {y' : E'}
    (n : X ≅ τ.obj w₀) (n' : X' ≅ τ'.obj w₀') (g : w₀ ⟶ w) (g' : w₀' ⟶ w')
    (ζ : c.obj y ≅ τ.obj w) (ζ' : c'.obj y' ≅ τ'.obj w')
    (μ : y' ≅ fE.obj y) (ν : w' ⟶ fD.obj w)
    (hμν : c'.map μ.hom ≫ cn y ≫ fK.map ζ.hom = ζ'.hom ≫ τ'.map ν ≫ τn w)
    (m : X' ⟶ fK.obj X) (l : w₀' ⟶ fD.obj w₀)
    (hm : n'.inv ≫ m = τ'.map l ≫ τn w₀ ≫ fK.map n.inv) :
    (n'.hom ≫ τ'.map g' ≫ ζ'.inv) ≫ c'.map μ.hom ≫ cn y =
      m ≫ fK.map (n.hom ≫ τ.map g ≫ ζ.inv) := by
  have hm' : m = n'.hom ≫ τ'.map l ≫ τn w₀ ≫ fK.map n.inv := by rw [← hm, n'.hom_inv_id_assoc]
  have h2 : g' ≫ ν = l ≫ fD.map g := Subsingleton.elim _ _
  have h3 : ζ'.inv ≫ c'.map μ.hom ≫ cn y = τ'.map ν ≫ τn w ≫ fK.map ζ.inv := by
    rw [Iso.inv_comp_eq]
    calc c'.map μ.hom ≫ cn y = (c'.map μ.hom ≫ cn y ≫ fK.map ζ.hom) ≫ fK.map ζ.inv := by
          simp only [Category.assoc, ← fK.map_comp, ζ.hom_inv_id, fK.map_id, Category.comp_id]
      _ = _ := by rw [hμν]; simp only [Category.assoc]
  calc (n'.hom ≫ τ'.map g' ≫ ζ'.inv) ≫ c'.map μ.hom ≫ cn y
      = n'.hom ≫ τ'.map (g' ≫ ν) ≫ τn w ≫ fK.map ζ.inv := by
        simp only [Category.assoc, h3, τ'.map_comp]
    _ = n'.hom ≫ τ'.map l ≫ τn w₀ ≫ fK.map (τ.map g) ≫ fK.map ζ.inv := by
        rw [h2, τ'.map_comp]
        simp only [Category.assoc]
        rw [reassoc_of% (hτn g)]
    _ = m ≫ fK.map (n.hom ≫ τ.map g ≫ ζ.inv) := by
        rw [hm']
        simp only [Category.assoc, fK.map_comp]
        rw [← fK.map_comp_assoc n.inv n.hom, n.inv_hom_id, fK.map_id, Category.id_comp]

/-- The comparison `b (ip u) ≫ ib (p₀ u)` built from two comparisons compatible with restriction is
compatible with restriction. -/
theorem two_step_comparison_restrict {E' B B' K K' : Type*} [Category* E']
    [Category* B] [Category* B'] [Category* K] [Category* K']
    {fB : B ⥤ B'} {fK : K ⥤ K'} {b : B ⥤ K} {b' : B' ⥤ K'} {p' : E' ⥤ B'} {i' : K' ⥤ B'}
    (bn : ∀ x, b'.obj (fB.obj x) ⟶ fK.obj (b.obj x))
    (hbn : ∀ {x x' : B} (g : x ⟶ x'), b'.map (fB.map g) ≫ bn x' = bn x ≫ fK.map (b.map g))
    (ib' : ∀ w, b'.obj (i'.obj w) ⟶ w)
    (hib' : ∀ {w w' : K'} (g : w ⟶ w'), b'.map (i'.map g) ≫ ib' w' = ib' w ≫ g)
    {iu' iu₁ : E'} {pu iw : B} {w : K} {w' : K'} (iMn : iu' ⟶ iu₁)
    (pn : p'.obj iu₁ ⟶ fB.obj pu) (p₀n : w' ⟶ fK.obj w) (iBn : i'.obj (fK.obj w) ⟶ fB.obj iw)
    (ip : pu ⟶ iw) (ip' : p'.obj iu' ⟶ i'.obj w') (ibw : b.obj iw ⟶ w)
    (hip : ip' ≫ i'.map p₀n ≫ iBn = (p'.map iMn ≫ pn) ≫ fB.map ip)
    (hib : ib' (fK.obj w) = b'.map iBn ≫ bn iw ≫ fK.map ibw) :
    (b'.map ip' ≫ ib' w') ≫ p₀n =
      b'.map (p'.map iMn) ≫ (b'.map pn ≫ bn pu) ≫ fK.map (b.map ip ≫ ibw) := by
  calc (b'.map ip' ≫ ib' w') ≫ p₀n
      = b'.map (ip' ≫ i'.map p₀n ≫ iBn) ≫ bn iw ≫ fK.map ibw := by
        rw [Category.assoc, ← hib', hib]
        simp only [b'.map_comp, Category.assoc]
    _ = b'.map (p'.map iMn) ≫ (b'.map pn ≫ bn pu) ≫ fK.map (b.map ip ≫ ibw) := by
        rw [hip]
        simp only [b'.map_comp, Category.assoc, fK.map_comp]
        rw [reassoc_of% (hbn ip)]

/-- The structure isomorphism of an object of a 2-fibre product is compatible with restriction
after applying a further functor. -/
theorem fibre_iso_restrict {E' B B' K K' D' : Type*} [Category* E']
    [Category* B] [Category* B'] [Category* K] [Category* K'] [Category* D']
    {fB : B ⥤ B'} {fK : K ⥤ K'} {b : B ⥤ K} {b' : B' ⥤ K'} {p' : E' ⥤ B'} {t' : D' ⥤ B'}
    (bn : ∀ x, b'.obj (fB.obj x) ⟶ fK.obj (b.obj x))
    (hbn : ∀ {x x' : B} (g : x ⟶ x'), b'.map (fB.map g) ≫ bn x' = bn x ≫ fK.map (b.map g))
    {y' y₁ : E'} {w' w₁ : D'} {py tw : B} (pn : p'.obj y₁ ≅ fB.obj py) (tn : t'.obj w₁ ≅ fB.obj tw)
    (ζ : py ⟶ tw) (ζ' : p'.obj y' ⟶ t'.obj w') (μ : y' ⟶ y₁) (ν : w' ⟶ w₁)
    (h : p'.map μ ≫ pn.hom ≫ fB.map ζ ≫ tn.inv = ζ' ≫ t'.map ν) :
    b'.map (p'.map μ) ≫ (b'.map pn.hom ≫ bn py) ≫ fK.map (b.map ζ) =
      b'.map ζ' ≫ b'.map (t'.map ν) ≫ b'.map tn.hom ≫ bn tw := by
  have h' : p'.map μ ≫ pn.hom ≫ fB.map ζ = (ζ' ≫ t'.map ν) ≫ tn.hom := by
    rw [← h]
    simp only [Category.assoc, tn.inv_hom_id, Category.comp_id]
  simp only [Category.assoc, ← hbn]
  rw [← b'.map_comp_assoc, ← b'.map_comp_assoc, ← b'.map_comp_assoc, ← b'.map_comp_assoc,
    Category.assoc, h']

/-- A family of maps of presheaves over `yoneda T`, natural for the representable tests over `T`,
comes from a map of presheaves over `yoneda T`. -/
theorem exists_over_hom_of_tests {C : Type*} [Category* C] {T : C} (R H : Over (yoneda.obj T))
    (G : (Over.post (X := T) (yoneda : C ⥤ _)).op ⋙ yoneda.obj R ⟶
      (Over.post (X := T) (yoneda : C ⥤ _)).op ⋙ yoneda.obj H) :
    ∃ j : R ⟶ H, ∀ (V : Over T) (x : (Over.post (X := T) (yoneda : C ⥤ _)).obj V ⟶ R),
      x ≫ j = G.app (op V) x := by
  let pt : ∀ (W : Cᵒᵖ) (r : R.left.obj W),
      (Over.post (X := T) (yoneda : C ⥤ _)).obj (Over.mk (R.hom.app W r)) ⟶ R :=
    fun W r => Over.homMk (yonedaEquiv.symm r) (by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (yonedaEquiv_yoneda_map _).symm)
  have key : ∀ (V : Over T) (x : (Over.post (X := T) (yoneda : C ⥤ _)).obj V ⟶ R)
      (W : Cᵒᵖ) (r : R.left.obj W) (φ : Over.mk (R.hom.app W r) ⟶ V)
      (_ : (Over.post (X := T) (yoneda : C ⥤ _)).map φ ≫ x = pt W r),
      (Over.post (X := T) (yoneda : C ⥤ _)).map φ ≫ G.app (op V) x =
        G.app (op (Over.mk (R.hom.app W r))) (pt W r) := by
    intro V x W r φ hφ
    have h := ConcreteCategory.congr_hom (G.naturality φ.op) x
    refine Eq.trans ?_ (h.symm.trans ?_)
    · rfl
    · exact congrArg (G.app (op (Over.mk (R.hom.app W r)))) hφ
  let jApp : ∀ (W : Cᵒᵖ), R.left.obj W → H.left.obj W := fun W r =>
    (G.app (op (Over.mk (R.hom.app W r))) (pt W r)).left.app W (𝟙 W.unop)
  have claim : ∀ (V : Over T) (x : (Over.post (X := T) (yoneda : C ⥤ _)).obj V ⟶ R)
      (W : Cᵒᵖ) (φ : W.unop ⟶ V.left),
      (G.app (op V) x).left.app W φ = jApp W (x.left.app W φ) := by
    intro V x W φ
    have hw : R.hom.app W (x.left.app W φ) = φ ≫ V.hom :=
      congrArg (fun η => η.app W φ) (Over.w x)
    let ψ : Over.mk (R.hom.app W (x.left.app W φ)) ⟶ V := Over.homMk φ hw.symm
    have hψ : (Over.post (X := T) (yoneda : C ⥤ _)).map ψ ≫ x = pt W (x.left.app W φ) := by
      apply Over.OverMorphism.ext
      apply yonedaEquiv.injective
      change yonedaEquiv (yoneda.map φ ≫ x.left) = yonedaEquiv (yonedaEquiv.symm _)
      rw [Equiv.apply_symm_apply, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    have h2 := congrArg (fun m => m.left.app W (𝟙 W.unop)) (key V x W _ ψ hψ)
    refine Eq.trans ?_ h2
    change _ = (G.app (op V) x).left.app W (𝟙 W.unop ≫ φ)
    rw [Category.id_comp]
  let j : R.left ⟶ H.left :=
    { app := fun W => TypeCat.ofHom (jApp W)
      naturality := by
        intro W W' u
        apply ConcreteCategory.hom_ext
        intro r
        change jApp W' (R.left.map u r) = H.left.map u (jApp W r)
        have h := claim (Over.mk (R.hom.app W r)) (pt W r) W' u.unop
        have h1 : (pt W r).left.app W' u.unop = R.left.map u r := rfl
        rw [h1] at h
        refine h.symm.trans ?_
        have h2 := NatTrans.naturality_apply
          (G.app (op (Over.mk (R.hom.app W r))) (pt W r)).left u (𝟙 W.unop)
        refine Eq.trans ?_ h2
        exact congrArg ((G.app (op (Over.mk (R.hom.app W r))) (pt W r)).left.app W')
          (Category.comp_id u.unop).symm }
  have hj : j ≫ H.hom = R.hom := by
    ext W r
    change H.hom.app W (jApp W r) = R.hom.app W r
    have h := congrArg (fun η => η.app W (𝟙 W.unop))
      (Over.w (G.app (op (Over.mk (R.hom.app W r))) (pt W r)))
    exact h.trans (Category.id_comp _)
  refine ⟨Over.homMk j hj, fun V x => ?_⟩
  apply Over.OverMorphism.ext
  ext W φ
  exact (claim V x W φ).symm

end HodgeAtoms.Stack
