module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Equivalence

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  (F : C₁ ⥤ C₂) [F.IsEquivalence]

/-- If an equivalence `F` intertwines endofunctors `M` and `N`, its inverse intertwines `N` and
`M`. -/
def inverseIntertwiner {M : C₁ ⥤ C₁} {N : C₂ ⥤ C₂} (am : M ⋙ F ≅ F ⋙ N) :
    N ⋙ F.inv ≅ F.inv ⋙ M :=
  ((Functor.FullyFaithful.ofFullyFaithful F).whiskeringRight _).preimageIso
    (NatIso.ofComponents
      (fun w => F.asEquivalence.counitIso.app (N.obj w) ≪≫
        N.mapIso (F.asEquivalence.counitIso.app w).symm ≪≫ (am.app (F.inv.obj w)).symm)
      (fun {w w'} g => by
        have n1 : F.map (F.inv.map (N.map g)) ≫ F.asEquivalence.counitIso.hom.app (N.obj w') =
            F.asEquivalence.counitIso.hom.app (N.obj w) ≫ N.map g :=
          F.asEquivalence.counitIso.hom.naturality (N.map g)
        have n2' : g ≫ F.asEquivalence.counitIso.inv.app w' =
            F.asEquivalence.counitIso.inv.app w ≫ F.map (F.inv.map g) :=
          F.asEquivalence.counitIso.inv.naturality g
        have n2 : N.map g ≫ N.map (F.asEquivalence.counitIso.inv.app w') =
            N.map (F.asEquivalence.counitIso.inv.app w) ≫ N.map (F.map (F.inv.map g)) :=
          (N.map_comp _ _).symm.trans ((congrArg N.map n2').trans (N.map_comp _ _))
        have n3 : N.map (F.map (F.inv.map g)) ≫ am.inv.app (F.inv.obj w') =
            am.inv.app (F.inv.obj w) ≫ F.map (M.map (F.inv.map g)) :=
          am.inv.naturality (F.inv.map g)
        change F.map (F.inv.map (N.map g)) ≫
            (F.asEquivalence.counitIso.hom.app (N.obj w') ≫
              N.map (F.asEquivalence.counitIso.inv.app w') ≫ am.inv.app (F.inv.obj w')) =
          (F.asEquivalence.counitIso.hom.app (N.obj w) ≫
            N.map (F.asEquivalence.counitIso.inv.app w) ≫ am.inv.app (F.inv.obj w)) ≫
            F.map (M.map (F.inv.map g))
        rw [reassoc_of% n1, reassoc_of% n2, n3]
        simp only [Category.assoc]))

/-- The defining relation of `inverseIntertwiner` after applying the equivalence. -/
theorem inverseIntertwiner_rel {M : C₁ ⥤ C₁} {N : C₂ ⥤ C₂} (am : M ⋙ F ≅ F ⋙ N) (w : C₂) :
    F.map ((inverseIntertwiner F am).hom.app w) ≫ am.hom.app (F.inv.obj w) ≫
        N.map (F.asEquivalence.counitIso.hom.app w) =
      F.asEquivalence.counitIso.hom.app (N.obj w) := by
  have h : F.map ((inverseIntertwiner F am).hom.app w) =
      F.asEquivalence.counitIso.hom.app (N.obj w) ≫
        N.map (F.asEquivalence.counitIso.inv.app w) ≫ am.inv.app (F.inv.obj w) :=
    NatTrans.congr_app
      (((Functor.FullyFaithful.ofFullyFaithful F).whiskeringRight _).map_preimage _) w
  have h2 : N.map (F.asEquivalence.counitIso.inv.app w) ≫
      N.map (F.asEquivalence.counitIso.hom.app w) = 𝟙 _ :=
    (N.map_comp _ _).symm.trans
      ((congrArg N.map (F.asEquivalence.counitIso.inv_hom_id_app w)).trans (N.map_id _))
  refine (congrArg (· ≫ _) h).trans ?_
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  exact (congrArg (_ ≫ ·) h2).trans (Category.comp_id _)

/-- The inverse intertwiner respects unit comparisons. -/
theorem inverseIntertwiner_unit {M : C₁ ⥤ C₁} {N : C₂ ⥤ C₂} (am : M ⋙ F ≅ F ⋙ N)
    (u₁ : 𝟭 C₁ ≅ M) (u₂ : 𝟭 C₂ ≅ N)
    (h : ∀ y : C₁, F.map (u₁.hom.app y) ≫ am.hom.app y = u₂.hom.app (F.obj y)) (w : C₂) :
    F.inv.map (u₂.hom.app w) ≫ (inverseIntertwiner F am).hom.app w =
      u₁.hom.app (F.inv.obj w) := by
  apply F.map_injective
  apply (cancel_mono (am.hom.app (F.inv.obj w) ≫
    N.map (F.asEquivalence.counitIso.hom.app w))).mp
  have n1 : F.map (F.inv.map (u₂.hom.app w)) ≫ F.asEquivalence.counitIso.hom.app (N.obj w) =
      F.asEquivalence.counitIso.hom.app w ≫ u₂.hom.app w :=
    F.asEquivalence.counitIso.hom.naturality (u₂.hom.app w)
  have n2 : u₂.hom.app (F.obj (F.inv.obj w)) ≫ N.map (F.asEquivalence.counitIso.hom.app w) =
      F.asEquivalence.counitIso.hom.app w ≫ u₂.hom.app w :=
    (u₂.hom.naturality (F.asEquivalence.counitIso.hom.app w)).symm
  rw [F.map_comp, Category.assoc, inverseIntertwiner_rel, n1, reassoc_of% (h (F.inv.obj w)), n2]

/-- The inverse intertwiner respects zero comparisons. -/
theorem inverseIntertwiner_zero {X : Type u₃} [Category.{v₃} X] {M : C₁ ⥤ C₁} {N : C₂ ⥤ C₂}
    (am : M ⋙ F ≅ F ⋙ N) (p₁ : C₁ ⥤ X) (p₂ : C₂ ⥤ X) (A0 : X ⥤ C₁) (B0 : X ⥤ C₂)
    (zi₁ : M ≅ p₁ ⋙ A0) (zi₂ : N ≅ p₂ ⋙ B0) (zm : A0 ⋙ F ≅ B0)
    (ov : F ⋙ p₂ ⟶ p₁) (ovinv : ∀ y : C₁, p₁.obj y ⟶ p₂.obj (F.obj y))
    (hov : ∀ y : C₁, ov.app y ≫ ovinv y = 𝟙 _)
    (h : ∀ y : C₁, F.map (zi₁.hom.app y) ≫ zm.hom.app (p₁.obj y) =
      am.hom.app y ≫ zi₂.hom.app (F.obj y) ≫ B0.map (ov.app y))
    (o : ∀ w : C₂, p₁.obj (F.inv.obj w) ⟶ p₂.obj w)
    (ho : ∀ w : C₂, o w = ovinv (F.inv.obj w) ≫ p₂.map (F.asEquivalence.counitIso.hom.app w))
    (z : ∀ x : X, F.inv.obj (B0.obj x) ⟶ A0.obj x)
    (hz : ∀ x : X, z x = F.inv.map (zm.inv.app x) ≫ F.asEquivalence.unitIso.inv.app (A0.obj x))
    (w : C₂) :
    F.inv.map (zi₂.hom.app w) ≫ z (p₂.obj w) =
      (inverseIntertwiner F am).hom.app w ≫ zi₁.hom.app (F.inv.obj w) ≫ A0.map (o w) := by
  apply F.map_injective
  apply (cancel_mono (zm.hom.app (p₂.obj w))).mp
  have hzz : ∀ x : X, F.map (z x) ≫ zm.hom.app x = F.asEquivalence.counitIso.hom.app (B0.obj x) := by
    intro x
    have h1 : F.map (F.asEquivalence.unitIso.inv.app (A0.obj x)) =
        F.asEquivalence.counitIso.hom.app (F.obj (A0.obj x)) :=
      (F.asEquivalence.counit_app_functor (A0.obj x)).symm
    have h2 : F.map (F.inv.map (zm.inv.app x)) ≫
        F.asEquivalence.counitIso.hom.app (F.obj (A0.obj x)) =
        F.asEquivalence.counitIso.hom.app (B0.obj x) ≫ zm.inv.app x :=
      F.asEquivalence.counitIso.hom.naturality (zm.inv.app x)
    have hzm : zm.inv.app x ≫ zm.hom.app x = 𝟙 _ := zm.inv_hom_id_app x
    rw [hz, F.map_comp, h1, h2, Category.assoc, hzm]
    exact Category.comp_id _
  have hoo : ov.app (F.inv.obj w) ≫ o w = p₂.map (F.asEquivalence.counitIso.hom.app w) := by
    rw [ho, ← Category.assoc, hov]
    exact Category.id_comp _
  have n0 : F.map (F.inv.map (zi₂.hom.app w)) ≫
        F.asEquivalence.counitIso.hom.app (B0.obj (p₂.obj w)) =
      F.asEquivalence.counitIso.hom.app (N.obj w) ≫ zi₂.hom.app w :=
    F.asEquivalence.counitIso.hom.naturality (zi₂.hom.app w)
  have n1 : F.map (A0.map (o w)) ≫ zm.hom.app (p₂.obj w) =
      zm.hom.app (p₁.obj (F.inv.obj w)) ≫ B0.map (o w) :=
    zm.hom.naturality (o w)
  have n2 : B0.map (ov.app (F.inv.obj w)) ≫ B0.map (o w) =
      B0.map (p₂.map (F.asEquivalence.counitIso.hom.app w)) :=
    (B0.map_comp _ _).symm.trans (congrArg B0.map hoo)
  have n3 : zi₂.hom.app (F.obj (F.inv.obj w)) ≫
        B0.map (p₂.map (F.asEquivalence.counitIso.hom.app w)) =
      N.map (F.asEquivalence.counitIso.hom.app w) ≫ zi₂.hom.app w :=
    (zi₂.hom.naturality (F.asEquivalence.counitIso.hom.app w)).symm
  rw [F.map_comp, Category.assoc, hzz, n0, F.map_comp, F.map_comp]
  simp only [Category.assoc]
  rw [n1, reassoc_of% (h (F.inv.obj w)), n2, n3, ← inverseIntertwiner_rel F am w]
  simp only [Category.assoc]

/-- The inverse intertwiner respects multiplication comparisons. -/
theorem inverseIntertwiner_assoc {Ms Mt Mst : C₁ ⥤ C₁} {Ns Nt Nst : C₂ ⥤ C₂}
    (ams : Ms ⋙ F ≅ F ⋙ Ns) (amt : Mt ⋙ F ≅ F ⋙ Nt) (amst : Mst ⋙ F ≅ F ⋙ Nst)
    (as₁ : Mst ≅ Mt ⋙ Ms) (as₂ : Nst ≅ Nt ⋙ Ns)
    (h : ∀ y : C₁, amst.hom.app y ≫ as₂.hom.app (F.obj y) =
      F.map (as₁.hom.app y) ≫ ams.hom.app (Mt.obj y) ≫ Ns.map (amt.hom.app y)) (w : C₂) :
    (inverseIntertwiner F amst).hom.app w ≫ as₁.hom.app (F.inv.obj w) =
      F.inv.map (as₂.hom.app w) ≫ (inverseIntertwiner F ams).hom.app (Nt.obj w) ≫
        Ms.map ((inverseIntertwiner F amt).hom.app w) := by
  apply F.map_injective
  apply (cancel_mono (ams.hom.app (Mt.obj (F.inv.obj w)) ≫
    Ns.map (amt.hom.app (F.inv.obj w)) ≫
    Ns.map (Nt.map (F.asEquivalence.counitIso.hom.app w)))).mp
  have left : F.map ((inverseIntertwiner F amst).hom.app w ≫ as₁.hom.app (F.inv.obj w)) ≫
        (ams.hom.app (Mt.obj (F.inv.obj w)) ≫ Ns.map (amt.hom.app (F.inv.obj w)) ≫
          Ns.map (Nt.map (F.asEquivalence.counitIso.hom.app w))) =
      F.asEquivalence.counitIso.hom.app (Nst.obj w) ≫ as₂.hom.app w := by
    have n : as₂.hom.app (F.obj (F.inv.obj w)) ≫
          Ns.map (Nt.map (F.asEquivalence.counitIso.hom.app w)) =
        Nst.map (F.asEquivalence.counitIso.hom.app w) ≫ as₂.hom.app w :=
      (as₂.hom.naturality (F.asEquivalence.counitIso.hom.app w)).symm
    rw [F.map_comp]
    simp only [Category.assoc]
    rw [← reassoc_of% (h (F.inv.obj w)), n, ← inverseIntertwiner_rel F amst w]
    simp only [Category.assoc]
  have right : F.map (F.inv.map (as₂.hom.app w) ≫
          (inverseIntertwiner F ams).hom.app (Nt.obj w) ≫
            Ms.map ((inverseIntertwiner F amt).hom.app w)) ≫
        (ams.hom.app (Mt.obj (F.inv.obj w)) ≫ Ns.map (amt.hom.app (F.inv.obj w)) ≫
          Ns.map (Nt.map (F.asEquivalence.counitIso.hom.app w))) =
      F.asEquivalence.counitIso.hom.app (Nst.obj w) ≫ as₂.hom.app w := by
    have n1 : F.map (Ms.map ((inverseIntertwiner F amt).hom.app w)) ≫
          ams.hom.app (Mt.obj (F.inv.obj w)) =
        ams.hom.app (F.inv.obj (Nt.obj w)) ≫
          Ns.map (F.map ((inverseIntertwiner F amt).hom.app w)) :=
      ams.hom.naturality ((inverseIntertwiner F amt).hom.app w)
    have n2 : Ns.map (F.map ((inverseIntertwiner F amt).hom.app w)) ≫
          Ns.map (amt.hom.app (F.inv.obj w)) ≫
            Ns.map (Nt.map (F.asEquivalence.counitIso.hom.app w)) =
        Ns.map (F.asEquivalence.counitIso.hom.app (Nt.obj w)) := by
      rw [← Ns.map_comp, ← Ns.map_comp]
      exact congrArg _ (inverseIntertwiner_rel F amt w)
    have n3 : F.map (F.inv.map (as₂.hom.app w)) ≫
          F.asEquivalence.counitIso.hom.app (Ns.obj (Nt.obj w)) =
        F.asEquivalence.counitIso.hom.app (Nst.obj w) ≫ as₂.hom.app w :=
      F.asEquivalence.counitIso.hom.naturality (as₂.hom.app w)
    rw [F.map_comp, F.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% n1, n2, inverseIntertwiner_rel F ams (Nt.obj w), n3]
  exact left.trans right.symm

/-- The inverse intertwiner commutes with restriction to another pair of categories. -/
theorem inverseIntertwiner_restrict {D₁ : Type u₄} [Category.{v₄} D₁]
    {D₂ : Type u₅} [Category.{v₅} D₂] (F' : D₁ ⥤ D₂) [F'.IsEquivalence]
    (r₁ : C₁ ⥤ D₁) (r₂ : C₂ ⥤ D₂) (φf : r₁ ⋙ F' ≅ F ⋙ r₂) (ψf : r₂ ⋙ F'.inv ⟶ F.inv ⋙ r₁)
    {M : C₁ ⥤ C₁} {N : C₂ ⥤ C₂} {M' : D₁ ⥤ D₁} {N' : D₂ ⥤ D₂}
    (am : M ⋙ F ≅ F ⋙ N) (am' : M' ⋙ F' ≅ F' ⋙ N')
    (pA : ∀ y : C₁, M'.obj (r₁.obj y) ⟶ r₁.obj (M.obj y))
    (pB : ∀ x : C₂, N'.obj (r₂.obj x) ⟶ r₂.obj (N.obj x))
    (hpB : ∀ {x x' : C₂} (m : x ⟶ x'),
      pB x ≫ r₂.map (N.map m) = N'.map (r₂.map m) ≫ pB x')
    (hnat : ∀ y : C₁, am'.hom.app (r₁.obj y) ≫ N'.map (φf.hom.app y) ≫ pB (F.obj y) =
      F'.map (pA y) ≫ φf.hom.app (M.obj y) ≫ r₂.map (am.hom.app y))
    (hC : ∀ y : C₂, F'.map (ψf.app y) ≫ φf.hom.app (F.inv.obj y) ≫
        r₂.map (F.asEquivalence.counitIso.hom.app y) =
      F'.asEquivalence.counitIso.hom.app (r₂.obj y))
    (w : C₂) :
    (inverseIntertwiner F' am').hom.app (r₂.obj w) ≫ M'.map (ψf.app w) ≫ pA (F.inv.obj w) =
      F'.inv.map (pB w) ≫ ψf.app (N.obj w) ≫ r₁.map ((inverseIntertwiner F am).hom.app w) := by
  apply F'.map_injective
  apply (cancel_mono (φf.hom.app (M.obj (F.inv.obj w)) ≫
    r₂.map (am.hom.app (F.inv.obj w)) ≫
    r₂.map (N.map (F.asEquivalence.counitIso.hom.app w)))).mp
  have left : F'.map ((inverseIntertwiner F' am').hom.app (r₂.obj w) ≫ M'.map (ψf.app w) ≫
          pA (F.inv.obj w)) ≫
        (φf.hom.app (M.obj (F.inv.obj w)) ≫ r₂.map (am.hom.app (F.inv.obj w)) ≫
          r₂.map (N.map (F.asEquivalence.counitIso.hom.app w))) =
      F'.asEquivalence.counitIso.hom.app (N'.obj (r₂.obj w)) ≫ pB w := by
    have n2 : F'.map (M'.map (ψf.app w)) ≫ am'.hom.app (r₁.obj (F.inv.obj w)) =
        am'.hom.app (F'.inv.obj (r₂.obj w)) ≫ N'.map (F'.map (ψf.app w)) :=
      am'.hom.naturality (ψf.app w)
    have n3 : N'.map (F'.map (ψf.app w)) ≫ N'.map (φf.hom.app (F.inv.obj w)) ≫
          N'.map (r₂.map (F.asEquivalence.counitIso.hom.app w)) =
        N'.map (F'.asEquivalence.counitIso.hom.app (r₂.obj w)) := by
      rw [← N'.map_comp, ← N'.map_comp]
      exact congrArg _ (hC w)
    rw [F'.map_comp, F'.map_comp]
    simp only [Category.assoc]
    rw [← reassoc_of% (hnat (F.inv.obj w)), hpB, reassoc_of% n2, reassoc_of% n3,
      reassoc_of% (inverseIntertwiner_rel F' am' (r₂.obj w))]
    rfl
  have right : F'.map (F'.inv.map (pB w) ≫ ψf.app (N.obj w) ≫
          r₁.map ((inverseIntertwiner F am).hom.app w)) ≫
        (φf.hom.app (M.obj (F.inv.obj w)) ≫ r₂.map (am.hom.app (F.inv.obj w)) ≫
          r₂.map (N.map (F.asEquivalence.counitIso.hom.app w))) =
      F'.asEquivalence.counitIso.hom.app (N'.obj (r₂.obj w)) ≫ pB w := by
    have n4 : F'.map (r₁.map ((inverseIntertwiner F am).hom.app w)) ≫
          φf.hom.app (M.obj (F.inv.obj w)) =
        φf.hom.app (F.inv.obj (N.obj w)) ≫ r₂.map (F.map ((inverseIntertwiner F am).hom.app w)) :=
      φf.hom.naturality ((inverseIntertwiner F am).hom.app w)
    have n5 : r₂.map (F.map ((inverseIntertwiner F am).hom.app w)) ≫
          r₂.map (am.hom.app (F.inv.obj w)) ≫
            r₂.map (N.map (F.asEquivalence.counitIso.hom.app w)) =
        r₂.map (F.asEquivalence.counitIso.hom.app (N.obj w)) := by
      rw [← r₂.map_comp, ← r₂.map_comp]
      exact congrArg _ (inverseIntertwiner_rel F am w)
    have n6 : F'.map (F'.inv.map (pB w)) ≫
          F'.asEquivalence.counitIso.hom.app (r₂.obj (N.obj w)) =
        F'.asEquivalence.counitIso.hom.app (N'.obj (r₂.obj w)) ≫ pB w :=
      F'.asEquivalence.counitIso.hom.naturality (pB w)
    rw [F'.map_comp, F'.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% n4, n5, hC (N.obj w), n6]
  exact left.trans right.symm

end HodgeAtoms
