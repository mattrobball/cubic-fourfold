module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public noncomputable section

open CategoryTheory Category MonoidalCategory
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

universe u

/-- For presheaves of modules `P`, `Q`, `Z` and a morphism `h : P ⊗ Q ⟶ Z`, applying the
sheafification unit on both factors, then the tensor comparison of the forgetful functor, then
the underlying map of sheafification on `P ⊗ Q ⟶ Z`, agrees with `h` followed by the sheafification
unit at `Z`. -/
theorem sheafificationUnit_tensor_map
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J CommRingCat.{u}}
    (P Q Z : PresheafOfModules.{u} (ringCatSheaf R).obj)
    (h : P ⊗ Q ⟶ Z) :
    (((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app P) ⊗ₘ
      ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app Q)) ≫
      Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R))
        ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj P)
        ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj Q) ≫
      (Functor.LaxMonoidal.μ (PresheafOfModules.sheafification
        (𝟙 (ringCatSheaf R).obj)) P Q ≫
        (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map h).val =
    h ≫ (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app Z := by
  let adj := TauCeti.SheafOfModules.sheafificationForgetAdjunction R
  let η := adj.unit
  let Sh := PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)
  let U := SheafOfModules.forget (ringCatSheaf R)
  let M : SheafOfModules.{u} (ringCatSheaf R) := Sh.obj P
  let N : SheafOfModules.{u} (ringCatSheaf R) := Sh.obj Q
  let p : M ⊗ N ⟶ Sh.obj Z := Functor.LaxMonoidal.μ Sh P Q ≫ Sh.map h
  change (η.app P ⊗ₘ η.app Q) ≫
      Functor.LaxMonoidal.μ U M N ≫ U.map p = h ≫ η.app Z
  let hηP : P ⟶ (Sh.obj P).val := η.app P
  let hηQ : Q ⟶ (Sh.obj Q).val := η.app Q
  have hInvP : (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) (Sh.obj P)).inv =
      Sh.map hηP := by
    have hP : Sh.map hηP ≫
        (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) (Sh.obj P)).hom =
        𝟙 (Sh.obj P) := by
      rw [← TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app]
      simpa only [Functor.id_obj, Functor.comp_obj, SheafOfModules.forget_obj] using
        adj.left_triangle_components P
    calc
      (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) (Sh.obj P)).inv
          = 𝟙 (Sh.obj P) ≫
              (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) (Sh.obj P)).inv :=
            (Category.id_comp _).symm
      _ = (Sh.map hηP ≫
              (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) (Sh.obj P)).hom) ≫
              (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) (Sh.obj P)).inv := by
            rw [hP]
      _ = Sh.map hηP ≫
              ((TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) (Sh.obj P)).hom ≫
                (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) (Sh.obj P)).inv) := by
            rw [Category.assoc]
      _ = Sh.map hηP := by
            rw [Iso.hom_inv_id, Category.comp_id]
  have hInvQ : (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) (Sh.obj Q)).inv =
      Sh.map hηQ := by
    have hQ : Sh.map hηQ ≫
        (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) (Sh.obj Q)).hom =
        𝟙 (Sh.obj Q) := by
      rw [← TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app]
      simpa only [Functor.id_obj, Functor.comp_obj, SheafOfModules.forget_obj] using
        adj.left_triangle_components Q
    calc
      (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) (Sh.obj Q)).inv
          = 𝟙 (Sh.obj Q) ≫
              (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) (Sh.obj Q)).inv :=
            (Category.id_comp _).symm
      _ = (Sh.map hηQ ≫
              (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) (Sh.obj Q)).hom) ≫
              (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) (Sh.obj Q)).inv := by
            rw [hQ]
      _ = Sh.map hηQ ≫
              ((TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) (Sh.obj Q)).hom ≫
                (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) (Sh.obj Q)).inv) := by
            rw [Category.assoc]
      _ = Sh.map hηQ := by
            rw [Iso.hom_inv_id, Category.comp_id]
  have hH1 : Functor.OplaxMonoidal.δ Sh P Q ≫
      (M.tensorUnderlyingIso N).hom = Sh.map (hηP ⊗ₘ hηQ) := by
    rw [SheafOfModules.tensorUnderlyingIso_hom, hInvP, hInvQ]
    dsimp only [M, N]
    rw [Functor.LaxMonoidal.μ_natural (F := Sh) (f := hηP) (g := hηQ)]
    rw [← Category.assoc, Functor.Monoidal.δ_μ Sh P Q]
    exact Category.id_comp _
  have hH1' : Functor.OplaxMonoidal.δ Sh P Q ≫
      (M.tensorUnderlyingIso N).hom = Sh.map (η.app P ⊗ₘ η.app Q) := hH1
  have hCancel : Sh.map (η.app P ⊗ₘ η.app Q) ≫
      (M.tensorUnderlyingIso N).inv = Functor.OplaxMonoidal.δ Sh P Q := by
    rw [← hH1', Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hKey : Sh.map (η.app P ⊗ₘ η.app Q) ≫
      (M.tensorUnderlyingIso N).inv ≫
      (Functor.LaxMonoidal.μ Sh P Q ≫ Sh.map h) = Sh.map h := by
    rw [← Category.assoc, hCancel]
    rw [← Category.assoc, Functor.Monoidal.δ_μ Sh P Q]
    exact Category.id_comp _
  have hForget : Functor.LaxMonoidal.μ U M N ≫ U.map p =
      adj.homEquiv (M.val ⊗ N.val) (Sh.obj Z) ((M.tensorUnderlyingIso N).inv ≫ p) := by
    exact TauCeti.SheafOfModules.forget_μ_comp_map (R := R) (M := M) (N := N)
      (P := Sh.obj Z) p
  have hRhs : h ≫ η.app Z =
      adj.homEquiv (P ⊗ Q) (Sh.obj Z) (Sh.map h) := by
    have hnat := η.naturality h
    simp only [Functor.id_map, Functor.comp_map] at hnat
    rw [hnat]
    rw [← Adjunction.homEquiv_unit adj (P ⊗ Q) (Sh.obj Z) (Sh.map h)]
  rw [hForget, hRhs]
  let αn : P ⊗ Q ⟶ M.val ⊗ N.val := hηP ⊗ₘ hηQ
  have hL : adj.homEquiv (M.val ⊗ N.val) (Sh.obj Z)
      ((M.tensorUnderlyingIso N).inv ≫ p) =
      η.app (M.val ⊗ N.val) ≫ U.map ((M.tensorUnderlyingIso N).inv ≫ p) := by
    exact Adjunction.homEquiv_unit adj _ _ _
  have hR : adj.homEquiv (P ⊗ Q) (Sh.obj Z) (Sh.map h) =
      η.app (P ⊗ Q) ≫ U.map (Sh.map h) := by
    exact Adjunction.homEquiv_unit adj _ _ _
  rw [hL, hR]
  change αn ≫ η.app (M.val ⊗ N.val) ≫
      U.map ((M.tensorUnderlyingIso N).inv ≫ p) =
    η.app (P ⊗ Q) ≫ U.map (Sh.map h)
  have hnatα := η.naturality αn
  simp only [Functor.id_map, Functor.comp_map] at hnatα
  rw [← Category.assoc, hnatα]
  rw [Category.assoc, ← Functor.map_comp]
  have hKey' : Sh.map αn ≫ (M.tensorUnderlyingIso N).inv ≫ p = Sh.map h := by
    dsimp only [αn, hηP, hηQ, p]
    exact hKey
  rw [hKey']

end HodgeAtoms
