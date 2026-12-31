module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Abstract predicate transport along an equality of scheme morphisms: at the
reflexivity identification the pullback congruence is the identity. -/
private theorem pullbackCocyclePredTransport {X Y : Scheme} {E : X.Modules}
    {q : Y ⟶ X}
    (P : ∀ (a : Y ⟶ X),
      ((Scheme.Modules.pullback a).obj E ⟶ (Scheme.Modules.pullback q).obj E) → Prop)
    {a : Y ⟶ X} (ha : a = q)
    (g : (Scheme.Modules.pullback a).obj E ⟶ (Scheme.Modules.pullback q).obj E) :
    P a g → P q ((Scheme.Modules.pullbackCongr ha).inv.app E ≫ g) := by
  intro h
  cases ha
  have hid : (Scheme.Modules.pullbackCongr (rfl : q = q)).inv.app E =
      𝟙 ((Scheme.Modules.pullback q).obj E) := rfl
  rw [hid, CategoryTheory.Category.id_comp]
  exact h

/-- Transporting a three-map pullback equation along an equality of scheme
morphisms: at the reflexivity identification the transport congruence is the
identity, so the transported equation reduces to the original one. -/
theorem pullbackCocycleTransport {X Y T : Scheme} {E : X.Modules}
    {q a' : Y ⟶ X} {m b r : T ⟶ Y}
    (ha' : a' = q)
    (l : (Scheme.Modules.pullback a').obj E ≅ (Scheme.Modules.pullback q).obj E)
    (hma' : m ≫ a' = b ≫ a') (hbq' : b ≫ q = r ≫ a') (hmq' : m ≫ q = r ≫ q)
    (hqma : m ≫ q = b ≫ q) (hqrb : b ≫ q = r ≫ q)
    (h : (Scheme.Modules.pullbackComp m a').inv.app E ≫
        (Scheme.Modules.pullback m).map l.hom ≫
        (Scheme.Modules.pullbackComp m q).hom.app E ≫
        (Scheme.Modules.pullbackCongr hmq').hom.app E =
      (Scheme.Modules.pullbackCongr hma').hom.app E ≫
        (Scheme.Modules.pullbackComp b a').inv.app E ≫
        (Scheme.Modules.pullback b).map l.hom ≫
        (Scheme.Modules.pullbackComp b q).hom.app E ≫
        (Scheme.Modules.pullbackCongr hbq').hom.app E ≫
        (Scheme.Modules.pullbackComp r a').inv.app E ≫
        (Scheme.Modules.pullback r).map l.hom ≫
        (Scheme.Modules.pullbackComp r q).hom.app E) :
    (Scheme.Modules.pullbackComp m q).inv.app E ≫
      (Scheme.Modules.pullback m).map
        ((Scheme.Modules.pullbackCongr ha').inv.app E ≫ l.hom) ≫
      (Scheme.Modules.pullbackComp m q).hom.app E ≫
      (Scheme.Modules.pullbackCongr hmq').hom.app E =
    (Scheme.Modules.pullbackCongr hqma).hom.app E ≫
      (Scheme.Modules.pullbackComp b q).inv.app E ≫
      (Scheme.Modules.pullback b).map
        ((Scheme.Modules.pullbackCongr ha').inv.app E ≫ l.hom) ≫
      (Scheme.Modules.pullbackComp b q).hom.app E ≫
      (Scheme.Modules.pullbackCongr hqrb).hom.app E ≫
      (Scheme.Modules.pullbackComp r q).inv.app E ≫
      (Scheme.Modules.pullback r).map
        ((Scheme.Modules.pullbackCongr ha').inv.app E ≫ l.hom) ≫
      (Scheme.Modules.pullbackComp r q).hom.app E :=
  pullbackCocyclePredTransport
    (fun a' g => ∀ (hma : m ≫ a' = b ≫ a') (hbq : b ≫ q = r ≫ a'),
      (Scheme.Modules.pullbackComp m a').inv.app E ≫
        (Scheme.Modules.pullback m).map g ≫
        (Scheme.Modules.pullbackComp m q).hom.app E ≫
        (Scheme.Modules.pullbackCongr hmq').hom.app E =
      (Scheme.Modules.pullbackCongr hma).hom.app E ≫
        (Scheme.Modules.pullbackComp b a').inv.app E ≫
        (Scheme.Modules.pullback b).map g ≫
        (Scheme.Modules.pullbackComp b q).hom.app E ≫
        (Scheme.Modules.pullbackCongr hbq).hom.app E ≫
        (Scheme.Modules.pullbackComp r a').inv.app E ≫
        (Scheme.Modules.pullback r).map g ≫
        (Scheme.Modules.pullbackComp r q).hom.app E)
    ha' l.hom (fun _ _ => h) hqma hqrb

end HodgeAtoms
