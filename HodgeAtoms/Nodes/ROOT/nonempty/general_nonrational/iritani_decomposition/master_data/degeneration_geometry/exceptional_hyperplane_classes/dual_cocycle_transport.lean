module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.pullback_iso_mk
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import Mathlib.AlgebraicGeometry.Noetherian

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

/-- Abstract cocycle transport for a dual-type linearization: given a family
`dualAt` of pullback-versus-dual comparisons, a `push` law transporting the
dual isomorphism along each morphism, congruence compatibility of `dualAt`,
and the cocycle law for `φ`, the transported isomorphism `dl` satisfies the
cocycle law. -/
@[blueprint "HodgeAtoms.dualCocycleTransport"]
theorem dualCocycleTransport {W0 A1 A2 : Scheme} {D Ld : W0.Modules}
    {a q : A1 ⟶ W0} {m b r : A2 ⟶ A1}
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q)
    (φ : (Scheme.Modules.pullback a).obj Ld ≅ (Scheme.Modules.pullback q).obj Ld)
    (dl : (Scheme.Modules.pullback a).obj D ≅ (Scheme.Modules.pullback q).obj D)
    (dualAt : ∀ {Y : Scheme} (f : Y ⟶ W0),
      (Scheme.Modules.pullback f).obj D ⟶
        (ihom ((Scheme.Modules.pullback f).obj Ld)).obj (𝟙_ Y.Modules))
    (hPush : ∀ {W : Scheme} (f : W ⟶ A1),
      (Scheme.Modules.pullbackComp f a).inv.app D ≫
          (Scheme.Modules.pullback f).map dl.hom ≫
          (Scheme.Modules.pullbackComp f q).hom.app D ≫ dualAt (f ≫ q) =
        dualAt (f ≫ a) ≫
          (MonoidalClosed.pre
            (inv ((Scheme.Modules.pullbackComp f a).inv.app Ld ≫
              (Scheme.Modules.pullback f).map φ.hom ≫
              (Scheme.Modules.pullbackComp f q).hom.app Ld))).app
            (𝟙_ W.Modules))
    (hCongr : ∀ {Y : Scheme} {f g : Y ⟶ W0} (h : f = g),
      (Scheme.Modules.pullbackCongr h).hom.app D ≫ dualAt g =
        dualAt f ≫
          (MonoidalClosed.pre ((Scheme.Modules.pullbackCongr h).inv.app Ld)).app
            (𝟙_ Y.Modules))
    (hIso : ∀ {Y : Scheme} (f : Y ⟶ W0), IsIso (dualAt f))
    (hφ : (Scheme.Modules.pullbackComp m a).inv.app Ld ≫
          (Scheme.Modules.pullback m).map φ.hom ≫
          (Scheme.Modules.pullbackComp m q).hom.app Ld ≫
          (Scheme.Modules.pullbackCongr hmq).hom.app Ld =
        (Scheme.Modules.pullbackCongr hma).hom.app Ld ≫
          (Scheme.Modules.pullbackComp b a).inv.app Ld ≫
          (Scheme.Modules.pullback b).map φ.hom ≫
          (Scheme.Modules.pullbackComp b q).hom.app Ld ≫
          (Scheme.Modules.pullbackCongr hbq).hom.app Ld ≫
          (Scheme.Modules.pullbackComp r a).inv.app Ld ≫
          (Scheme.Modules.pullback r).map φ.hom ≫
          (Scheme.Modules.pullbackComp r q).hom.app Ld) :
    (Scheme.Modules.pullbackComp m a).inv.app D ≫
        (Scheme.Modules.pullback m).map dl.hom ≫
        (Scheme.Modules.pullbackComp m q).hom.app D ≫
        (Scheme.Modules.pullbackCongr hmq).hom.app D =
      (Scheme.Modules.pullbackCongr hma).hom.app D ≫
        (Scheme.Modules.pullbackComp b a).inv.app D ≫
        (Scheme.Modules.pullback b).map dl.hom ≫
        (Scheme.Modules.pullbackComp b q).hom.app D ≫
        (Scheme.Modules.pullbackCongr hbq).hom.app D ≫
        (Scheme.Modules.pullbackComp r a).inv.app D ≫
        (Scheme.Modules.pullback r).map dl.hom ≫
        (Scheme.Modules.pullbackComp r q).hom.app D := by
  haveI : IsIso (dualAt (r ≫ q)) := hIso _
  haveI : IsIso (dualAt (m ≫ a)) := hIso _
  rw [← cancel_mono (dualAt (r ≫ q))]
  simp only [Category.assoc]
  rw [hCongr hmq, reassoc_of% hPush m, hPush r, reassoc_of% hCongr hbq,
    reassoc_of% hPush b, reassoc_of% hCongr hma, cancel_epi (dualAt (m ≫ a))]
  have hC_L : ((Scheme.Modules.pullbackCongr hmq).inv.app Ld ≫
        inv ((Scheme.Modules.pullbackComp m a).inv.app Ld ≫
          (Scheme.Modules.pullback m).map φ.hom ≫
          (Scheme.Modules.pullbackComp m q).hom.app Ld)) =
      inv ((Scheme.Modules.pullbackComp m a).inv.app Ld ≫
        (Scheme.Modules.pullback m).map φ.hom ≫
        (Scheme.Modules.pullbackComp m q).hom.app Ld ≫
        (Scheme.Modules.pullbackCongr hmq).hom.app Ld) := by
    apply IsIso.inv_eq_inv.mp
    simp only [IsIso.inv_inv, IsIso.inv_comp, ← Functor.mapIso_hom,
      ← Functor.mapIso_inv, ← Iso.app_hom, ← Iso.app_inv, IsIso.Iso.inv_hom,
      IsIso.Iso.inv_inv, Category.assoc]
  have hC_R : (((inv ((Scheme.Modules.pullbackComp r a).inv.app Ld ≫
          (Scheme.Modules.pullback r).map φ.hom ≫
          (Scheme.Modules.pullbackComp r q).hom.app Ld) ≫
        (Scheme.Modules.pullbackCongr hbq).inv.app Ld) ≫
        inv ((Scheme.Modules.pullbackComp b a).inv.app Ld ≫
          (Scheme.Modules.pullback b).map φ.hom ≫
          (Scheme.Modules.pullbackComp b q).hom.app Ld)) ≫
        (Scheme.Modules.pullbackCongr hma).inv.app Ld) =
      inv ((Scheme.Modules.pullbackCongr hma).hom.app Ld ≫
        (Scheme.Modules.pullbackComp b a).inv.app Ld ≫
        (Scheme.Modules.pullback b).map φ.hom ≫
        (Scheme.Modules.pullbackComp b q).hom.app Ld ≫
        (Scheme.Modules.pullbackCongr hbq).hom.app Ld ≫
        (Scheme.Modules.pullbackComp r a).inv.app Ld ≫
        (Scheme.Modules.pullback r).map φ.hom ≫
        (Scheme.Modules.pullbackComp r q).hom.app Ld) := by
    apply IsIso.inv_eq_inv.mp
    simp only [IsIso.inv_inv, IsIso.inv_comp, ← Functor.mapIso_hom,
      ← Functor.mapIso_inv, ← Iso.app_hom, ← Iso.app_inv, IsIso.Iso.inv_hom,
      IsIso.Iso.inv_inv, Category.assoc]
  simp only [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
  rw [hC_L, hC_R, IsIso.inv_eq_inv.mpr hφ]

end HodgeAtoms
