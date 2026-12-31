module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.symmetric_power_is_coherent
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Pullback.Coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.pullback_iso_mk


public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
  TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

/-- Pasting step for the cocycle condition: pushing the symmetric-power
comparison for `r ≫ q` left past the three pulled-back linearization maps
(using `hPushStep`) and past the three pullback congruences (using
`hCongr`) reduces both sides, after composing with that comparison, to
the symmetric square of the cocycle identity for `E` (hypothesis
`hCocE`); cancelling the comparison gives the cocycle identity for the
symmetric square of `E`. -/
private theorem sym2CocycleAux
    {X GX WW : Scheme} {a q : GX ⟶ X} {m b r : WW ⟶ GX}
    (E : X.Modules)
    {Liso : (Scheme.Modules.pullback a).obj E ≅ (Scheme.Modules.pullback q).obj E}
    {hma : m ≫ a = b ≫ a} {hbq : b ≫ q = r ≫ a} {hmq : m ≫ q = r ≫ q} :
    let sym2 : ∀ (Y : Scheme), Y.Modules ⥤ Y.Modules :=
      fun Y ↦ _root_.SheafOfModules.symmetricPower Y.sheaf 2
    ∀ (hCocE :
      (sym2 WW).map
        ((Scheme.Modules.pullbackComp m a).inv.app E ≫
          (Scheme.Modules.pullback m).map Liso.hom ≫
          (Scheme.Modules.pullbackComp m q).hom.app E ≫
          (Scheme.Modules.pullbackCongr hmq).hom.app E) =
      (sym2 WW).map
        ((Scheme.Modules.pullbackCongr hma).hom.app E ≫
          (Scheme.Modules.pullbackComp b a).inv.app E ≫
          (Scheme.Modules.pullback b).map Liso.hom ≫
          (Scheme.Modules.pullbackComp b q).hom.app E ≫
          (Scheme.Modules.pullbackCongr hbq).hom.app E ≫
          (Scheme.Modules.pullbackComp r a).inv.app E ≫
          (Scheme.Modules.pullback r).map Liso.hom ≫
          (Scheme.Modules.pullbackComp r q).hom.app E))
    (ca : (Scheme.Modules.pullback a).obj
        ((sym2 X).obj E) ≅
      (sym2 GX).obj
        ((Scheme.Modules.pullback a).obj E))
    (cq : (Scheme.Modules.pullback q).obj
        ((sym2 X).obj E) ≅
      (sym2 GX).obj
        ((Scheme.Modules.pullback q).obj E))
    (hCongr : ∀ {Y Z : Scheme} {f g : Y ⟶ Z} (h : f = g) (M : Z.Modules),
      (Scheme.Modules.pullbackCongr h).hom.app
          ((sym2 Z).obj M) ≫
        ((Scheme.Modules.pullbackSymmetricPowerComparison g 2).app M :
          (Scheme.Modules.pullback g).obj
              ((sym2 Z).obj M) ⟶
            (sym2 Y).obj
              ((Scheme.Modules.pullback g).obj M)) =
      ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app M :
          (Scheme.Modules.pullback f).obj
              ((sym2 Z).obj M) ⟶
            (sym2 Y).obj
              ((Scheme.Modules.pullback f).obj M)) ≫
        (sym2 Y).map
          ((Scheme.Modules.pullbackCongr h).hom.app M))
    (hPushStep : ∀ {W : Scheme} (f : W ⟶ GX),
      (Scheme.Modules.pullbackComp f a).inv.app
          ((sym2 X).obj E) ≫
        (Scheme.Modules.pullback f).map
          (ca.hom ≫ (sym2 GX).map Liso.hom ≫
            cq.inv) ≫
        (Scheme.Modules.pullbackComp f q).hom.app
          ((sym2 X).obj E) ≫
        ((Scheme.Modules.pullbackSymmetricPowerComparison (f ≫ q) 2).app E :
          (Scheme.Modules.pullback (f ≫ q)).obj
              ((sym2 X).obj E) ⟶
            (sym2 W).obj
              ((Scheme.Modules.pullback (f ≫ q)).obj E)) =
      ((Scheme.Modules.pullbackSymmetricPowerComparison (f ≫ a) 2).app E :
          (Scheme.Modules.pullback (f ≫ a)).obj
              ((sym2 X).obj E) ⟶
            (sym2 W).obj
              ((Scheme.Modules.pullback (f ≫ a)).obj E)) ≫
        (sym2 W).map
          ((Scheme.Modules.pullbackComp f a).inv.app E ≫
            (Scheme.Modules.pullback f).map Liso.hom ≫
            (Scheme.Modules.pullbackComp f q).hom.app E))
    ,
    (Scheme.Modules.pullbackComp m a).inv.app
        ((sym2 X).obj E) ≫
      (Scheme.Modules.pullback m).map
        ((ca ≪≫ (sym2 GX).mapIso Liso ≪≫ cq.symm).hom) ≫
      (Scheme.Modules.pullbackComp m q).hom.app
        ((sym2 X).obj E) ≫
      (Scheme.Modules.pullbackCongr hmq).hom.app
        ((sym2 X).obj E) =
    (Scheme.Modules.pullbackCongr hma).hom.app
        ((sym2 X).obj E) ≫
      (Scheme.Modules.pullbackComp b a).inv.app
        ((sym2 X).obj E) ≫
      (Scheme.Modules.pullback b).map
        ((ca ≪≫ (sym2 GX).mapIso Liso ≪≫ cq.symm).hom) ≫
      (Scheme.Modules.pullbackComp b q).hom.app
        ((sym2 X).obj E) ≫
      (Scheme.Modules.pullbackCongr hbq).hom.app
        ((sym2 X).obj E) ≫
      (Scheme.Modules.pullbackComp r a).inv.app
        ((sym2 X).obj E) ≫
      (Scheme.Modules.pullback r).map
        ((ca ≪≫ (sym2 GX).mapIso Liso ≪≫ cq.symm).hom) ≫
      (Scheme.Modules.pullbackComp r q).hom.app
        ((sym2 X).obj E) := by
  intro sym2 hCocE ca cq hCongr hPushStep
  have hL :
      (Scheme.Modules.pullbackComp m a).inv.app
          ((sym2 X).obj E) ≫
        (Scheme.Modules.pullback m).map
          (ca.hom ≫ (sym2 GX).map Liso.hom ≫
            cq.inv) ≫
        (Scheme.Modules.pullbackComp m q).hom.app
          ((sym2 X).obj E) ≫
        (Scheme.Modules.pullbackCongr hmq).hom.app
          ((sym2 X).obj E) ≫
        ((Scheme.Modules.pullbackSymmetricPowerComparison (r ≫ q) 2).app E :
          (Scheme.Modules.pullback (r ≫ q)).obj
              ((sym2 X).obj E) ⟶
            (sym2 WW).obj
              ((Scheme.Modules.pullback (r ≫ q)).obj E)) =
      ((Scheme.Modules.pullbackSymmetricPowerComparison (m ≫ a) 2).app E :
          (Scheme.Modules.pullback (m ≫ a)).obj
              ((sym2 X).obj E) ⟶
            (sym2 WW).obj
              ((Scheme.Modules.pullback (m ≫ a)).obj E)) ≫
        (sym2 WW).map
          ((Scheme.Modules.pullbackComp m a).inv.app E ≫
            (Scheme.Modules.pullback m).map Liso.hom ≫
            (Scheme.Modules.pullbackComp m q).hom.app E ≫
            (Scheme.Modules.pullbackCongr hmq).hom.app E) := by
    rw [hCongr hmq E, reassoc_of% hPushStep m]
    simp only [← CategoryTheory.Functor.map_comp, Category.assoc]
  have hR :
      (Scheme.Modules.pullbackCongr hma).hom.app
          ((sym2 X).obj E) ≫
        (Scheme.Modules.pullbackComp b a).inv.app
          ((sym2 X).obj E) ≫
        (Scheme.Modules.pullback b).map
          (ca.hom ≫ (sym2 GX).map Liso.hom ≫
            cq.inv) ≫
        (Scheme.Modules.pullbackComp b q).hom.app
          ((sym2 X).obj E) ≫
        (Scheme.Modules.pullbackCongr hbq).hom.app
          ((sym2 X).obj E) ≫
        (Scheme.Modules.pullbackComp r a).inv.app
          ((sym2 X).obj E) ≫
        (Scheme.Modules.pullback r).map
          (ca.hom ≫ (sym2 GX).map Liso.hom ≫
            cq.inv) ≫
        (Scheme.Modules.pullbackComp r q).hom.app
          ((sym2 X).obj E) ≫
        ((Scheme.Modules.pullbackSymmetricPowerComparison (r ≫ q) 2).app E :
          (Scheme.Modules.pullback (r ≫ q)).obj
              ((sym2 X).obj E) ⟶
            (sym2 WW).obj
              ((Scheme.Modules.pullback (r ≫ q)).obj E)) =
      ((Scheme.Modules.pullbackSymmetricPowerComparison (m ≫ a) 2).app E :
          (Scheme.Modules.pullback (m ≫ a)).obj
              ((sym2 X).obj E) ⟶
            (sym2 WW).obj
              ((Scheme.Modules.pullback (m ≫ a)).obj E)) ≫
        (sym2 WW).map
          ((Scheme.Modules.pullbackCongr hma).hom.app E ≫
            (Scheme.Modules.pullbackComp b a).inv.app E ≫
            (Scheme.Modules.pullback b).map Liso.hom ≫
            (Scheme.Modules.pullbackComp b q).hom.app E ≫
            (Scheme.Modules.pullbackCongr hbq).hom.app E ≫
            (Scheme.Modules.pullbackComp r a).inv.app E ≫
            (Scheme.Modules.pullback r).map Liso.hom ≫
            (Scheme.Modules.pullbackComp r q).hom.app E) := by
    rw [hPushStep r, reassoc_of% hCongr hbq E, reassoc_of% hPushStep b,
      reassoc_of% hCongr hma E]
    simp only [← CategoryTheory.Functor.map_comp, Category.assoc]
  have hBoth := hL.trans
    ((congrArg
      (fun t => ((Scheme.Modules.pullbackSymmetricPowerComparison (m ≫ a) 2).app E :
        (Scheme.Modules.pullback (m ≫ a)).obj
            ((sym2 X).obj E) ⟶
          (sym2 WW).obj
            ((Scheme.Modules.pullback (m ≫ a)).obj E)) ≫ t)
      hCocE).trans hR.symm)
  exact (cancel_mono
    ((Scheme.Modules.pullbackSymmetricPowerComparison (r ≫ q) 2).app E :
      (Scheme.Modules.pullback (r ≫ q)).obj ((sym2 X).obj E) ⟶
        (sym2 WW).obj ((Scheme.Modules.pullback (r ≫ q)).obj E))).mp hBoth

/-- Push step: the symmetric-power pullback comparison for `f ≫ q` pushes
left past a pulled-back linearization composite, by the comparison
composition law and naturality. Generic over schemes and maps. -/
private theorem sym2PushStep
    {X GX : Scheme} {a q : GX ⟶ X} (E : X.Modules) [E.IsQuasicoherent]
    {Liso : (Scheme.Modules.pullback a).obj E ≅
      (Scheme.Modules.pullback q).obj E} :
    let sym2 : ∀ (Y : Scheme), Y.Modules ⥤ Y.Modules :=
      fun Y ↦ _root_.SheafOfModules.symmetricPower Y.sheaf 2
    let ca : (Scheme.Modules.pullback a).obj ((sym2 X).obj E) ≅
        (sym2 GX).obj ((Scheme.Modules.pullback a).obj E) :=
      asIso ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E)
    let cq : (Scheme.Modules.pullback q).obj ((sym2 X).obj E) ≅
        (sym2 GX).obj ((Scheme.Modules.pullback q).obj E) :=
      asIso ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E)
    ∀ {W : Scheme} (f : W ⟶ GX),
      (Scheme.Modules.pullbackComp f a).inv.app ((sym2 X).obj E) ≫
        (Scheme.Modules.pullback f).map (ca.hom ≫ (sym2 GX).map Liso.hom ≫ cq.inv) ≫
        (Scheme.Modules.pullbackComp f q).hom.app ((sym2 X).obj E) ≫
        ((Scheme.Modules.pullbackSymmetricPowerComparison (f ≫ q) 2).app E :
          (Scheme.Modules.pullback (f ≫ q)).obj ((sym2 X).obj E) ⟶
            (sym2 W).obj ((Scheme.Modules.pullback (f ≫ q)).obj E)) =
      ((Scheme.Modules.pullbackSymmetricPowerComparison (f ≫ a) 2).app E :
          (Scheme.Modules.pullback (f ≫ a)).obj ((sym2 X).obj E) ⟶
            (sym2 W).obj ((Scheme.Modules.pullback (f ≫ a)).obj E)) ≫
        (sym2 W).map
          ((Scheme.Modules.pullbackComp f a).inv.app E ≫
            (Scheme.Modules.pullback f).map Liso.hom ≫
            (Scheme.Modules.pullbackComp f q).hom.app E) := by
  intro sym2 ca cq W f
  have hCompHom : ∀ {W Y Z : Scheme} (f : W ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules)
      [M.IsQuasicoherent],
      (Scheme.Modules.pullback f).map
          (asIso ((Scheme.Modules.pullbackSymmetricPowerComparison g 2).app M)).inv ≫
        (Scheme.Modules.pullbackComp f g).hom.app ((sym2 Z).obj M) ≫
        ((Scheme.Modules.pullbackSymmetricPowerComparison (f ≫ g) 2).app M :
          (Scheme.Modules.pullback (f ≫ g)).obj ((sym2 Z).obj M) ⟶
            (sym2 W).obj ((Scheme.Modules.pullback (f ≫ g)).obj M)) =
      ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app ((Scheme.Modules.pullback g).obj M) :
          (Scheme.Modules.pullback f).obj ((sym2 Y).obj ((Scheme.Modules.pullback g).obj M)) ⟶
            (sym2 W).obj ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M))) ≫
        (sym2 W).map ((Scheme.Modules.pullbackComp f g).hom.app M) := by
    intro W Y Z f g M _
    have : IsIso ((sym2 W).map ((Scheme.Modules.pullbackComp f g).inv.app M)) :=
      ((sym2 W).mapIso ((Scheme.Modules.pullbackComp f g).app M)).isIso_inv
    rw [← cancel_mono ((sym2 W).map ((Scheme.Modules.pullbackComp f g).inv.app M))]
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app]
    rw [show (Scheme.Modules.pullbackSymmetricPowerComparison (f ≫ g) 2).app M ≫
          (sym2 W).map ((Scheme.Modules.pullbackComp f g).inv.app M) =
        (Scheme.Modules.pullbackComp f g).inv.app ((sym2 Z).obj M) ≫
          (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackSymmetricPowerComparison g 2).app M) ≫
          (Scheme.Modules.pullbackSymmetricPowerComparison f 2).app ((Scheme.Modules.pullback g).obj M)
      from pullbackSymmetricPowerComparison_comp f g 2 M]
    rw [← Category.assoc ((Scheme.Modules.pullbackComp f g).hom.app _), Iso.hom_inv_id_app,
      Category.id_comp, ← Category.assoc ((Scheme.Modules.pullback f).map _),
      ← CategoryTheory.Functor.map_comp, asIso_inv, IsIso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
    change _ = _ ≫ (sym2 W).map (𝟙 _)
    rw [CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [hCompHom f q E]
  have hNat :
      (Scheme.Modules.pullback f).map ((sym2 GX).map Liso.hom) ≫
        ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app ((Scheme.Modules.pullback q).obj E) :
          (Scheme.Modules.pullback f).obj ((sym2 GX).obj ((Scheme.Modules.pullback q).obj E)) ⟶
            (sym2 W).obj ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback q).obj E))) =
      ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app ((Scheme.Modules.pullback a).obj E) :
          (Scheme.Modules.pullback f).obj ((sym2 GX).obj ((Scheme.Modules.pullback a).obj E)) ⟶
            (sym2 W).obj ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback a).obj E))) ≫
        (sym2 W).map ((Scheme.Modules.pullback f).map Liso.hom) :=
    (Scheme.Modules.pullbackSymmetricPowerComparison f 2).naturality Liso.hom
  rw [reassoc_of% hNat]
  have hlhs :
      (Scheme.Modules.pullbackComp f a).inv.app ((sym2 X).obj E) ≫
        (Scheme.Modules.pullback f).map ca.hom ≫
        ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app ((Scheme.Modules.pullback a).obj E) :
          (Scheme.Modules.pullback f).obj ((sym2 GX).obj ((Scheme.Modules.pullback a).obj E)) ⟶
            (sym2 W).obj ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback a).obj E))) =
      ((Scheme.Modules.pullbackSymmetricPowerComparison (f ≫ a) 2).app E :
          (Scheme.Modules.pullback (f ≫ a)).obj ((sym2 X).obj E) ⟶
            (sym2 W).obj ((Scheme.Modules.pullback (f ≫ a)).obj E)) ≫
        (sym2 W).map ((Scheme.Modules.pullbackComp f a).inv.app E) :=
    (pullbackSymmetricPowerComparison_comp f a 2 E).symm
  rw [reassoc_of% hlhs]

/-- Pass the cocycle for a module to its symmetric square using the canonical
pullback comparisons. Keep the three maps into the action space arbitrary. -/
private theorem sym2CocycleApply
    {X GX WW : Scheme} {a q : GX ⟶ X} {m b r : WW ⟶ GX}
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q)
    {E : X.Modules} [E.IsQuasicoherent]
    (Liso : (Scheme.Modules.pullback a).obj E ≅ (Scheme.Modules.pullback q).obj E)
    (hE :
      (Scheme.Modules.pullbackComp m a).inv.app E ≫
        (Scheme.Modules.pullback m).map Liso.hom ≫
        (Scheme.Modules.pullbackComp m q).hom.app E ≫
        (Scheme.Modules.pullbackCongr hmq).hom.app E =
      (Scheme.Modules.pullbackCongr hma).hom.app E ≫
        (Scheme.Modules.pullbackComp b a).inv.app E ≫
        (Scheme.Modules.pullback b).map Liso.hom ≫
        (Scheme.Modules.pullbackComp b q).hom.app E ≫
        (Scheme.Modules.pullbackCongr hbq).hom.app E ≫
        (Scheme.Modules.pullbackComp r a).inv.app E ≫
        (Scheme.Modules.pullback r).map Liso.hom ≫
        (Scheme.Modules.pullbackComp r q).hom.app E) :
    let sym2 : ∀ (Y : Scheme), Y.Modules ⥤ Y.Modules :=
      fun Y ↦ _root_.SheafOfModules.symmetricPower Y.sheaf 2
    let ca : (Scheme.Modules.pullback a).obj ((sym2 X).obj E) ≅
        (sym2 GX).obj ((Scheme.Modules.pullback a).obj E) :=
      asIso ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E)
    let cq : (Scheme.Modules.pullback q).obj ((sym2 X).obj E) ≅
        (sym2 GX).obj ((Scheme.Modules.pullback q).obj E) :=
      asIso ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E)
    ∀ (_hCongr : ∀ {Y Z : Scheme} {f g : Y ⟶ Z} (h : f = g) (M : Z.Modules),
      (Scheme.Modules.pullbackCongr h).hom.app ((sym2 Z).obj M) ≫
        ((Scheme.Modules.pullbackSymmetricPowerComparison g 2).app M :
          (Scheme.Modules.pullback g).obj ((sym2 Z).obj M) ⟶
            (sym2 Y).obj ((Scheme.Modules.pullback g).obj M)) =
      ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app M :
          (Scheme.Modules.pullback f).obj ((sym2 Z).obj M) ⟶
            (sym2 Y).obj ((Scheme.Modules.pullback f).obj M)) ≫
        (sym2 Y).map ((Scheme.Modules.pullbackCongr h).hom.app M)),
    (Scheme.Modules.pullbackComp m a).inv.app
        ((sym2 X).obj E) ≫
      (Scheme.Modules.pullback m).map
        ((ca ≪≫ (sym2 GX).mapIso Liso ≪≫ cq.symm).hom) ≫
      (Scheme.Modules.pullbackComp m q).hom.app
        ((sym2 X).obj E) ≫
      (Scheme.Modules.pullbackCongr hmq).hom.app
        ((sym2 X).obj E) =
    (Scheme.Modules.pullbackCongr hma).hom.app
        ((sym2 X).obj E) ≫
      (Scheme.Modules.pullbackComp b a).inv.app
        ((sym2 X).obj E) ≫
      (Scheme.Modules.pullback b).map
        ((ca ≪≫ (sym2 GX).mapIso Liso ≪≫ cq.symm).hom) ≫
      (Scheme.Modules.pullbackComp b q).hom.app
        ((sym2 X).obj E) ≫
      (Scheme.Modules.pullbackCongr hbq).hom.app
        ((sym2 X).obj E) ≫
      (Scheme.Modules.pullbackComp r a).inv.app
        ((sym2 X).obj E) ≫
      (Scheme.Modules.pullback r).map
        ((ca ≪≫ (sym2 GX).mapIso Liso ≪≫ cq.symm).hom) ≫
      (Scheme.Modules.pullbackComp r q).hom.app
        ((sym2 X).obj E) := by
  intro sym2 ca cq hCongr
  exact @sym2CocycleAux X GX WW a q m b r E Liso hma hbq hmq
    (congrArg (sym2 WW).map hE) ca cq hCongr (@sym2PushStep X GX a q E _ Liso)

/-- The symmetric square of a pullback isomorphism trivial along a common
section remains trivial there under the canonical comparisons. -/
private theorem sym2UnitApply
    {X GX : Scheme} {a q : GX ⟶ X} {u : X ⟶ GX}
    (hua : u ≫ a = 𝟙 X) (huq : u ≫ q = 𝟙 X)
    {E : X.Modules} [E.IsQuasicoherent]
    (Liso : (Scheme.Modules.pullback a).obj E ≅ (Scheme.Modules.pullback q).obj E)
    (hunit :
      (Scheme.Modules.pullbackId X).inv.app E ≫
        (Scheme.Modules.pullbackCongr hua.symm).hom.app E ≫
        (Scheme.Modules.pullbackComp u a).inv.app E ≫
        (Scheme.Modules.pullback u).map Liso.hom ≫
        (Scheme.Modules.pullbackComp u q).hom.app E ≫
        (Scheme.Modules.pullbackCongr huq).hom.app E ≫
        (Scheme.Modules.pullbackId X).hom.app E = 𝟙 E) :
    let sym2 : ∀ (Y : Scheme), Y.Modules ⥤ Y.Modules :=
      fun Y ↦ _root_.SheafOfModules.symmetricPower Y.sheaf 2
    let ca : (Scheme.Modules.pullback a).obj ((sym2 X).obj E) ≅
        (sym2 GX).obj ((Scheme.Modules.pullback a).obj E) :=
      asIso ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E)
    let cq : (Scheme.Modules.pullback q).obj ((sym2 X).obj E) ≅
        (sym2 GX).obj ((Scheme.Modules.pullback q).obj E) :=
      asIso ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E)
    ∀ (_hCongr : ∀ {Y Z : Scheme} {f g : Y ⟶ Z} (h : f = g) (M : Z.Modules),
      (Scheme.Modules.pullbackCongr h).hom.app ((sym2 Z).obj M) ≫
        ((Scheme.Modules.pullbackSymmetricPowerComparison g 2).app M :
          (Scheme.Modules.pullback g).obj ((sym2 Z).obj M) ⟶
            (sym2 Y).obj ((Scheme.Modules.pullback g).obj M)) =
      ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app M :
          (Scheme.Modules.pullback f).obj ((sym2 Z).obj M) ⟶
            (sym2 Y).obj ((Scheme.Modules.pullback f).obj M)) ≫
        (sym2 Y).map ((Scheme.Modules.pullbackCongr h).hom.app M)),
    (Scheme.Modules.pullbackId X).inv.app ((sym2 X).obj E) ≫
      (Scheme.Modules.pullbackCongr hua.symm).hom.app ((sym2 X).obj E) ≫
      (Scheme.Modules.pullbackComp u a).inv.app ((sym2 X).obj E) ≫
      (Scheme.Modules.pullback u).map
        ((ca ≪≫ (sym2 GX).mapIso Liso ≪≫ cq.symm).hom) ≫
      (Scheme.Modules.pullbackComp u q).hom.app ((sym2 X).obj E) ≫
      (Scheme.Modules.pullbackCongr huq).hom.app ((sym2 X).obj E) ≫
      (Scheme.Modules.pullbackId X).hom.app ((sym2 X).obj E) = 𝟙 ((sym2 X).obj E) := by
  intro sym2 ca cq hCongr
  have hPushStep : ∀ {W : Scheme} (f : W ⟶ GX),
      (Scheme.Modules.pullbackComp f a).inv.app ((sym2 X).obj E) ≫
        (Scheme.Modules.pullback f).map (ca.hom ≫ (sym2 GX).map Liso.hom ≫ cq.inv) ≫
        (Scheme.Modules.pullbackComp f q).hom.app ((sym2 X).obj E) ≫
        ((Scheme.Modules.pullbackSymmetricPowerComparison (f ≫ q) 2).app E :
          (Scheme.Modules.pullback (f ≫ q)).obj ((sym2 X).obj E) ⟶
            (sym2 W).obj ((Scheme.Modules.pullback (f ≫ q)).obj E)) =
      ((Scheme.Modules.pullbackSymmetricPowerComparison (f ≫ a) 2).app E :
          (Scheme.Modules.pullback (f ≫ a)).obj ((sym2 X).obj E) ⟶
            (sym2 W).obj ((Scheme.Modules.pullback (f ≫ a)).obj E)) ≫
        (sym2 W).map
          ((Scheme.Modules.pullbackComp f a).inv.app E ≫
            (Scheme.Modules.pullback f).map Liso.hom ≫
            (Scheme.Modules.pullbackComp f q).hom.app E) :=
    @sym2PushStep X GX a q E _ Liso
  have hIdSym :
      (Scheme.Modules.pullbackId X).inv.app ((sym2 X).obj E) ≫
        ((Scheme.Modules.pullbackSymmetricPowerComparison (𝟙 X) 2).app E :
          (Scheme.Modules.pullback (𝟙 X)).obj ((sym2 X).obj E) ⟶
            (sym2 X).obj ((Scheme.Modules.pullback (𝟙 X)).obj E)) =
      (sym2 X).map ((Scheme.Modules.pullbackId X).inv.app E) := by
    have : IsIso ((sym2 X).map ((Scheme.Modules.pullbackId X).hom.app E)) :=
      ((sym2 X).mapIso ((Scheme.Modules.pullbackId X).app E)).isIso_hom
    rw [← cancel_mono ((sym2 X).map ((Scheme.Modules.pullbackId X).hom.app E)),
      Category.assoc, show ((Scheme.Modules.pullbackSymmetricPowerComparison (𝟙 X) 2).app E :
          (Scheme.Modules.pullback (𝟙 X)).obj ((sym2 X).obj E) ⟶
            (sym2 X).obj ((Scheme.Modules.pullback (𝟙 X)).obj E)) ≫
          (sym2 X).map ((Scheme.Modules.pullbackId X).hom.app E) =
        (Scheme.Modules.pullbackId X).hom.app ((sym2 X).obj E)
        from pullbackSymmetricPowerComparison_id 2 E,
      ← CategoryTheory.Functor.map_comp,
      show (Scheme.Modules.pullbackId X).inv.app E ≫ (Scheme.Modules.pullbackId X).hom.app E =
        𝟙 E from (Scheme.Modules.pullbackId X).inv_hom_id_app E,
      show (Scheme.Modules.pullbackId X).inv.app ((sym2 X).obj E) ≫
          (Scheme.Modules.pullbackId X).hom.app ((sym2 X).obj E) =
        𝟙 ((sym2 X).obj E) from (Scheme.Modules.pullbackId X).inv_hom_id_app ((sym2 X).obj E)]
    exact (CategoryTheory.Functor.map_id (sym2 X) E).symm
  have hIdHom : (Scheme.Modules.pullbackId X).hom.app ((sym2 X).obj E) =
      ((Scheme.Modules.pullbackSymmetricPowerComparison (𝟙 X) 2).app E :
          (Scheme.Modules.pullback (𝟙 X)).obj ((sym2 X).obj E) ⟶
            (sym2 X).obj ((Scheme.Modules.pullback (𝟙 X)).obj E)) ≫
        (sym2 X).map ((Scheme.Modules.pullbackId X).hom.app E) :=
    (pullbackSymmetricPowerComparison_id 2 E).symm
  have hStep :
      (Scheme.Modules.pullbackId X).inv.app ((sym2 X).obj E) ≫
        (Scheme.Modules.pullbackCongr hua.symm).hom.app ((sym2 X).obj E) ≫
        (Scheme.Modules.pullbackComp u a).inv.app ((sym2 X).obj E) ≫
        (Scheme.Modules.pullback u).map (ca.hom ≫ (sym2 GX).map Liso.hom ≫ cq.inv) ≫
        (Scheme.Modules.pullbackComp u q).hom.app ((sym2 X).obj E) ≫
        (Scheme.Modules.pullbackCongr huq).hom.app ((sym2 X).obj E) ≫
        (Scheme.Modules.pullbackId X).hom.app ((sym2 X).obj E) =
      (sym2 X).map
        ((Scheme.Modules.pullbackId X).inv.app E ≫
          (Scheme.Modules.pullbackCongr hua.symm).hom.app E ≫
          (Scheme.Modules.pullbackComp u a).inv.app E ≫
          (Scheme.Modules.pullback u).map Liso.hom ≫
          (Scheme.Modules.pullbackComp u q).hom.app E ≫
          (Scheme.Modules.pullbackCongr huq).hom.app E ≫
          (Scheme.Modules.pullbackId X).hom.app E) := by
    rw [hIdHom, reassoc_of% hCongr huq E, reassoc_of% hPushStep u,
      reassoc_of% hCongr hua.symm E, reassoc_of% hIdSym]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  exact hStep.trans ((congrArg (sym2 X).map hunit).trans ((sym2 X).map_id E))

/-- The functorial symmetric-square comparison isomorphism satisfies the
coherent linearization conditions. -/
@[blueprint "sym2_linearization_exists"]
theorem sym2Linearization_exists
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme}
    [SheafOfModules.IsCoherent (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))]
    (p : X ⟶ S) [ModObj G (Over.mk p)]
    (E : X.Modules) (L : CoherentLinearizationGeneral (G := G) p E) :
  letI : SheafOfModules.IsCoherent E := L.isCoherent
  letI : E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent E
  let sym2 : ∀ (Y : Scheme), Y.Modules ⥤ Y.Modules :=
    fun Y ↦ _root_.SheafOfModules.symmetricPower Y.sheaf 2
  let GX : Scheme := (Over.forget S).obj (G ⊗ Over.mk p)
  let a : GX ⟶ X := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))
  let q : GX ⟶ X := (Over.forget S).map (snd G (Over.mk p))
  let Liso : (Scheme.Modules.pullback a).obj E ≅ (Scheme.Modules.pullback q).obj E := L.pullbackIso
  let ca : (Scheme.Modules.pullback a).obj ((sym2 X).obj E) ≅
      (sym2 GX).obj ((Scheme.Modules.pullback a).obj E) :=
    asIso ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E)
  let cq : (Scheme.Modules.pullback q).obj ((sym2 X).obj E) ≅
      (sym2 GX).obj ((Scheme.Modules.pullback q).obj E) :=
    asIso ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E)
  ∃ L₂ : CoherentLinearizationGeneral (G := G) p ((sym2 X).obj E),
    L₂.pullbackIso = ca ≪≫ (sym2 GX).mapIso Liso ≪≫ cq.symm := by
  letI : SheafOfModules.IsCoherent E := L.isCoherent
  letI : E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent E
  -- Read the schemes and all five maps from the original cocycle.
  have hE := L.cocycle
  extract_lets a q m b r hma hbq hmq at hE
  have hcomp := sym2CocycleApply hma hbq hmq L.pullbackIso hE
  extract_lets sym2 ca cq at hcomp
  have hU := L.unit
  extract_lets (merge := true) (useContext := true) at hU
  rename_i u hua huq
  have hsec := sym2UnitApply hua huq L.pullbackIso hU
  extract_lets (merge := true) (useContext := true) at hsec
  have hCongr : ∀ {Y Z : Scheme} {f g : Y ⟶ Z} (h : f = g) (M : Z.Modules),
      (Scheme.Modules.pullbackCongr h).hom.app ((sym2 Z).obj M) ≫
        ((Scheme.Modules.pullbackSymmetricPowerComparison g 2).app M :
          (Scheme.Modules.pullback g).obj ((sym2 Z).obj M) ⟶
            (sym2 Y).obj ((Scheme.Modules.pullback g).obj M)) =
      ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app M :
          (Scheme.Modules.pullback f).obj ((sym2 Z).obj M) ⟶
            (sym2 Y).obj ((Scheme.Modules.pullback f).obj M)) ≫
        (sym2 Y).map ((Scheme.Modules.pullbackCongr h).hom.app M) := by
    intro Y Z f g h M
    subst h
    have h1 : (Scheme.Modules.pullbackCongr (rfl : f = f)).hom.app M = 𝟙 _ := by
      simp [Scheme.Modules.pullbackCongr]
    have h2 : (Scheme.Modules.pullbackCongr (rfl : f = f)).hom.app ((sym2 Z).obj M) = 𝟙 _ := by
      simp [Scheme.Modules.pullbackCongr]
    rw [h1, h2, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (Category.comp_id _).symm
  have hunit := hsec hCongr
  have hcoc := hcomp hCongr
  let iso := ca ≪≫ (sym2 ((Over.forget S).obj (G ⊗ Over.mk p))).mapIso L.pullbackIso ≪≫ cq.symm
  refine ⟨_, CoherentLinearizationGeneral.pullbackIso_mk (G := G) (p := p)
    (E := (sym2 ((Over.forget S).obj (Over.mk p))).obj E)
    (iso := iso) (hc := symmetricPower_isCoherent E 2) (hu := ?_) (hm := ?_)⟩
  · extract_lets (merge := true) (useContext := true)
    exact hunit
  · extract_lets (merge := true) (useContext := true)
    exact hcoc

end HodgeAtoms
