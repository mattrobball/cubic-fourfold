module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.pulled_inclusion_equivariance

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

set_option quotPrecheck false

local notation "pback" => Scheme.Modules.pullback
local notation "pc" => Scheme.Modules.pullbackComp
local notation "pf" => FiniteLocallyFreeSheaf.pullback
local notation "dm[" f "]" => (MonoidalClosed.pre f).app (𝟙_ _)
local notation "D[" f "]" => FiniteLocallyFreeSheaf.dualFunctor.map (Quiver.Hom.op f)
local notation "δ" => FiniteLocallyFreeSheaf.pullbackDualIso
local notation "ev" => FiniteLocallyFreeSheaf.evalIso
local notation "tf" => InvertibleSheaf.toFiniteLocallyFree

/-- The pulled back tautological type inclusion of a line bundle into a split bundle is
equivariant, for line bundles on the total space given as a dual pair. -/
theorem lineInclusion_equivariant {D P Z X : Scheme.{0}} (E : FiniteLocallyFreeSheaf Z)
    (p : P ⟶ Z) (e : D ⟶ P) (a q : X ⟶ D) (h : a ≫ (e ≫ p) = q ≫ (e ≫ p))
    (F1 F2 : FiniteLocallyFreeSheaf Z) (j1 : F1.obj ⟶ E.obj) (j2 : F2.obj ⟶ E.obj)
    (pr1 : E.obj ⟶ F1.obj) (pr2 : E.obj ⟶ F2.obj) (htot : pr1 ≫ j1 + pr2 ≫ j2 = 𝟙 E.obj)
    (χ χi : Γ(X, ⊤)) (hχ : χi * χ = 1) (L1 L2 : InvertibleSheaf P)
    (t : L2.obj ⟶ (pback p).obj E.obj)
    (qu : (pback p).obj (SheafOfModules.dual E.obj) ⟶ L1.obj)
    (hdata : ∃ (A0 B0 : FiniteLocallyFreeSheaf P) (dB0 : B0 ⟶ A0.dual)
      (Q : (pf p).obj E.dual ⟶ A0) (incl0 : B0 ⟶ (pf p).obj E),
      incl0 = dB0 ≫ D[Q] ≫ (δ p E.dual).inv ≫ (pf p).map (ev E).inv ∧
      A0 = (tf P).obj L1 ∧ B0 = (tf P).obj L2 ∧
      (∃ hB : B0.obj = L2.obj,
        eqToHom hB ≫ t = incl0.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p E)) ∧
      (∃ hA : L1.obj = A0.obj,
        Q.hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p E.dual) ≫ qu ≫ eqToHom hA) ∧
      (∃ h : B0.obj = A0.dual.obj, dB0.hom = eqToHom h))
    (linA : (pback a).obj ((InvertibleSheaf.pullback e).obj L1).obj ≅
      (pback q).obj ((InvertibleSheaf.pullback e).obj L1).obj)
    (linB : (pback a).obj ((InvertibleSheaf.pullback e).obj L2).obj ⟶
      (pback q).obj ((InvertibleSheaf.pullback e).obj L2).obj)
    (linE : (pback a).obj ((pback (e ≫ p)).obj E.obj) ⟶ (pback q).obj ((pback (e ≫ p)).obj E.obj))
    (dB : ((InvertibleSheaf.pullback e).obj L2).obj ⟶
      SheafOfModules.dual ((InvertibleSheaf.pullback e).obj L1).obj)
    (hL : L2.obj = SheafOfModules.dual L1.obj)
    (hdB : dB = eqToHom (InvertibleSheaf.pullback_obj_obj e L2) ≫
      (pback e).map (eqToHom hL) ≫ (flfDualCompare e ((tf P).obj L1)).hom)
    (hlinB : ((pback a).map dB ≫
        (flfDualCompare a ((tf D).obj ((InvertibleSheaf.pullback e).obj L1))).hom) ≫
          dm[linA.inv] =
      linB ≫ (pback q).map dB ≫
        (flfDualCompare q ((tf D).obj ((InvertibleSheaf.pullback e).obj L1))).hom)
    (h1 : (pback a).map ((pback (e ≫ p)).map j1) ≫ linE =
      ((pc a _).hom.app F1.obj ≫ (Scheme.Modules.pullbackCongr h).hom.app F1.obj ≫
        (pc q _).inv.app F1.obj) ≫ (pback q).map ((pback (e ≫ p)).map j1))
    (h2 : (pback a).map ((pback (e ≫ p)).map j2) ≫ linE =
      ((pc a _).hom.app F2.obj ≫ (Scheme.Modules.pullbackCongr h).hom.app F2.obj ≫
        (pc q _).inv.app F2.obj) ≫
        Scheme.Modules.globalSectionsSmul ((pback q).obj ((pback (e ≫ p)).obj F2.obj)) χi ≫
        (pback q).map ((pback (e ≫ p)).map j2))
    (hs1 : (pback a).map ((pback (e ≫ p)).map dm[pr1] ≫ ((pc e p).inv.app (SheafOfModules.dual E.obj) ≫ (pback e).map qu)) ≫ linA.hom =
      ((pc a _).hom.app (SheafOfModules.dual F1.obj) ≫
        (Scheme.Modules.pullbackCongr h).hom.app (SheafOfModules.dual F1.obj) ≫
        (pc q _).inv.app (SheafOfModules.dual F1.obj)) ≫
        (pback q).map ((pback (e ≫ p)).map dm[pr1] ≫ ((pc e p).inv.app (SheafOfModules.dual E.obj) ≫ (pback e).map qu)))
    (hs2 : (pback a).map ((pback (e ≫ p)).map dm[pr2] ≫ ((pc e p).inv.app (SheafOfModules.dual E.obj) ≫ (pback e).map qu)) ≫ linA.hom =
      ((pc a _).hom.app (SheafOfModules.dual F2.obj) ≫
        (Scheme.Modules.pullbackCongr h).hom.app (SheafOfModules.dual F2.obj) ≫
        (pc q _).inv.app (SheafOfModules.dual F2.obj)) ≫
        Scheme.Modules.globalSectionsSmul
          ((pback q).obj ((pback (e ≫ p)).obj (SheafOfModules.dual F2.obj))) χ ≫
        (pback q).map ((pback (e ≫ p)).map dm[pr2] ≫ ((pc e p).inv.app (SheafOfModules.dual E.obj) ≫ (pback e).map qu))) :
    (pback a).map (eqToHom (InvertibleSheaf.pullback_obj_obj e L2) ≫
        (pback e).map t ≫ (pc e p).hom.app E.obj) ≫ linE =
      linB ≫ (pback q).map (eqToHom (InvertibleSheaf.pullback_obj_obj e L2) ≫
        (pback e).map t ≫ (pc e p).hom.app E.obj) := by
  obtain ⟨A0, B0, dB0, Q, incl0, h0, hA0, hB0, ⟨hBt, ht'⟩, ⟨hAq, hQ⟩, ⟨hdd, hd0⟩⟩ := hdata
  subst hA0 hB0
  have hid : eqToHom hBt ≫ t = t := Category.id_comp _
  rw [hid] at ht'
  exact pulledInclusion_equivariant E p e a q h F1 F2 j1 j2 pr1 pr2 htot χ χi hχ _ _ dB0 Q incl0
    h0 t ht' ((tf D).obj ((InvertibleSheaf.pullback e).obj L1))
    ((tf D).obj ((InvertibleSheaf.pullback e).obj L2))
    (ObjectProperty.FullSubcategory.ext ((FiniteLocallyFreeSheaf.pullback_obj_obj e _).trans
      (InvertibleSheaf.pullback_obj_obj e L1).symm))
    (ObjectProperty.FullSubcategory.ext ((FiniteLocallyFreeSheaf.pullback_obj_obj e _).trans
      (InvertibleSheaf.pullback_obj_obj e L2).symm))
    (InvertibleSheaf.pullback_obj_obj e L1).symm (InvertibleSheaf.pullback_obj_obj e L2) dB
    (by
      rw [hdB, hd0]
      exact whisker_eq _ (whisker_eq _ (Category.comp_id _).symm))
    _ hQ ((pc e p).inv.app (SheafOfModules.dual E.obj) ≫ (pback e).map qu)
    (whisker_eq _ ((congrArg (pback e).map (Category.comp_id _).symm).trans
      (Category.comp_id _).symm))
    linA linB linE hlinB h1 h2 hs1 hs2

end HodgeAtoms
