module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.tautological_inclusion_components
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.tautological_inclusion_assembly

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

/-- An inclusion into the pullback of a split bundle, given as the dual of a quotient, is
equivariant as soon as the two summands and the two components of the quotient are. -/
theorem pulledInclusion_equivariant {D P Z X : Scheme.{0}} (E : FiniteLocallyFreeSheaf Z)
    (p : P ⟶ Z) (e : D ⟶ P) (a q : X ⟶ D) (h : a ≫ (e ≫ p) = q ≫ (e ≫ p))
    (F1 F2 : FiniteLocallyFreeSheaf Z) (j1 : F1.obj ⟶ E.obj) (j2 : F2.obj ⟶ E.obj)
    (pr1 : E.obj ⟶ F1.obj) (pr2 : E.obj ⟶ F2.obj) (htot : pr1 ≫ j1 + pr2 ≫ j2 = 𝟙 E.obj)
    (χ χi : Γ(X, ⊤)) (hχ : χi * χ = 1)
    (A0 B0 : FiniteLocallyFreeSheaf P) (dB0 : B0 ⟶ A0.dual)
    (Q : (pf p).obj E.dual ⟶ A0) (incl0 : B0 ⟶ (pf p).obj E)
    (hincl0 : incl0 = dB0 ≫ D[Q] ≫ (δ p E.dual).inv ≫ (pf p).map (ev E).inv)
    (t : B0.obj ⟶ (pback p).obj E.obj)
    (ht : t = incl0.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p E))
    (A B : FiniteLocallyFreeSheaf D) (hA : (pf e).obj A0 = A) (hB : (pf e).obj B0 = B)
    (hAo : (pback e).obj A0.obj = A.obj) (hBo : B.obj = (pback e).obj B0.obj)
    (dB : B.obj ⟶ SheafOfModules.dual A.obj)
    (hdB : dB = eqToHom hBo ≫ (pback e).map dB0.hom ≫ (flfDualCompare e A0).hom ≫
      eqToHom (congrArg SheafOfModules.dual hAo))
    (q1 : (pback p).obj (SheafOfModules.dual E.obj) ⟶ A0.obj)
    (hq1 : Q.hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p E.dual) ≫ q1)
    (s : (pback (e ≫ p)).obj (SheafOfModules.dual E.obj) ⟶ A.obj)
    (hs : s = (pc e p).inv.app (SheafOfModules.dual E.obj) ≫ (pback e).map q1 ≫ eqToHom hAo)
    (linA : (pback a).obj A.obj ≅ (pback q).obj A.obj)
    (linB : (pback a).obj B.obj ⟶ (pback q).obj B.obj)
    (linE : (pback a).obj ((pback (e ≫ p)).obj E.obj) ⟶ (pback q).obj ((pback (e ≫ p)).obj E.obj))
    (hlinB : ((pback a).map dB ≫ (flfDualCompare a A).hom) ≫ dm[linA.inv] =
      linB ≫ (pback q).map dB ≫ (flfDualCompare q A).hom)
    (h1 : (pback a).map ((pback (e ≫ p)).map j1) ≫ linE =
      ((pc a _).hom.app F1.obj ≫ (Scheme.Modules.pullbackCongr h).hom.app F1.obj ≫
        (pc q _).inv.app F1.obj) ≫ (pback q).map ((pback (e ≫ p)).map j1))
    (h2 : (pback a).map ((pback (e ≫ p)).map j2) ≫ linE =
      ((pc a _).hom.app F2.obj ≫ (Scheme.Modules.pullbackCongr h).hom.app F2.obj ≫
        (pc q _).inv.app F2.obj) ≫
        Scheme.Modules.globalSectionsSmul ((pback q).obj ((pback (e ≫ p)).obj F2.obj)) χi ≫
        (pback q).map ((pback (e ≫ p)).map j2))
    (hs1 : (pback a).map ((pback (e ≫ p)).map dm[pr1] ≫ s) ≫ linA.hom =
      ((pc a _).hom.app (SheafOfModules.dual F1.obj) ≫
        (Scheme.Modules.pullbackCongr h).hom.app (SheafOfModules.dual F1.obj) ≫
        (pc q _).inv.app (SheafOfModules.dual F1.obj)) ≫
        (pback q).map ((pback (e ≫ p)).map dm[pr1] ≫ s))
    (hs2 : (pback a).map ((pback (e ≫ p)).map dm[pr2] ≫ s) ≫ linA.hom =
      ((pc a _).hom.app (SheafOfModules.dual F2.obj) ≫
        (Scheme.Modules.pullbackCongr h).hom.app (SheafOfModules.dual F2.obj) ≫
        (pc q _).inv.app (SheafOfModules.dual F2.obj)) ≫
        Scheme.Modules.globalSectionsSmul
          ((pback q).obj ((pback (e ≫ p)).obj (SheafOfModules.dual F2.obj))) χ ≫
        (pback q).map ((pback (e ≫ p)).map dm[pr2] ≫ s)) :
    (pback a).map (eqToHom hBo ≫ (pback e).map t ≫ (pc e p).hom.app E.obj) ≫ linE =
      linB ≫ (pback q).map (eqToHom hBo ≫ (pback e).map t ≫ (pc e p).hom.app E.obj) := by
  obtain ⟨ι, hι, hmap⟩ := tautologicalInclusion_pullback e p (e ≫ p) rfl E A0 B0 dB0 Q incl0
    hincl0 t ht A B hA hB hAo hBo dB hdB q1 hq1 s
    (hs.trans ((Category.id_comp _).symm))
  have hincl' : eqToHom hBo ≫ (pback e).map t ≫ (pc e p).hom.app E.obj =
      ι.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (e ≫ p) E) :=
    (whisker_eq _ (whisker_eq _ (Category.comp_id _).symm)).trans hmap
  rw [hincl']
  have := (Scheme.Modules.pullbackPushforwardAdjunction (e ≫ p)).left_adjoint_additive
  have := (Scheme.Modules.pullbackPushforwardAdjunction a).left_adjoint_additive
  have := (Scheme.Modules.pullbackPushforwardAdjunction q).left_adjoint_additive
  have hN := tautologicalComponent_equivariant (e ≫ p) a q h E F1 pr1 A B dB s linA linB 1 hlinB
    (by rw [Scheme.Modules.globalSectionsSmul_one]
        exact hs1.trans (whisker_eq _ (Category.id_comp _).symm)) ι hι
  have hO := tautologicalComponent_equivariant (e ≫ p) a q h E F2 pr2 A B dB s linA linB χ hlinB
    hs2 ι hι
  rw [Scheme.Modules.globalSectionsSmul_one, Category.comp_id] at hN
  refine splitEquivariance (pback a) (pback q) _ _ _ _ ?_ _ _ _ _ _ ?_ linE linB h1 h2 hN hO
  · rw [← (pback _).map_comp, ← (pback _).map_comp, ← (pback _).map_add, htot,
      CategoryTheory.Functor.map_id]
  · rw [← Scheme.Modules.globalSectionsSmul_mul, hχ, Scheme.Modules.globalSectionsSmul_one]

end HodgeAtoms
