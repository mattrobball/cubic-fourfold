module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.pullback_iso_mk
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

/-- Push law for the pulled-back linearization isomorphism: rebracketing the
composite pullback isomorphism for `j * L` along any map into `G × Y` through
`pullbackComp` gives the analogous composite for `lin` along the composite
map into `G × X`. -/
@[blueprint "hyperplane_linearization_push"]
theorem hyperplaneLinearization_push
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)] [IsLocallyNoetherian X]
    {Y : Scheme} (pY : Y ⟶ S) [ModObj G (Over.mk pY)] [IsLocallyNoetherian Y]
    (E : X.Modules)
    (lin : CoherentLinearizationGeneral (G := G) p E)
    (j : Y ⟶ X) (hj : j ≫ p = pY)
    (Gj : (G ⊗ Over.mk pY).left ⟶ (G ⊗ Over.mk p).left)
    (hjA : (ModObj.smul (M := G) (X := Over.mk pY)).left ≫ j =
      Gj ≫ (ModObj.smul (M := G) (X := Over.mk p)).left)
    (hjQ : Gj ≫ (snd G (Over.mk p)).left =
      (snd G (Over.mk pY)).left ≫ j) :
    ∀ {W : Scheme} (f : W ⟶ (G ⊗ Over.mk pY).left),
      (Scheme.Modules.pullbackComp f (ModObj.smul (M := G) (X := Over.mk pY)).left).inv.app
          ((Scheme.Modules.pullback j).obj E) ≫
          (Scheme.Modules.pullback f).map
            ((Scheme.Modules.pullbackComp (ModObj.smul (M := G) (X := Over.mk pY)).left j).hom.app
                E ≫
              (Scheme.Modules.pullbackCongr hjA).hom.app E ≫
              (Scheme.Modules.pullbackComp Gj (ModObj.smul (M := G) (X := Over.mk p)).left).inv.app
                E ≫
              (Scheme.Modules.pullback Gj).map lin.pullbackIso.hom ≫
              (Scheme.Modules.pullbackComp Gj (snd G (Over.mk p)).left).hom.app E ≫
              (Scheme.Modules.pullbackCongr hjQ).hom.app E ≫
              (Scheme.Modules.pullbackComp (snd G (Over.mk pY)).left j).inv.app E) ≫
          (Scheme.Modules.pullbackComp f (snd G (Over.mk pY)).left).hom.app
            ((Scheme.Modules.pullback j).obj E) =
        (Scheme.Modules.pullbackComp
            (f ≫ (ModObj.smul (M := G) (X := Over.mk pY)).left) j).hom.app E ≫
          (Scheme.Modules.pullbackCongr (by
            rw [Category.assoc, hjA, ← Category.assoc] :
            (f ≫ (ModObj.smul (M := G) (X := Over.mk pY)).left) ≫ j =
              (f ≫ Gj) ≫ (ModObj.smul (M := G) (X := Over.mk p)).left)).hom.app E ≫
          (Scheme.Modules.pullbackComp (f ≫ Gj)
            (ModObj.smul (M := G) (X := Over.mk p)).left).inv.app E ≫
          (Scheme.Modules.pullback (f ≫ Gj)).map lin.pullbackIso.hom ≫
          (Scheme.Modules.pullbackComp (f ≫ Gj) (snd G (Over.mk p)).left).hom.app E ≫
          (Scheme.Modules.pullbackCongr (by
            rw [Category.assoc, hjQ, ← Category.assoc] :
            (f ≫ Gj) ≫ (snd G (Over.mk p)).left =
              (f ≫ (snd G (Over.mk pY)).left) ≫ j)).hom.app E ≫
          (Scheme.Modules.pullbackComp (f ≫ (snd G (Over.mk pY)).left) j).inv.app E := by
  intro W f
  have hnat : (Scheme.Modules.pullbackComp f Gj).inv.app
        ((Scheme.Modules.pullback (ModObj.smul (M := G) (X := Over.mk p)).left).obj E) ≫
        (Scheme.Modules.pullback f).map
          ((Scheme.Modules.pullback Gj).map lin.pullbackIso.hom) =
      (Scheme.Modules.pullback (f ≫ Gj)).map lin.pullbackIso.hom ≫
        (Scheme.Modules.pullbackComp f Gj).inv.app
          ((Scheme.Modules.pullback (snd G (Over.mk p)).left).obj E) := by
    have h := (Scheme.Modules.pullbackComp f Gj).inv.naturality lin.pullbackIso.hom
    simp only [Functor.comp_map] at h
    exact h.symm
  simp only [Functor.map_comp, Category.assoc]
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc,
    reassoc_of% hnat,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc]
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, Category.assoc]
  rw [show (Scheme.Modules.pullbackComp f (snd G (Over.mk pY)).left).inv.app
        ((Scheme.Modules.pullback j).obj E) ≫
        (Scheme.Modules.pullbackComp f (snd G (Over.mk pY)).left).hom.app
          ((Scheme.Modules.pullback j).obj E) = 𝟙 _ from Iso.inv_hom_id_app _ _,
    Category.comp_id]
  simp only [eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

end HodgeAtoms
