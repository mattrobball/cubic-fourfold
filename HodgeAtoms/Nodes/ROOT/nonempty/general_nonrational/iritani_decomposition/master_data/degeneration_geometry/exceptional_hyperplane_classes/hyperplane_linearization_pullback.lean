module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.pullback_iso_mk
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.pullback_cocycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.pullback_unit

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms


/-- Pullback of a coherent linearization along an equivariant morphism of locally Noetherian
schemes with group actions, when the pulled back module is coherent. -/
@[blueprint "coherent_linearization_equivariant_pullback"]
theorem CoherentLinearizationGeneral.exists_ofEquivariant
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)] [IsLocallyNoetherian X]
    {Y : Scheme} (pY : Y ⟶ S) [ModObj G (Over.mk pY)] [IsLocallyNoetherian Y]
    (E : X.Modules)
    (lin : CoherentLinearizationGeneral (G := G) p E)
    (j : Y ⟶ X) (hj : j ≫ p = pY)
    (hcoh : SheafOfModules.IsCoherent ((Scheme.Modules.pullback j).obj E))
    (Gj : (G ⊗ Over.mk pY).left ⟶ (G ⊗ Over.mk p).left)
    (hjA : (ModObj.smul (M := G) (X := Over.mk pY)).left ≫ j =
      Gj ≫ (ModObj.smul (M := G) (X := Over.mk p)).left)
    (hjQ : Gj ≫ (snd G (Over.mk p)).left =
      (snd G (Over.mk pY)).left ≫ j)
    (hjF : Gj ≫ (fst G (Over.mk p)).left =
      (fst G (Over.mk pY)).left) :
    ∃ lin' : CoherentLinearizationGeneral (G := G) pY
        ((Scheme.Modules.pullback j).obj E),
      let aY := (ModObj.smul (M := G) (X := Over.mk pY)).left
      let qY := (snd G (Over.mk pY)).left
      let aX := (ModObj.smul (M := G) (X := Over.mk p)).left
      let qX := (snd G (Over.mk p)).left
      let Φ : (Scheme.Modules.pullback aY).obj ((Scheme.Modules.pullback j).obj E) ⟶
          (Scheme.Modules.pullback qY).obj ((Scheme.Modules.pullback j).obj E) :=
        (Scheme.Modules.pullbackComp aY j).hom.app E ≫
          (Scheme.Modules.pullbackCongr hjA).hom.app E ≫
          (Scheme.Modules.pullbackComp Gj aX).inv.app E ≫
          (Scheme.Modules.pullback Gj).map lin.pullbackIso.hom ≫
          (Scheme.Modules.pullbackComp Gj qX).hom.app E ≫
          (Scheme.Modules.pullbackCongr hjQ).hom.app E ≫
          (Scheme.Modules.pullbackComp qY j).inv.app E
      lin'.pullbackIso.hom = Φ := by
  let Φ : (Scheme.Modules.pullback
        ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY)))).obj
          ((Scheme.Modules.pullback j).obj E) ≅
      (Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk pY)))).obj
        ((Scheme.Modules.pullback j).obj E) :=
    (Scheme.Modules.pullbackComp (ModObj.smul (M := G) (X := Over.mk pY)).left j).app
        E ≪≫
      (Scheme.Modules.pullbackCongr hjA).app E ≪≫
      (Scheme.Modules.pullbackComp Gj (ModObj.smul (M := G) (X := Over.mk p)).left).symm.app
        E ≪≫
      (Scheme.Modules.pullback Gj).mapIso lin.pullbackIso ≪≫
      (Scheme.Modules.pullbackComp Gj (snd G (Over.mk p)).left).app E ≪≫
      (Scheme.Modules.pullbackCongr hjQ).app E ≪≫
      (Scheme.Modules.pullbackComp (snd G (Over.mk pY)).left j).symm.app E
  have hΦhom : Φ.hom =
      (Scheme.Modules.pullbackComp (ModObj.smul (M := G) (X := Over.mk pY)).left j).hom.app
          E ≫
        (Scheme.Modules.pullbackCongr hjA).hom.app E ≫
        (Scheme.Modules.pullbackComp Gj (ModObj.smul (M := G) (X := Over.mk p)).left).inv.app
          E ≫
        (Scheme.Modules.pullback Gj).map lin.pullbackIso.hom ≫
        (Scheme.Modules.pullbackComp Gj (snd G (Over.mk p)).left).hom.app E ≫
        (Scheme.Modules.pullbackCongr hjQ).hom.app E ≫
        (Scheme.Modules.pullbackComp (snd G (Over.mk pY)).left j).inv.app E := rfl
  refine ⟨{ pullbackIso := Φ, isCoherent := hcoh, unit := ?_, cocycle := ?_ }, ?_⟩
  · exact pullbackUnitEq p pY E lin j hj Gj hjA hjQ Φ.hom hΦhom hjF
  · exact pullbackCocycleEq p pY E lin j hj Gj hjA hjQ Φ.hom hΦhom hjF Φ.hom HEq.rfl
  · exact hΦhom

/-- Pullback of a coherent linearization of an invertible sheaf along an
equivariant morphism of locally Noetherian schemes with group actions: the
pulled-back linearization's isomorphism is the composite of the
`pullbackComp`/`pullbackCongr` comparisons, the pullback of the original
isomorphism along `j` in the group factor, and the projection comparisons. -/
@[blueprint "hyperplane_linearization_pullback"]
theorem hyperplaneLinearization_pullback
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)] [IsLocallyNoetherian X]
    {Y : Scheme} (pY : Y ⟶ S) [ModObj G (Over.mk pY)] [IsLocallyNoetherian Y]
    (L : InvertibleSheaf X)
    (lin : CoherentLinearizationGeneral (G := G) p L.obj)
    (j : Y ⟶ X) (hj : j ≫ p = pY)
    (Gj : (G ⊗ Over.mk pY).left ⟶ (G ⊗ Over.mk p).left)
    (hjA : (ModObj.smul (M := G) (X := Over.mk pY)).left ≫ j =
      Gj ≫ (ModObj.smul (M := G) (X := Over.mk p)).left)
    (hjQ : Gj ≫ (snd G (Over.mk p)).left =
      (snd G (Over.mk pY)).left ≫ j)
    (hjF : Gj ≫ (fst G (Over.mk p)).left =
      (fst G (Over.mk pY)).left) :
    ∃ lin' : CoherentLinearizationGeneral (G := G) pY
        ((InvertibleSheaf.pullback j).obj L).obj,
      let aY := (ModObj.smul (M := G) (X := Over.mk pY)).left
      let qY := (snd G (Over.mk pY)).left
      let aX := (ModObj.smul (M := G) (X := Over.mk p)).left
      let qX := (snd G (Over.mk p)).left
      let Φ : (Scheme.Modules.pullback aY).obj ((Scheme.Modules.pullback j).obj L.obj) ⟶
          (Scheme.Modules.pullback qY).obj ((Scheme.Modules.pullback j).obj L.obj) :=
        (Scheme.Modules.pullbackComp aY j).hom.app L.obj ≫
          (Scheme.Modules.pullbackCongr hjA).hom.app L.obj ≫
          (Scheme.Modules.pullbackComp Gj aX).inv.app L.obj ≫
          (Scheme.Modules.pullback Gj).map lin.pullbackIso.hom ≫
          (Scheme.Modules.pullbackComp Gj qX).hom.app L.obj ≫
          (Scheme.Modules.pullbackCongr hjQ).hom.app L.obj ≫
          (Scheme.Modules.pullbackComp qY j).inv.app L.obj
      lin'.pullbackIso.hom = Φ := by
  have hcoh : SheafOfModules.IsCoherent ((Scheme.Modules.pullback j).obj L.obj) := by
    have h : SheafOfModules.IsCoherent ((InvertibleSheaf.pullback j).obj L).obj :=
      qc_finite_type_is_coherent_module _
    rwa [InvertibleSheaf.pullback_obj_obj] at h
  exact CoherentLinearizationGeneral.exists_ofEquivariant p pY L.obj lin j hj hcoh Gj
    hjA hjQ hjF

end HodgeAtoms
