module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.dual_linearization_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.hyperplane_identity_tail
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.final_dual_equivariance

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open scoped AlgebraicGeometry MonObj MonoidalCategory

namespace HodgeAtoms

local notation "pback" => Scheme.Modules.pullback

-- The linearization of the dual uses the inverse of the original action on sheaves.
local notation "dualMap[" f "," X "]" =>
  NatTrans.app (MonoidalClosed.pre f) (𝟙_ (Scheme.Modules X))

set_option backward.isDefEq.respectTransparency false in
/-- Transport of a dual linearization along a dual identification: for an invertible
sheaf `M` with a coherent linearization `linM` on a locally Noetherian scheme, and a
sheaf `K` identified with the dual of `M`, there is a coherent linearization of `K`
whose pullback isomorphism is compatible with `linM` under the pullback-dual
comparisons, exactly as in the final dual clause of
`exceptional_normal_equivariant_data`. -/
@[blueprint "dual_linearization_transport"]
theorem dualLinearizationTransport
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)] [IsLocallyNoetherian X]
    (M : InvertibleSheaf X)
    (linM : CoherentLinearizationGeneral (G := G) p M.obj)
    {K : X.Modules} (dK : K ≅ SheafOfModules.dual M.obj) :
    ∃ linK : CoherentLinearizationGeneral (G := G) p K,
      ((pback (ModObj.smul (M := G) (X := Over.mk p)).left).map dK.hom ≫
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj
              (ModObj.smul (M := G) (X := Over.mk p)).left
              ((InvertibleSheaf.toFiniteLocallyFree X).obj M).dual).symm ≪≫
            (Scheme.Modules.isFiniteLocallyFree (G ⊗ Over.mk p).left).ι.mapIso
              (FiniteLocallyFreeSheaf.pullbackDualIso
                (ModObj.smul (M := G) (X := Over.mk p)).left
                ((InvertibleSheaf.toFiniteLocallyFree X).obj M)) ≪≫
            eqToIso (congrArg SheafOfModules.dual
              (FiniteLocallyFreeSheaf.pullback_obj_obj
                (ModObj.smul (M := G) (X := Over.mk p)).left
                ((InvertibleSheaf.toFiniteLocallyFree X).obj M)))).hom) ≫
        dualMap[linM.pullbackIso.inv, (G ⊗ Over.mk p).left] =
      linK.pullbackIso.hom ≫
        (pback (snd G (Over.mk p)).left).map dK.hom ≫
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj
              (snd G (Over.mk p)).left
              ((InvertibleSheaf.toFiniteLocallyFree X).obj M).dual).symm ≪≫
            (Scheme.Modules.isFiniteLocallyFree (G ⊗ Over.mk p).left).ι.mapIso
              (FiniteLocallyFreeSheaf.pullbackDualIso
                (snd G (Over.mk p)).left
                ((InvertibleSheaf.toFiniteLocallyFree X).obj M)) ≪≫
            eqToIso (congrArg SheafOfModules.dual
              (FiniteLocallyFreeSheaf.pullback_obj_obj
                (snd G (Over.mk p)).left
                ((InvertibleSheaf.toFiniteLocallyFree X).obj M)))).hom := by
  obtain ⟨dl, hdl⟩ := dualLinearization_exists p M linM
  obtain ⟨linK, hlinK⟩ := CoherentLinearizationGeneral.exists_transport p dl
    (eqToIso (InvertibleSheaf.dual_obj M) ≪≫ dK.symm)
  have hdl2 : ((pback (ModObj.smul (M := G) (X := Over.mk p)).left).map
        (eqToHom (InvertibleSheaf.dual_obj M)) ≫
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj
            (ModObj.smul (M := G) (X := Over.mk p)).left
            ((InvertibleSheaf.toFiniteLocallyFree X).obj M).dual).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree (G ⊗ Over.mk p).left).ι.mapIso
            (FiniteLocallyFreeSheaf.pullbackDualIso
              (ModObj.smul (M := G) (X := Over.mk p)).left
              ((InvertibleSheaf.toFiniteLocallyFree X).obj M)) ≪≫
          eqToIso (congrArg SheafOfModules.dual
            (FiniteLocallyFreeSheaf.pullback_obj_obj
              (ModObj.smul (M := G) (X := Over.mk p)).left
              ((InvertibleSheaf.toFiniteLocallyFree X).obj M)))).hom) ≫
      dualMap[linM.pullbackIso.inv, (G ⊗ Over.mk p).left] =
    dl.pullbackIso.hom ≫
      ((pback (snd G (Over.mk p)).left).map
        (eqToHom (InvertibleSheaf.dual_obj M)) ≫
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj
            (snd G (Over.mk p)).left
            ((InvertibleSheaf.toFiniteLocallyFree X).obj M).dual).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree (G ⊗ Over.mk p).left).ι.mapIso
            (FiniteLocallyFreeSheaf.pullbackDualIso
              (snd G (Over.mk p)).left
              ((InvertibleSheaf.toFiniteLocallyFree X).obj M)) ≪≫
          eqToIso (congrArg SheafOfModules.dual
            (FiniteLocallyFreeSheaf.pullback_obj_obj
              (snd G (Over.mk p)).left
              ((InvertibleSheaf.toFiniteLocallyFree X).obj M)))).hom) := by
    rw [dualCompare_hom_eq, dualCompare_hom_eq]
    exact hdl
  have hh : eqToHom (InvertibleSheaf.dual_obj M).symm ≫
      eqToHom (InvertibleSheaf.dual_obj M) = 𝟙 (SheafOfModules.dual M.obj) := by
    rw [eqToHom_trans]
    exact eqToHom_refl _ _
  have h1 : ((eqToIso (InvertibleSheaf.dual_obj M) ≪≫ dK.symm).inv) ≫
      eqToHom (InvertibleSheaf.dual_obj M) = dK.hom := by
    rw [Iso.trans_inv, Iso.symm_inv, eqToIso.inv, Category.assoc, hh, Category.comp_id]
  have h2 : ((eqToIso (InvertibleSheaf.dual_obj M) ≪≫ dK.symm).hom) ≫ dK.hom =
      eqToHom (InvertibleSheaf.dual_obj M) := by
    rw [Iso.trans_hom, eqToIso.hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hmQ : (pback (snd G (Over.mk p)).left).map
        ((eqToIso (InvertibleSheaf.dual_obj M) ≪≫ dK.symm).hom) ≫
      (pback (snd G (Over.mk p)).left).map dK.hom =
      (pback (snd G (Over.mk p)).left).map (eqToHom (InvertibleSheaf.dual_obj M)) := by
    rw [← Functor.map_comp, h2]
  have hmA : (pback (ModObj.smul (M := G) (X := Over.mk p)).left).map
        ((eqToIso (InvertibleSheaf.dual_obj M) ≪≫ dK.symm).inv) ≫
      (pback (ModObj.smul (M := G) (X := Over.mk p)).left).map
        (eqToHom (InvertibleSheaf.dual_obj M)) =
      (pback (ModObj.smul (M := G) (X := Over.mk p)).left).map dK.hom := by
    rw [← Functor.map_comp, h1]
  refine ⟨linK, ?_⟩
  rw [hlinK]
  simp only [Category.assoc]
  rw [reassoc_of% hmQ, ← hdl2]
  simp only [Category.assoc]
  rw [reassoc_of% hmA]

set_option backward.isDefEq.respectTransparency false in
/-- The conjugated dual isomorphism intertwines the transported dual
linearizations: from the two comparison squares for `dK` and `dB` (in the
finite locally free pullback-dual form) and the intertwining square for an
isomorphism `iso`, the morphism `dK.hom ≫ dualMap[iso.inv] ≫ dB.inv` is an
isomorphism intertwining the linearizations of `K` and `B` — the final dual
clause of `exceptional_normal_equivariant_data`. -/
theorem dualIsoN_equivariant
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    (M A : InvertibleSheaf X)
    (linM : CoherentLinearizationGeneral (G := G) p M.obj)
    (linA : CoherentLinearizationGeneral (G := G) p A.obj)
    {K B : X.Modules}
    (dK : K ≅ SheafOfModules.dual M.obj) (dB : B ≅ SheafOfModules.dual A.obj)
    (linK : CoherentLinearizationGeneral (G := G) p K)
    (linB : CoherentLinearizationGeneral (G := G) p B)
    (hK : ((pback (ModObj.smul (M := G) (X := Over.mk p)).left).map dK.hom ≫
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj
              (ModObj.smul (M := G) (X := Over.mk p)).left
              ((InvertibleSheaf.toFiniteLocallyFree X).obj M).dual).symm ≪≫
            (Scheme.Modules.isFiniteLocallyFree (G ⊗ Over.mk p).left).ι.mapIso
              (FiniteLocallyFreeSheaf.pullbackDualIso
                (ModObj.smul (M := G) (X := Over.mk p)).left
                ((InvertibleSheaf.toFiniteLocallyFree X).obj M)) ≪≫
            eqToIso (congrArg SheafOfModules.dual
              (FiniteLocallyFreeSheaf.pullback_obj_obj
                (ModObj.smul (M := G) (X := Over.mk p)).left
                ((InvertibleSheaf.toFiniteLocallyFree X).obj M)))).hom) ≫
        dualMap[linM.pullbackIso.inv, (G ⊗ Over.mk p).left] =
      linK.pullbackIso.hom ≫
        (pback (snd G (Over.mk p)).left).map dK.hom ≫
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj
              (snd G (Over.mk p)).left
              ((InvertibleSheaf.toFiniteLocallyFree X).obj M).dual).symm ≪≫
            (Scheme.Modules.isFiniteLocallyFree (G ⊗ Over.mk p).left).ι.mapIso
              (FiniteLocallyFreeSheaf.pullbackDualIso
                (snd G (Over.mk p)).left
                ((InvertibleSheaf.toFiniteLocallyFree X).obj M)) ≪≫
            eqToIso (congrArg SheafOfModules.dual
              (FiniteLocallyFreeSheaf.pullback_obj_obj
                (snd G (Over.mk p)).left
                ((InvertibleSheaf.toFiniteLocallyFree X).obj M)))).hom)
    (hB : ((pback (ModObj.smul (M := G) (X := Over.mk p)).left).map dB.hom ≫
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj
              (ModObj.smul (M := G) (X := Over.mk p)).left
              ((InvertibleSheaf.toFiniteLocallyFree X).obj A).dual).symm ≪≫
            (Scheme.Modules.isFiniteLocallyFree (G ⊗ Over.mk p).left).ι.mapIso
              (FiniteLocallyFreeSheaf.pullbackDualIso
                (ModObj.smul (M := G) (X := Over.mk p)).left
                ((InvertibleSheaf.toFiniteLocallyFree X).obj A)) ≪≫
            eqToIso (congrArg SheafOfModules.dual
              (FiniteLocallyFreeSheaf.pullback_obj_obj
                (ModObj.smul (M := G) (X := Over.mk p)).left
                ((InvertibleSheaf.toFiniteLocallyFree X).obj A)))).hom) ≫
        dualMap[linA.pullbackIso.inv, (G ⊗ Over.mk p).left] =
      linB.pullbackIso.hom ≫
        (pback (snd G (Over.mk p)).left).map dB.hom ≫
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj
              (snd G (Over.mk p)).left
              ((InvertibleSheaf.toFiniteLocallyFree X).obj A).dual).symm ≪≫
            (Scheme.Modules.isFiniteLocallyFree (G ⊗ Over.mk p).left).ι.mapIso
              (FiniteLocallyFreeSheaf.pullbackDualIso
                (snd G (Over.mk p)).left
                ((InvertibleSheaf.toFiniteLocallyFree X).obj A)) ≪≫
            eqToIso (congrArg SheafOfModules.dual
              (FiniteLocallyFreeSheaf.pullback_obj_obj
                (snd G (Over.mk p)).left
                ((InvertibleSheaf.toFiniteLocallyFree X).obj A)))).hom)
    (iso : M.obj ≅ A.obj)
    (hiso : (pback (ModObj.smul (M := G) (X := Over.mk p)).left).map iso.hom ≫
        linA.pullbackIso.hom =
      linM.pullbackIso.hom ≫ (pback (snd G (Over.mk p)).left).map iso.hom) :
    IsIso (dK.hom ≫ dualMap[iso.inv, X] ≫ dB.inv) ∧
      (pback (ModObj.smul (M := G) (X := Over.mk p)).left).map
          (dK.hom ≫ dualMap[iso.inv, X] ≫ dB.inv) ≫
        linB.pullbackIso.hom =
      linK.pullbackIso.hom ≫
        (pback (snd G (Over.mk p)).left).map
          (dK.hom ≫ dualMap[iso.inv, X] ≫ dB.inv) := by
  have hDC : ∀ {U V : Scheme} (f : U ⟶ V) (Q : InvertibleSheaf V),
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f
            ((InvertibleSheaf.toFiniteLocallyFree V).obj Q).dual).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree U).ι.mapIso
            (FiniteLocallyFreeSheaf.pullbackDualIso f
              ((InvertibleSheaf.toFiniteLocallyFree V).obj Q)) ≪≫
          eqToIso (congrArg SheafOfModules.dual
            (FiniteLocallyFreeSheaf.pullback_obj_obj f
              ((InvertibleSheaf.toFiniteLocallyFree V).obj Q)))).hom =
        (pullbackDualCompare f Q).hom := by
    intro U V f Q
    rw [pullbackDualCompare_hom]
    simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, ObjectProperty.ι_map]
  have hK' : ((pback (ModObj.smul (M := G) (X := Over.mk p)).left).map dK.hom ≫
        (pullbackDualCompare (ModObj.smul (M := G) (X := Over.mk p)).left M).hom) ≫
      dualMap[linM.pullbackIso.inv, (G ⊗ Over.mk p).left] =
    linK.pullbackIso.hom ≫
      (pback (snd G (Over.mk p)).left).map dK.hom ≫
        (pullbackDualCompare (snd G (Over.mk p)).left M).hom := by
    rw [← hDC (ModObj.smul (M := G) (X := Over.mk p)).left M,
      ← hDC (snd G (Over.mk p)).left M]
    exact hK
  have hB' : ((pback (ModObj.smul (M := G) (X := Over.mk p)).left).map dB.hom ≫
        (pullbackDualCompare (ModObj.smul (M := G) (X := Over.mk p)).left A).hom) ≫
      dualMap[linA.pullbackIso.inv, (G ⊗ Over.mk p).left] =
    linB.pullbackIso.hom ≫
      (pback (snd G (Over.mk p)).left).map dB.hom ≫
        (pullbackDualCompare (snd G (Over.mk p)).left A).hom := by
    rw [← hDC (ModObj.smul (M := G) (X := Over.mk p)).left A,
      ← hDC (snd G (Over.mk p)).left A]
    exact hB
  exact equivariantExceptionalNormalLineFinalDual
    (ModObj.smul (M := G) (X := Over.mk p)).left (snd G (Over.mk p)).left
    M A K B dK dB iso linM.pullbackIso linA.pullbackIso
    linK.pullbackIso linB.pullbackIso hiso hK' hB'

end HodgeAtoms
