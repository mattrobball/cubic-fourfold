module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Modules.IdealSheaf
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.FittingIdeal
public import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Cokernel
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

universe u

variable {X : Scheme.{u}} {d : ℕ}

/-- Sheaf lemma C: for locally free sheaves `E`, `F` of rank `d` on a scheme
`X` and a map `u : E → F` whose cokernel has zeroth Fitting ideal sheaf equal
to an ideal sheaf `J` whose module is the invertible sheaf `L`, the determinant
of `E` is the tensor product of `L` with the determinant of `F`. -/
theorem determinant_obj_iso_tensorProduct_of_fittingIdeal_cokernel_eq
    (E F : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X d)
    (u : E.obj.obj ⟶ F.obj.obj) (J : X.IdealSheafData)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (hL : L.obj ≅ J.toModules)
    [HasCokernel u] (M : X.Modules) [M.IsQuasicoherent]
    (hcok : M ≅ cokernel u)
    (hfin : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, (U : X.Opens)))
    (hfit : AlgebraicGeometry.Scheme.Modules.fittingIdeal M hfin 0 = J) :
    Nonempty ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant X d).obj E ≅
      TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L
        ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant X d).obj F)) := by
  classical
  -- Abbreviations.
  let dE := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant X d).obj E
  let dF := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant X d).obj F
  let Λ : X.Modules ⥤ X.Modules :=
    (SheafOfModules.exteriorPower (Scheme.sheaf X) d : Scheme.Modules X ⥤ Scheme.Modules X)
  let g : dE.obj ⟶ dF.obj :=
    (eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant_obj_obj E)).hom ≫
      Λ.map u ≫
      (eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant_obj_obj F)).inv
  have hstep : (Λ.map u ≫
        (eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant_obj_obj F)).inv) ≫
        (eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant_obj_obj F)).hom =
      Λ.map u :=
    (Category.assoc _ _ _).trans
      ((congrArg (Λ.map u ≫ ·)
        (Iso.inv_hom_id
          (eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant_obj_obj F)))).trans
        (Category.comp_id _))
  have hsq : g ≫
        (eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant_obj_obj F)).hom =
      (eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant_obj_obj E)).hom ≫
        Λ.map u :=
    (Category.assoc _ _ _).trans (congrArg
      ((eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant_obj_obj E)).hom ≫ ·)
      hstep)
  -- Step 1: the Fitting ideal of the cokernel of the top exterior power.
  have hΛ : (cokernel (Λ.map u)).fittingIdeal
        (fun U => Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) 0 =
      (cokernel u).fittingIdeal
        (fun U => Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) 0 :=
    Scheme.Modules.fittingIdeal_zero_cokernel_exteriorPower_top (E := E.obj) (F := F.obj) u
      (fun x => E.rank_apply x) (fun x => F.rank_apply x)
  -- Step 2: transfer the given Fitting ideal of `M`.
  have hbase : (cokernel u).fittingIdeal
        (fun U => Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) 0 = J := by
    have h1 : M.fittingIdeal hfin 0 = (cokernel u).fittingIdeal
        (fun U => Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) 0 := by
      simpa using Scheme.Modules.fittingIdeal_congr hfin hcok 0
    exact h1.symm.trans hfit
  -- Step 3: the image ideal sheaf of the twisted map is `J`.
  let P := TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct dE
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual dF)
  let ψ : P.obj ⟶ (show X.Modules from 𝟙_ X.Modules) :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.twistedToUnit dE dF g
  haveI hq : (cokernel (Λ.map u)).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_cokernel (Λ.map u)
  haveI hft : (cokernel (Λ.map u)).IsFiniteType :=
    Scheme.Modules.isFiniteType_cokernel (Λ.map u)
  have hg : (cokernel g).fittingIdeal
        (fun U => Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) 0 =
      (cokernel (Λ.map u)).fittingIdeal
        (fun U => Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) 0 :=
    Scheme.Modules.fittingIdeal_cokernel_congr
      (eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant_obj_obj E))
      (eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant_obj_obj F)) hsq 0
  have himage : ψ.imageIdealSheaf = J := by
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.imageIdealSheaf_twistedToUnit]
    exact hg.trans (hΛ.trans hbase)
  -- Step 4: `P` is isomorphic to `J.sheaf`, hence to `L`.
  haveI hJinv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X J.sheaf :=
    ObjectProperty.prop_of_iso (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X)
      (HodgeAtoms.sheafToModulesIso J).symm
      (ObjectProperty.prop_of_iso (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X)
        hL (inferInstance : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L.obj))
  haveI hPinv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X P.obj := P.property
  haveI hIinv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
      ψ.imageIdealSheaf.sheaf :=
    ObjectProperty.prop_of_iso (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X)
      (eqToIso (congrArg AlgebraicGeometry.Scheme.IdealSheafData.sheaf himage).symm) hJinv
  haveI hepi : Epi ψ.toImageIdealSheaf := inferInstance
  haveI hiso : IsIso ψ.toImageIdealSheaf :=
    Scheme.Modules.Hom.isIso_of_epi_of_isInvertible ψ.toImageIdealSheaf
  let eJ : P.obj ≅ J.sheaf :=
    asIso ψ.toImageIdealSheaf ≪≫
      eqToIso (congrArg AlgebraicGeometry.Scheme.IdealSheafData.sheaf himage)
  let eM : P.obj ≅ L.obj := eJ ≪≫ (HodgeAtoms.sheafToModulesIso J) ≪≫ hL.symm
  let eInv : P ≅ L := ObjectProperty.isoMk
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X) eM
  -- Step 5: cancel the dual factor.
  have hP : P ≅ dE ⊗ TauCeti.AlgebraicGeometry.InvertibleSheaf.dual dF :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductIsoTensor _ _
  have hee : dF ⊗ TauCeti.AlgebraicGeometry.InvertibleSheaf.dual dF ≅
      𝟙_ (TauCeti.AlgebraicGeometry.InvertibleSheaf X) :=
    ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X)
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.evaluationDualIso dF)
  refine ⟨?_⟩
  calc
    dE ≅ dE ⊗ 𝟙_ (TauCeti.AlgebraicGeometry.InvertibleSheaf X) := (ρ_ dE).symm
    _ ≅ dE ⊗ (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual dF ⊗ dF) :=
        whiskerLeftIso dE (hee.symm ≪≫ (β_ dF (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual dF)))
    _ ≅ (dE ⊗ TauCeti.AlgebraicGeometry.InvertibleSheaf.dual dF) ⊗ dF :=
        (α_ dE (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual dF) dF).symm
    _ ≅ P ⊗ dF := hP.symm ⊗ᵢ Iso.refl dF
    _ ≅ L ⊗ dF := eInv ⊗ᵢ Iso.refl dF
    _ ≅ TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L dF :=
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductIsoTensor L dF).symm

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
