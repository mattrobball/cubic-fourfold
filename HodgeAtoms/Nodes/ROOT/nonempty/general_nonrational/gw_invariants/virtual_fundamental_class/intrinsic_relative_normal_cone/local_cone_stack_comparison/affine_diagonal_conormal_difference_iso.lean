module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import StacksFrontier.AlgebraicGeometry.Assembly.Basic
import StacksFrontier.AlgebraicGeometry.Conormal.IdealSheafDataComparison
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.MapDifferenceDiagonalSheaf
import StacksFrontier.AlgebraicGeometry.CartierConormal.Basic
import StacksFrontier.AlgebraicGeometry.Conormal.QuotientFactorizationGlue
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.RelativeFrobenius
import StacksFrontier.AlgebraicGeometry.Thickenings.UniversalConormalGenerators
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraConstruction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- For an affine scheme over `Spec R`, the relative differentials are isomorphic to the conormal
sheaf of the relative diagonal, and under the isomorphism the global differential `d a` maps to
the pullback along the diagonal of the canonical generator of the diagonal ideal indexed by `a`
(whenever it exists). -/
@[blueprint "affine_diagonal_conormal_difference_iso"]
theorem affineDiagonalConormalDifferenceIso
    (R : CommRingCat.{u}) {W : Scheme.{u}} [IsAffine W] (s : W ⟶ Spec R) :
    letI : W.Over (Spec R) := ⟨s⟩
    let D := W.relativeDifferentials R
    let diagonal := pullback.diagonal s
    ∃ eDiagonal : D ≅ diagonal.conormal.obj,
      ∀ (a : Γ(W, ⊤)) (z : Γ(diagonal.ker.sheaf, ⊤)),
        diagonal.ker.sheafι.app ⊤ z =
          (pullback.snd s s).appTop a - (pullback.fst s s).appTop a →
        eDiagonal.hom.app ⊤ ((W.universalDerivation R).d a) =
          Scheme.Modules.Hom.app diagonal.conormalObjIsoPullbackKer.inv ⊤
            (diagonal.pullbackSectionsLE diagonal.ker.sheaf ⊤ ⊤ (by simp) z) := by
  letI : W.Over (Spec R) := ⟨s⟩
  show ∃ eDiagonal : W.relativeDifferentials R ≅ (pullback.diagonal s).conormal.obj,
      ∀ (a : Γ(W, ⊤)) (z : Γ((pullback.diagonal s).ker.sheaf, ⊤)),
        (pullback.diagonal s).ker.sheafι.app ⊤ z =
          (pullback.snd s s).appTop a - (pullback.fst s s).appTop a →
        eDiagonal.hom.app ⊤ ((W.universalDerivation R).d a) =
          Scheme.Modules.Hom.app (pullback.diagonal s).conormalObjIsoPullbackKer.inv ⊤
            ((pullback.diagonal s).pullbackSectionsLE (pullback.diagonal s).ker.sheaf ⊤ ⊤
              (by simp) z)
  haveI : IsClosedImmersion (pullback.diagonal s) := inferInstance
  haveI : QuasiCompact (pullback.diagonal s) := inferInstance
  -- Bridge 1: `Ω_{W/R} ≅ Ω_{W/Spec R}` (Hom-relative differentials).
  obtain ⟨ePair, hePair⟩ :=
    HodgeAtoms.schemeDifferentialPair_overSpec_iso_relativeDifferentials W s rfl
  set α := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} s.base).homEquiv
      (Spec R).sheaf W.sheaf).symm ⟨s.c⟩ with hα
  have hαeq : α = Stacks.AlgebraicGeometry.inverseImageStructureMap s := rfl
  -- The map pair → Hom-relative, from the pair universal property.
  let fP : (HodgeAtoms.schemeDifferentialPair s).1 ⟶
      Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials s :=
    (Equiv.ofBijective _ (HodgeAtoms.sheafDifferentialPair_universal α
      (show W.Modules from Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials s))).symm
      (show PresheafOfModulesOfCommRing.Derivation'
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials s).val α.hom from
        Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation s)
  have hfP : (HodgeAtoms.schemeDifferentialPair s).2.postcomp fP.val =
      (show PresheafOfModulesOfCommRing.Derivation'
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials s).val α.hom from
        Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation s) :=
    Equiv.ofBijective_apply_symm_apply
      (fun g : (HodgeAtoms.schemeDifferentialPair s).1 ⟶
        Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials s =>
        (HodgeAtoms.schemeDifferentialPair s).2.postcomp g.val)
      (HodgeAtoms.sheafDifferentialPair_universal α
        (show W.Modules from Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials s))
      (show PresheafOfModulesOfCommRing.Derivation'
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials s).val α.hom from
        Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation s)
  -- The map Hom-relative → pair, from the Stacks universal property.
  obtain ⟨gP, hgP, -⟩ := Stacks.AlgebraicGeometry.Scheme.Hom.existsUnique_hom_relativeDifferentials s
    (show W.Modules from (HodgeAtoms.schemeDifferentialPair s).1)
    (show Stacks.AlgebraicGeometry.SheafOfModules.SheafDerivation
        (Stacks.AlgebraicGeometry.inverseImageStructureMap s)
        (show W.Modules from (HodgeAtoms.schemeDifferentialPair s).1) from
      (HodgeAtoms.schemeDifferentialPair s).2)
  have hd1 : ∀ (U : (TopologicalSpace.Opens W)ᵒᵖ) (b : Γ(W, U.unop)),
      fP.val.app U ((HodgeAtoms.schemeDifferentialPair s).2.d (X := U) b) =
        (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation s).d (X := U) b := by
    intro U b
    have h := PresheafOfModulesOfCommRing.Derivation.congr_d hfP b
    simpa using h
  have hd2 : ∀ (U : (TopologicalSpace.Opens W)ᵒᵖ) (b : Γ(W, U.unop)),
      gP.val.app U ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation s).d (X := U) b) =
        (HodgeAtoms.schemeDifferentialPair s).2.d (X := U) b := by
    intro U b
    have h := PresheafOfModulesOfCommRing.Derivation.congr_d hgP b
    simpa using h
  have hfg : fP ≫ gP = 𝟙 _ := by
    apply (HodgeAtoms.sheafDifferentialPair_universal α
      (show W.Modules from (HodgeAtoms.schemeDifferentialPair s).1)).injective
    show (HodgeAtoms.schemeDifferentialPair s).2.postcomp ((fP ≫ gP).val) =
      (HodgeAtoms.schemeDifferentialPair s).2.postcomp (((𝟙 _) :
        (HodgeAtoms.schemeDifferentialPair s).1 ⟶ (HodgeAtoms.schemeDifferentialPair s).1).val)
    have hv : (fP ≫ gP).val = fP.val ≫ gP.val := rfl
    rw [hv, PresheafOfModulesOfCommRing.Derivation.postcomp_comp]
    ext U b
    change gP.val.app U (fP.val.app U ((HodgeAtoms.schemeDifferentialPair s).2.d b)) =
      (HodgeAtoms.schemeDifferentialPair s).2.d b
    rw [hd1 U b, hd2 U b]
  have hgf : gP ≫ fP = 𝟙 _ := by
    apply Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials_hom_ext
    intro U b
    change fP.val.app (Opposite.op U)
        (gP.val.app (Opposite.op U) ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation s).d b)) =
      (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation s).d b
    rw [hd2 (Opposite.op U) b, hd1 (Opposite.op U) b]
  -- Bridge 1 assembled: `Ω_{W/R} ≅ Ω_{W/Spec R}`, carrying `d` to `d`.
  let isoRD : W.relativeDifferentials R ≅
      Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials s :=
    ePair.symm ≪≫ { hom := fP, inv := gP, hom_inv_id := hfg, inv_hom_id := hgf }
  have hRD : ∀ (U : (TopologicalSpace.Opens W)ᵒᵖ) (b : Γ(W, U.unop)),
      isoRD.hom.val.app U ((W.universalDerivation R).d (X := U) b) =
        (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation s).d (X := U) b := by
    intro U b
    have h1 : ePair.inv.val.app U ((W.universalDerivation R).d (X := U) b) =
        (HodgeAtoms.schemeDifferentialPair s).2.d (X := U) b := by
      have h := hePair U b
      have h3 : ePair.inv.val.app U
          (ePair.hom.val.app U ((HodgeAtoms.schemeDifferentialPair s).2.d (X := U) b)) =
          (HodgeAtoms.schemeDifferentialPair s).2.d (X := U) b :=
        Stacks.SheafOfModules.iso_inv_hom_app_apply ePair U _
      rw [← h]
      exact h3
    calc isoRD.hom.val.app U ((W.universalDerivation R).d (X := U) b)
        = fP.val.app U (ePair.inv.val.app U ((W.universalDerivation R).d (X := U) b)) := rfl
      _ = fP.val.app U ((HodgeAtoms.schemeDifferentialPair s).2.d (X := U) b) := by rw [h1]
      _ = (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation s).d (X := U) b :=
          hd1 U b
  -- Bridge 2: Stacks conormal sheaf ≅ TauCeti conormal object, via `Δ^* ℐ_Δ`.
  -- First identify `ker Δ.sheaf ≅ ℐ_Δ` (Stacks ideal sheaf), via the two inclusions into `𝒪`.
  have hΔapp : ∀ (U : (pullback s s).Opens) (x : Γ(pullback s s, U)),
      ((pullback.diagonal s).app U).hom x =
        ((pullback.diagonal s).toImage.app ((pullback.diagonal s).ker.subschemeι ⁻¹ᵁ U)).hom
          (((pullback.diagonal s).ker.subschemeι.app U).hom x) := by
    intro U x
    have heq : (pullback.diagonal s) ⁻¹ᵁ U =
        (pullback.diagonal s).toImage ⁻¹ᵁ
          ((pullback.diagonal s).ker.subschemeι ⁻¹ᵁ U) := by
      conv_lhs => rw [← (pullback.diagonal s).toImage_imageι]
      exact AlgebraicGeometry.Scheme.Hom.comp_preimage _ _ _
    have hle : (pullback.diagonal s) ⁻¹ᵁ U ≤
        (pullback.diagonal s).toImage ⁻¹ᵁ
          ((pullback.diagonal s).ker.subschemeι ⁻¹ᵁ U) :=
      le_of_eq heq
    have hcomp := DFunLike.congr_fun (congrArg (fun φ => ConcreteCategory.hom φ)
      (AlgebraicGeometry.Scheme.Hom.appLE_comp_appLE (pullback.diagonal s).toImage
        (pullback.diagonal s).ker.subschemeι U
        ((pullback.diagonal s).ker.subschemeι ⁻¹ᵁ U) ((pullback.diagonal s) ⁻¹ᵁ U)
        le_rfl hle)) x
    have hmorph : ((pullback.diagonal s).toImage ≫
          (pullback.diagonal s).ker.subschemeι).appLE U ((pullback.diagonal s) ⁻¹ᵁ U)
          (hle.trans ((TopologicalSpace.Opens.map
            (pullback.diagonal s).toImage.base).map (homOfLE le_rfl)).le) =
        (pullback.diagonal s).appLE U ((pullback.diagonal s) ⁻¹ᵁ U) le_rfl :=
      Stacks.Conormal.appLE_eq_of_eq (pullback.diagonal s).toImage_imageι U _ _ _
    rw [hmorph] at hcomp
    rw [← Stacks.AlgebraicGeometry.Scheme.Hom.appLE_preimage_self,
      ← Stacks.AlgebraicGeometry.Scheme.Hom.appLE_preimage_self
        (pullback.diagonal s).ker.subschemeι U, ← hcomp]
    exact DFunLike.congr_fun (congrArg (fun φ => ConcreteCategory.hom φ)
      (Stacks.AlgebraicGeometry.Scheme.Hom.appLE_preimage_self
        (pullback.diagonal s).toImage
        ((pullback.diagonal s).ker.subschemeι ⁻¹ᵁ U)))
      (((pullback.diagonal s).ker.subschemeι.appLE U
        ((pullback.diagonal s).ker.subschemeι ⁻¹ᵁ U) le_rfl).hom x)
  have hA : ∀ (U : (pullback s s).Opens) (t : Γ((pullback.diagonal s).ker.sheaf, U)),
      ((pullback.diagonal s).app U).hom
        ((pullback.diagonal s).ker.sheafι.app U t) = 0 := by
    intro U t
    rw [hΔapp, (pullback.diagonal s).ker.subschemeι_app_sheafι_app]
    exact map_zero _
  have hB : ∀ (U : (pullback s s).Opens)
      (t : Γ(Stacks.ClosedImmersion.idealSheaf
        (pullback.diagonal s).toLRSHom.toShHom, U)),
      AlgebraicGeometry.Scheme.Modules.Hom.app
          (Stacks.ClosedImmersion.idealSheafι
            (pullback.diagonal s).toLRSHom.toShHom) U t ∈
        (pullback.diagonal s).ker.sections U := by
    intro U t
    rw [AlgebraicGeometry.Scheme.IdealSheafData.mem_sections_iff]
    have hker : ((pullback.diagonal s).app U).hom
        (AlgebraicGeometry.Scheme.Modules.Hom.app
          (Stacks.ClosedImmersion.idealSheafι
            (pullback.diagonal s).toLRSHom.toShHom) U t) = 0 := by
      have h := Stacks.SheafOfModules.hom_congr_app_apply
        (kernel.condition (Stacks.RingedSpaceModuleAdjunction.structureSheafModuleHom
          (pullback.diagonal s).toLRSHom.toShHom)) (Opposite.op U) t
      change (Stacks.RingedSpaceModuleAdjunction.structureSheafModuleHom
          (pullback.diagonal s).toLRSHom.toShHom).val.app (Opposite.op U)
        ((Stacks.ClosedImmersion.idealSheafι
          (pullback.diagonal s).toLRSHom.toShHom).val.app (Opposite.op U) t) = 0 at h
      rw [Stacks.Immersion.structureSheafModuleHom_val_app] at h
      exact h
    have hinj : Function.Injective ((pullback.diagonal s).toImage.app
        ((pullback.diagonal s).ker.subschemeι ⁻¹ᵁ U)).hom :=
      (ConcreteCategory.bijective_of_isIso _).injective
    apply hinj
    rw [← hΔapp, hker]
    exact (map_zero _).symm
  let ψhom : (pullback.diagonal s).ker.sheaf ⟶
      Stacks.ClosedImmersion.idealSheaf (pullback.diagonal s).toLRSHom.toShHom :=
    kernel.lift (Stacks.RingedSpaceModuleAdjunction.structureSheafModuleHom
      (pullback.diagonal s).toLRSHom.toShHom) (pullback.diagonal s).ker.sheafι (by
      ext U t
      change ((pullback.diagonal s).app U.unop).hom
        ((pullback.diagonal s).ker.sheafι.app U.unop t) = 0
      exact hA U.unop t)
  let ψinv : Stacks.ClosedImmersion.idealSheaf
        (pullback.diagonal s).toLRSHom.toShHom ⟶
      (pullback.diagonal s).ker.sheaf :=
    (pullback.diagonal s).ker.sheafLift (Stacks.ClosedImmersion.idealSheafι
      (pullback.diagonal s).toLRSHom.toShHom) hB
  have hψhomι : ψhom ≫ Stacks.ClosedImmersion.idealSheafι
        (pullback.diagonal s).toLRSHom.toShHom =
      (pullback.diagonal s).ker.sheafι :=
    kernel.lift_ι _ _ _
  have hψinvι : ψinv ≫ (pullback.diagonal s).ker.sheafι =
      Stacks.ClosedImmersion.idealSheafι (pullback.diagonal s).toLRSHom.toShHom :=
    (pullback.diagonal s).ker.sheafLift_ι _ _
  let ψ : (pullback.diagonal s).ker.sheaf ≅
      Stacks.ClosedImmersion.idealSheaf (pullback.diagonal s).toLRSHom.toShHom :=
    { hom := ψhom
      inv := ψinv
      hom_inv_id := by
        apply (CategoryTheory.cancel_mono (pullback.diagonal s).ker.sheafι).mp
        rw [Category.assoc, hψinvι, hψhomι, Category.id_comp]
      inv_hom_id := by
        apply (CategoryTheory.cancel_mono (Stacks.ClosedImmersion.idealSheafι
          (pullback.diagonal s).toLRSHom.toShHom)).mp
        rw [Category.assoc, hψhomι, hψinvι, Category.id_comp] }
  have hψ : ψ.hom ≫ Stacks.ClosedImmersion.idealSheafι
        (pullback.diagonal s).toLRSHom.toShHom =
      (pullback.diagonal s).ker.sheafι :=
    hψhomι
  let bridge2 : Stacks.Conormal.conormalSheaf (pullback.diagonal s) ≅
      (pullback.diagonal s).conormal.obj :=
    Stacks.CartierConormal.conormalSheafIsoPullbackSelf _ ≪≫
      (AlgebraicGeometry.Scheme.Modules.pullback (pullback.diagonal s)).mapIso ψ.symm ≪≫
      (pullback.diagonal s).conormalObjIsoPullbackKer.symm
  refine ⟨isoRD ≪≫ Stacks.Tag08S2Assembly.relativeDifferentialsIsoDiagonalConormal s ≪≫
    bridge2, ?_⟩
  intro a z hz
  change (isoRD ≪≫ Stacks.Tag08S2Assembly.relativeDifferentialsIsoDiagonalConormal s ≪≫
      bridge2).hom.val.app (Opposite.op ⊤) ((W.universalDerivation R).d a) =
    (pullback.diagonal s).conormalObjIsoPullbackKer.inv.val.app (Opposite.op ⊤)
      ((pullback.diagonal s).pullbackSectionsLE (pullback.diagonal s).ker.sheaf ⊤ ⊤
        (by simp) z)
  have hη : (isoRD ≪≫ Stacks.Tag08S2Assembly.relativeDifferentialsIsoDiagonalConormal s ≪≫
        bridge2).hom.val.app (Opposite.op ⊤) ((W.universalDerivation R).d a) =
      bridge2.hom.val.app (Opposite.op ⊤)
        (Stacks.Conormal.conormalClass (pullback.diagonal s)
          (Stacks.Diagonal.prodOpen s ⊤)
          (Stacks.Diagonal.le_diagonal_preimage_prodOpen s ⊤)
          (Stacks.Diagonal.diffSection s ⊤ a)
          (Stacks.Diagonal.app_diffSection s ⊤ a)) := by
    calc (isoRD ≪≫ Stacks.Tag08S2Assembly.relativeDifferentialsIsoDiagonalConormal s ≪≫
          bridge2).hom.val.app (Opposite.op ⊤) ((W.universalDerivation R).d a)
        = bridge2.hom.val.app (Opposite.op ⊤)
            ((Stacks.Tag08S2Assembly.relativeDifferentialsIsoDiagonalConormal s).hom.val.app
              (Opposite.op ⊤) (isoRD.hom.val.app (Opposite.op ⊤) ((W.universalDerivation R).d a))) := rfl
      _ = bridge2.hom.val.app (Opposite.op ⊤)
            ((Stacks.Tag08S2Assembly.relativeDifferentialsIsoDiagonalConormal s).hom.val.app
              (Opposite.op ⊤)
                ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation s).d a)) := by
          rw [hRD (Opposite.op ⊤) a]
      _ = bridge2.hom.val.app (Opposite.op ⊤)
            (Stacks.Conormal.conormalClass (pullback.diagonal s)
              (Stacks.Diagonal.prodOpen s ⊤)
              (Stacks.Diagonal.le_diagonal_preimage_prodOpen s ⊤)
              (Stacks.Diagonal.diffSection s ⊤ a)
              (Stacks.Diagonal.app_diffSection s ⊤ a)) := by
          rw [Stacks.Thickenings.relativeDifferentialsIsoDiagonalConormal_hom_d]
  rw [hη]
  -- The conormal class of the difference, transported to `conormal.obj`.
  have hprod : Stacks.Diagonal.prodOpen s ⊤ = ⊤ := by
    simp [Stacks.Diagonal.prodOpen]
  let w : Γ((pullback.diagonal s).ker.sheaf, Stacks.Diagonal.prodOpen s ⊤) :=
    (pullback.diagonal s).ker.sheaf.presheaf.map (homOfLE le_top).op z
  let y := ψ.hom.val.app (Opposite.op (Stacks.Diagonal.prodOpen s ⊤)) w
  have hy : (Stacks.ClosedImmersion.idealSheafι
        (pullback.diagonal s).toLRSHom.toShHom).val.app
        (Opposite.op (Stacks.Diagonal.prodOpen s ⊤)) y =
      Stacks.Diagonal.diffSection s ⊤ a := by
    calc (Stacks.ClosedImmersion.idealSheafι
          (pullback.diagonal s).toLRSHom.toShHom).val.app
          (Opposite.op (Stacks.Diagonal.prodOpen s ⊤)) y
        = (pullback.diagonal s).ker.sheafι.val.app
            (Opposite.op (Stacks.Diagonal.prodOpen s ⊤)) w :=
          Stacks.SheafOfModules.hom_congr_app_apply hψ _ w
      _ = (pullback s s).presheaf.map (homOfLE le_top).op
            ((pullback.diagonal s).ker.sheafι.app ⊤ z) :=
          (pullback.diagonal s).ker.sheafι_app_map (homOfLE le_top) z
      _ = (pullback s s).presheaf.map (homOfLE le_top).op
            ((pullback.snd s s).appTop a - (pullback.fst s s).appTop a) := by rw [hz]
      _ = Stacks.Diagonal.diffSection s ⊤ a := by
          simp [Stacks.Diagonal.diffSection, AlgebraicGeometry.Scheme.Hom.appLE, map_sub]
  have hclass : Stacks.Conormal.conormalClass (pullback.diagonal s)
        (Stacks.Diagonal.prodOpen s ⊤)
        (Stacks.Diagonal.le_diagonal_preimage_prodOpen s ⊤)
        (Stacks.Diagonal.diffSection s ⊤ a)
        (Stacks.Diagonal.app_diffSection s ⊤ a) =
      (Stacks.Conormal.conormalSheaf (pullback.diagonal s)).val.map
        (homOfLE (Stacks.Diagonal.le_diagonal_preimage_prodOpen s ⊤)).op
        ((Stacks.Immersion.canonicalConormalQuotientMap
          (pullback.diagonal s)).val.app
          (Opposite.op (Stacks.Diagonal.prodOpen s ⊤)) y) :=
    Stacks.Conormal.conormalClass_eq_canonicalConormalQuotientMap _ _ _ _ _ y hy
  calc bridge2.hom.val.app (Opposite.op ⊤)
        (Stacks.Conormal.conormalClass (pullback.diagonal s)
          (Stacks.Diagonal.prodOpen s ⊤)
          (Stacks.Diagonal.le_diagonal_preimage_prodOpen s ⊤)
          (Stacks.Diagonal.diffSection s ⊤ a)
          (Stacks.Diagonal.app_diffSection s ⊤ a))
      = bridge2.hom.val.app (Opposite.op ⊤)
          ((Stacks.Conormal.conormalSheaf (pullback.diagonal s)).val.map
            (homOfLE (Stacks.Diagonal.le_diagonal_preimage_prodOpen s ⊤)).op
            ((Stacks.Immersion.canonicalConormalQuotientMap
              (pullback.diagonal s)).val.app
              (Opposite.op (Stacks.Diagonal.prodOpen s ⊤)) y)) := by rw [hclass]
    _ = ((pullback.diagonal s).conormal.obj).val.map
          (homOfLE (Stacks.Diagonal.le_diagonal_preimage_prodOpen s ⊤)).op
          (bridge2.hom.val.app
            (Opposite.op ((pullback.diagonal s) ⁻¹ᵁ Stacks.Diagonal.prodOpen s ⊤))
            ((Stacks.Immersion.canonicalConormalQuotientMap
              (pullback.diagonal s)).val.app
              (Opposite.op (Stacks.Diagonal.prodOpen s ⊤)) y)) :=
        PresheafOfModules.naturality_apply bridge2.hom.val _ _
    _ = ((pullback.diagonal s).conormal.obj).val.map
          (homOfLE (Stacks.Diagonal.le_diagonal_preimage_prodOpen s ⊤)).op
          ((pullback.diagonal s).conormalObjIsoPullbackKer.inv.val.app
            (Opposite.op ((pullback.diagonal s) ⁻¹ᵁ Stacks.Diagonal.prodOpen s ⊤))
            ((pullback.diagonal s).pullbackSections (pullback.diagonal s).ker.sheaf
              (Stacks.Diagonal.prodOpen s ⊤) w)) := by
        congr 1
        calc bridge2.hom.val.app
              (Opposite.op ((pullback.diagonal s) ⁻¹ᵁ Stacks.Diagonal.prodOpen s ⊤))
              ((Stacks.Immersion.canonicalConormalQuotientMap
                (pullback.diagonal s)).val.app
                (Opposite.op (Stacks.Diagonal.prodOpen s ⊤)) y)
            = (pullback.diagonal s).conormalObjIsoPullbackKer.inv.val.app
                (Opposite.op ((pullback.diagonal s) ⁻¹ᵁ Stacks.Diagonal.prodOpen s ⊤))
                (((AlgebraicGeometry.Scheme.Modules.pullback
                    (pullback.diagonal s)).map ψ.symm.hom).val.app
                  (Opposite.op ((pullback.diagonal s) ⁻¹ᵁ Stacks.Diagonal.prodOpen s ⊤))
                  ((Stacks.CartierConormal.conormalSheafIsoPullbackSelf
                      (pullback.diagonal s)).hom.val.app
                    (Opposite.op ((pullback.diagonal s) ⁻¹ᵁ Stacks.Diagonal.prodOpen s ⊤))
                    ((Stacks.Immersion.canonicalConormalQuotientMap
                      (pullback.diagonal s)).val.app
                      (Opposite.op (Stacks.Diagonal.prodOpen s ⊤)) y))) := rfl
          _ = (pullback.diagonal s).conormalObjIsoPullbackKer.inv.val.app
                (Opposite.op ((pullback.diagonal s) ⁻¹ᵁ Stacks.Diagonal.prodOpen s ⊤))
                (((AlgebraicGeometry.Scheme.Modules.pullback
                    (pullback.diagonal s)).map ψ.symm.hom).val.app
                  (Opposite.op ((pullback.diagonal s) ⁻¹ᵁ Stacks.Diagonal.prodOpen s ⊤))
                  (((Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
                      (pullback.diagonal s).toLRSHom.toShHom).unit.app
                      (Stacks.ClosedImmersion.idealSheaf
                        (pullback.diagonal s).toLRSHom.toShHom)).val.app
                    (Opposite.op (Stacks.Diagonal.prodOpen s ⊤)) y)) := by
              rw [Stacks.Immersion.conormalSheafIsoPullbackSelf_hom_canonicalConormalQuotientMap]
          _ = (pullback.diagonal s).conormalObjIsoPullbackKer.inv.val.app
                (Opposite.op ((pullback.diagonal s) ⁻¹ᵁ Stacks.Diagonal.prodOpen s ⊤))
                ((pullback.diagonal s).pullbackSections (pullback.diagonal s).ker.sheaf
                  (Stacks.Diagonal.prodOpen s ⊤) w) := by
              congr 1
              have hψinv : ψ.symm.hom.app (Stacks.Diagonal.prodOpen s ⊤) y = w :=
                Stacks.SheafOfModules.iso_inv_hom_app_apply ψ _ w
              have hnat := (pullback.diagonal s).pullbackSections_naturality
                (Stacks.ClosedImmersion.idealSheaf
                  (pullback.diagonal s).toLRSHom.toShHom)
                (Stacks.Diagonal.prodOpen s ⊤) ψ.symm.hom y
              rw [hψinv] at hnat
              show (((AlgebraicGeometry.Scheme.Modules.pullback
                    (pullback.diagonal s)).map ψ.symm.hom).app
                  ((pullback.diagonal s) ⁻¹ᵁ Stacks.Diagonal.prodOpen s ⊤))
                (((AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction
                    (pullback.diagonal s)).unit.app
                    (Stacks.ClosedImmersion.idealSheaf
                      (pullback.diagonal s).toLRSHom.toShHom)).app
                  (Stacks.Diagonal.prodOpen s ⊤) y) =
                (pullback.diagonal s).pullbackSections (pullback.diagonal s).ker.sheaf
                  (Stacks.Diagonal.prodOpen s ⊤) w
              rw [← AlgebraicGeometry.Scheme.Hom.pullbackSections_apply]
              exact hnat
    _ = (pullback.diagonal s).conormalObjIsoPullbackKer.inv.val.app (Opposite.op ⊤)
          ((pullback.diagonal s).pullbackSectionsLE (pullback.diagonal s).ker.sheaf
            (Stacks.Diagonal.prodOpen s ⊤) ⊤
            (Stacks.Diagonal.le_diagonal_preimage_prodOpen s ⊤) w) := by
        rw [(pullback.diagonal s).pullbackSectionsLE_apply]
        exact (PresheafOfModules.naturality_apply
          (pullback.diagonal s).conormalObjIsoPullbackKer.inv.val
          (homOfLE (Stacks.Diagonal.le_diagonal_preimage_prodOpen s ⊤)).op
          ((pullback.diagonal s).pullbackSections (pullback.diagonal s).ker.sheaf
            (Stacks.Diagonal.prodOpen s ⊤) w)).symm
    _ = (pullback.diagonal s).conormalObjIsoPullbackKer.inv.val.app (Opposite.op ⊤)
          ((pullback.diagonal s).pullbackSectionsLE (pullback.diagonal s).ker.sheaf ⊤ ⊤
            (by simp) z) := by
        congr 1
        show (pullback.diagonal s).pullbackSectionsLE (pullback.diagonal s).ker.sheaf
            (Stacks.Diagonal.prodOpen s ⊤) ⊤
            (Stacks.Diagonal.le_diagonal_preimage_prodOpen s ⊤)
            ((pullback.diagonal s).ker.sheaf.presheaf.map (homOfLE le_top).op z) =
          (pullback.diagonal s).pullbackSectionsLE (pullback.diagonal s).ker.sheaf ⊤ ⊤
            (by simp) z
        exact (pullback.diagonal s).pullbackSectionsLE_map
          (pullback.diagonal s).ker.sheaf ⊤ ⊤ (by simp) (homOfLE le_top)
          (Stacks.Diagonal.le_diagonal_preimage_prodOpen s ⊤) z

end HodgeAtoms.Stack
