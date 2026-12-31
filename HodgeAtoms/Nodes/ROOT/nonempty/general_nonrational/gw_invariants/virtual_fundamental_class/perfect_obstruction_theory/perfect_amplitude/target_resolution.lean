module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ringed_space_module_symmetric_power.tensor_sheaf_components.n_fold_sheaf_tensor_power
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_determinant_iso.short_exact_dual_of_locally_free
import StacksFrontier.AlgebraicGeometry.Perfect.GenericFreeCohomology
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Presentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Dual
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
import TauCeti.CategoryTheory.Monoidal.Rigid.Braided
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeFiniteLocallyFree_flat
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.pullback_nonvanishing
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.Modules.Dual
import StacksFrontier.Algebra.Homology.InternalHomComplex
import StacksFrontier.CategoryTheory.Abelian.DisjointSubobjectSequences

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed

attribute [local instance] MvPolynomial.gradedAlgebra

public section

namespace HodgeAtoms

/-- A finite locally free module on a closed subscheme of complex projective space
embeds with finite locally free cokernel into a finite sum of one nonnegative twist.
The middle term and cokernel each admit a finite family of global generators. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.target_resolution"]
theorem targetResolution
    (N : ℕ) (X : Scheme)
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ))
    [IsClosedImmersion i] (V : X.Modules)
    (hV : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf V) :
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let H : X.Modules := (Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 (1 : ℤ))
    ∃ (n m : ℕ),
      let Hn : X.Modules := (TauCeti.SheafOfModules.nFoldSheafTensorPower X.sheaf H n).1
      let A : X.Modules := ∐ fun _ : Fin m => Hn
      ∃ (B : X.Modules) (f : V ⟶ A) (g : A ⟶ B) (w : f ≫ g = 0),
        (ShortComplex.mk f g w).ShortExact ∧
        SheafOfModules.isFiniteLocallyFree X.ringCatSheaf B ∧
        (∃ G : A.GeneratingSections, G.IsFiniteType) ∧
        (∃ G : B.GeneratingSections, G.IsFiniteType) := by
  intro 𝒜 H
  have := hV.1
  have : SheafOfModules.IsFinitePresentation V := hV.2
  have : V.IsFiniteType := inferInstance
  -- The dual `L = V^∨`, finite locally free, hence quasicoherent of finite type.
  set L : X.Modules := SheafOfModules.dual V with hLdef
  have hL : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf L :=
    SheafOfModules.isFiniteLocallyFree_ihom_unit V
  have := hL.1
  have : SheafOfModules.IsFinitePresentation L := hL.2
  have : L.IsFiniteType := inferInstance
  have : L.IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree L hL
  obtain ⟨n₀, hn₀⟩ := high_twist_global_generation N X i L (inferInstance)
  obtain ⟨⟨GHn, hGHn⟩, ⟨G, hG⟩⟩ := hn₀ n₀ le_rfl
  -- Abbreviations for the chosen twist and its tensor with `L`.
  set Hn : X.Modules := (TauCeti.SheafOfModules.nFoldSheafTensorPower X.sheaf H n₀).1 with hHndef
  obtain ⟨eTP⟩ := nonempty_nFoldSheafTensorPower_iso_tensorPow X.sheaf H n₀
  have hHninv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X Hn := by
    have hHinv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X H := inferInstance
    have hTP : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
        (TauCeti.tensorPow H n₀) := inferInstance
    exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso eTP.symm hTP
  have hHn : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf Hn := by
    have := hHninv
    exact ⟨inferInstance, inferInstance⟩
  have := hHn.1
  have : SheafOfModules.IsFinitePresentation Hn := hHn.2
  have : Hn.IsFiniteType := inferInstance
  have := hHninv
  have : G.IsFiniteType := hG
  have : Finite G.I := inferInstance
  -- The tensor product in the generating family is the monoidal tensor product.
  set T : X.Modules := TauCeti.SheafOfModules.tensorProduct X.sheaf L Hn with hTdef
  let εT : T ≅ MonoidalCategoryStruct.tensorObj L Hn :=
    TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf eTP ≪≫
      TauCeti.SheafOfModules.tensorProductIso X.sheaf L _ ≪≫
      (L.tensorUnderlyingIso _).symm ≪≫ (MonoidalCategory.tensorLeft L).mapIso eTP.symm
  have hT : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf T :=
    (SheafOfModules.isFiniteLocallyFree X.ringCatSheaf).prop_of_iso εT.symm
      ((SheafOfModules.isFiniteLocallyFree X.ringCatSheaf).prop_tensor hL hHn)
  have hF0 : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf
      (SheafOfModules.free (R := X.ringCatSheaf) G.I) :=
    ⟨inferInstance, TauCeti.SheafOfModules.isFinitePresentation_free G.I⟩
  -- Finite local freeness, in the StacksFrontier class form, from the TauCeti predicate.
  have toStacks : ∀ M : X.Modules, SheafOfModules.isFiniteLocallyFree X.ringCatSheaf M →
      Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree M := fun M hM =>
    ⟨(SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType M).mp hM⟩
  have : Epi G.π := G.epi
  have hK : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf (kernel G.π) := by
    have h := @Stacks.AlgebraicGeometry.isFiniteLocallyFree_kernel_of_epi_of_isFiniteLocallyFree
      X _ _ G.π G.epi (toStacks _ hF0) (toStacks _ hT)
    obtain ⟨q, hq⟩ := h.exists_isFiniteLocallyFreeData
    exact (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType _).mpr
      ⟨q, hq⟩
  have hKse : (ShortComplex.mk (kernel.ι G.π) G.π (kernel.condition G.π)).ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel G.π)) inferInstance inferInstance
  have := hT.1
  have : SheafOfModules.IsFinitePresentation T := hT.2
  obtain ⟨hzero, hdual⟩ := HodgeAtoms.shortExactDualOfLocallyFree (kernel.ι G.π) G.π
    (kernel.condition G.π) hKse
  have hflat : _root_.Flat X.sheaf Hn := HodgeAtoms.schemeFiniteLocallyFree_flat X Hn hHn
  obtain ⟨hlim, hcol⟩ := (CategoryTheory.exactFunctor_iff
    (MonoidalCategory.tensorLeft Hn)).mp hflat
  have : Limits.PreservesFiniteLimits (MonoidalCategory.tensorLeft Hn) := hlim
  have : Limits.PreservesFiniteColimits (MonoidalCategory.tensorLeft Hn) := hcol
  have htens := @ShortComplex.ShortExact.map_of_exact _ _ _ _ _ _ _ hdual
    (MonoidalCategory.tensorLeft Hn) inferInstance hlim hcol
  -- First term iso: `Hn ⊗ T^∨ ≅ V`.
  have he1 : Nonempty (MonoidalCategoryStruct.tensorObj Hn
      ((ihom T).obj (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))) ≅ V) := by
    let HnDual : X.Modules := (ihom Hn).obj (𝟙_ X.Modules)
    have : IsIso ((TauCeti.dualTensorIhom V).app V) := NatIso.isIso_app_of_isIso _ _
    have : IsIso ((TauCeti.dualTensorIhom Hn).app Hn) := NatIso.isIso_app_of_isIso _ _
    let : ExactPairing L V := TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := V)
    let : ExactPairing V L := BraidedCategory.exactPairing_swap L V
    let : ExactPairing HnDual Hn := TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := Hn)
    let : ExactPairing (HnDual ⊗ V) (L ⊗ Hn) := ExactPairing.tensor
    let eDualT : (ihom T).obj (𝟙_ X.Modules) ≅ HnDual ⊗ V :=
      asIso ((MonoidalClosed.pre εT.inv).app (𝟙_ X.Modules)) ≪≫
        TauCeti.ihomUnitIso (HnDual ⊗ V) (L ⊗ Hn)
    have : IsIso ((ihom.ev Hn).app (𝟙_ X.Modules)) :=
      SheafOfModules.isIso_evaluation_dual_of_isInvertible (R := X.sheaf) Hn
    let eEvHn : Hn ⊗ HnDual ≅ 𝟙_ X.Modules :=
      asIso ((ihom.ev Hn).app (𝟙_ X.Modules))
    exact ⟨MonoidalCategory.whiskerLeftIso Hn eDualT ≪≫
      (α_ Hn HnDual V).symm ≪≫
      MonoidalCategory.whiskerRightIso eEvHn V ≪≫
      λ_ V⟩
  obtain ⟨e1⟩ := he1
  obtain ⟨m, ⟨em⟩⟩ : ∃ m, Nonempty (Fin m ≃ G.I) :=
    ⟨Nat.card G.I, ⟨(Finite.equivFin G.I).symm⟩⟩
  -- Middle term iso: `Hn ⊗ (free G.I)^∨ ≅ ∐ (Fin m) Hn`.
  have he2 : Nonempty (MonoidalCategoryStruct.tensorObj Hn
      ((ihom (SheafOfModules.free (R := X.ringCatSheaf) G.I)).obj
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))) ≅
      ∐ fun _ : Fin m => Hn) := by
    have : (MonoidalCategory.tensorLeft Hn).IsLeftAdjoint :=
      (ihom.adjunction Hn).isLeftAdjoint
    let FGI : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) G.I
    let : ExactPairing FGI FGI := AlgebraicGeometry.Scheme.Modules.exactPairingFree X G.I
    let eDualFree : (ihom FGI).obj (𝟙_ X.Modules) ≅ FGI :=
      TauCeti.ihomUnitIso FGI FGI
    let eFreeCoprod : FGI ≅ ∐ fun _ : G.I => 𝟙_ X.Modules :=
      (SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf) G.I).coconePointUniqueUpToIso
        (colimit.isColimit _)
    let eIso : Hn ⊗ (ihom FGI).obj (𝟙_ X.Modules) ≅ ∐ fun _ : Fin m => Hn :=
      MonoidalCategory.whiskerLeftIso Hn (eDualFree ≪≫ eFreeCoprod) ≪≫
      PreservesCoproduct.iso (MonoidalCategory.tensorLeft Hn) (fun _ : G.I => 𝟙_ X.Modules) ≪≫
      Sigma.mapIso (fun _ => ρ_ Hn) ≪≫
      Sigma.whiskerEquiv em.symm (fun _ => Iso.refl Hn)
    exact ⟨eIso⟩
  obtain ⟨e2⟩ := he2
  set B : X.Modules := MonoidalCategoryStruct.tensorObj Hn
    ((ihom (kernel G.π)).obj
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))) with hBdef
  have := hK.1
  have : SheafOfModules.IsFinitePresentation (kernel G.π) := hK.2
  have : (kernel G.π).IsFiniteType := inferInstance
  have hDK : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf
      ((ihom (kernel G.π)).obj
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))) :=
    SheafOfModules.isFiniteLocallyFree_ihom_unit (kernel G.π)
  have hB : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf B :=
    (SheafOfModules.isFiniteLocallyFree X.ringCatSheaf).prop_tensor hHn hDK
  obtain ⟨f₀, g₀, w₀, hse₀⟩ :=
    Stacks.CategoryTheory.ShortComplex.ShortExact.exists_of_iso htens e1.symm e2.symm (Iso.refl B)
  -- Finite generating sections for `A = ∐ (Fin m) Hn`.
  have hGA_exists : ∃ GA : (∐ fun _ : Fin m => Hn).GeneratingSections, GA.IsFiniteType := by
    let A : X.Modules := ∐ fun _ : Fin m => Hn
    let Hn' : SheafOfModules X.ringCatSheaf := Hn
    let A' : SheafOfModules X.ringCatSheaf := A
    let sA : Fin m × GHn.I → A'.sections := fun q =>
      SheafOfModules.sectionsMap (Sigma.ι (fun _ : Fin m => Hn) q.1) (GHn.s q.2)
    have hEpiA : Epi (A'.freeHomEquiv.symm sA) := by
      refine ⟨fun {Z} u v huv => ?_⟩
      let Z' : X.Modules := Z
      let u' : A ⟶ Z' := u
      let v' : A ⟶ Z' := v
      let u'' : A' ⟶ Z := u
      let v'' : A' ⟶ Z := v
      have huv'' : A'.freeHomEquiv.symm sA ≫ u'' = A'.freeHomEquiv.symm sA ≫ v'' := huv
      change u' = v'
      refine Limits.Sigma.hom_ext (C := X.Modules) (f := fun _ : Fin m => Hn) u' v' fun k => ?_
      let p : SheafOfModules.free (R := X.ringCatSheaf) GHn.I ⟶ Hn' := GHn.π
      let ιk : Hn' ⟶ A' := Sigma.ι (fun _ : Fin m => Hn) k
      have hGHnEpi : Epi p := GHn.epi
      let incl : SheafOfModules.free (R := X.ringCatSheaf) GHn.I ⟶
          SheafOfModules.free (R := X.ringCatSheaf) (Fin m × GHn.I) :=
        (SheafOfModules.free (R := X.ringCatSheaf) (Fin m × GHn.I)).freeHomEquiv.symm
          (fun j => SheafOfModules.freeSection (k, j))
      have hfac : incl ≫ A'.freeHomEquiv.symm sA = p ≫ ιk := by
        dsimp only [incl, p, SheafOfModules.GeneratingSections.π]
        rw [SheafOfModules.freeHomEquiv_symm_comp, SheafOfModules.freeHomEquiv_symm_comp]
        congr 1
        funext j
        exact SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection sA (k, j)
      have hstep : p ≫ (ιk ≫ u'') = p ≫ (ιk ≫ v'') := by
        calc p ≫ (ιk ≫ u'') = (p ≫ ιk) ≫ u'' := (Category.assoc p ιk u'').symm
          _ = (incl ≫ A'.freeHomEquiv.symm sA) ≫ u'' := by rw [← hfac]
          _ = incl ≫ (A'.freeHomEquiv.symm sA ≫ u'') := Category.assoc incl _ u''
          _ = incl ≫ (A'.freeHomEquiv.symm sA ≫ v'') := by rw [huv'']
          _ = (incl ≫ A'.freeHomEquiv.symm sA) ≫ v'' := (Category.assoc incl _ v'').symm
          _ = (p ≫ ιk) ≫ v'' := by rw [hfac]
          _ = p ≫ (ιk ≫ v'') := Category.assoc p ιk v''
      exact hGHnEpi.left_cancellation (ιk ≫ u'') (ιk ≫ v'') hstep
    have : GHn.IsFiniteType := hGHn
    exact ⟨⟨Fin m × GHn.I, sA, hEpiA⟩, ⟨inferInstance⟩⟩
  obtain ⟨GA, hGA⟩ := hGA_exists
  have : GA.IsFiniteType := hGA
  have : Epi g₀ := hse₀.epi_g
  refine ⟨n₀, m, B, f₀, g₀, w₀, hse₀, hB, ⟨GA, hGA⟩, ⟨GA.ofEpi g₀, ⟨hGA.finite⟩⟩⟩

end HodgeAtoms
