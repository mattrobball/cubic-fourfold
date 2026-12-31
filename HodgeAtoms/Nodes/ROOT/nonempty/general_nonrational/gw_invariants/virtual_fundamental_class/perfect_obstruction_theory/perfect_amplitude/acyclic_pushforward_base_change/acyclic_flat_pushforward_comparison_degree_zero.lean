module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import StacksFrontier.AlgebraicGeometry.RingedSpace.Flat
public import StacksFrontier.AlgebraicGeometry.ModuleGlobalSections
public import Mathlib.CategoryTheory.Abelian.RightDerived
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Opens
import StacksFrontier.AlgebraicGeometry.Perfect.AcyclicDirectImageBaseChange
import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.AffineBaseInduction
import StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.AffineBaseReduction
import StacksFrontier.AlgebraicGeometry.DerivedQCoh.SupportedDevissage
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.GlobalSheafCohomologyComparison
import StacksFrontier.AlgebraicGeometry.Cohomology.Cech.AffineIntersectionComparison

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

universe u

open Stacks.Cech Stacks.AlgebraicGeometry.ProperFlatGlobalSections
  Stacks.AlgebraicGeometry.FlatBaseChange Stacks.AlgebraicGeometry.AcyclicDirectImageBaseChange
open scoped TensorProduct

section Spec

variable {A B : Type u} [CommRing A] [CommRing B] {X X' : Scheme.{u}}
  (φ : A →+* B) {f : X ⟶ Spec (.of A)} {f' : X' ⟶ Spec (.of B)} {g' : X' ⟶ X}
  (H : IsPullback g' f' f (Spec.map (CommRingCat.ofHom φ)))
  (F : X.Modules) [F.IsQuasicoherent]

/-- In the ordered description of alternating cochains, base change only needs affineness
of the intersections indexed by increasing tuples. -/
private theorem acyclicBaseChangeCochains {I : Type u} [Finite I] [LinearOrder I]
    (U : I → X.Opens) (U' : I → X'.Opens) (hU' : ∀ i, U' i = g' ⁻¹ᵁ U i)
    (p : ℕ) (haff : ∀ j : Stacks.CechCochains.OrdIndex (I := I) p,
      IsAffineOpen (Stacks.CechCochains.inter U j.val)) :
    letI : Algebra A B := φ.toAlgebra
    letI := cochainModule f U F p
    letI := cochainModule f' U' ((Scheme.Modules.pullback g').obj F) p
    letI := baseAlternatingModule g' U' F φ f' p
    letI := isScalarTowerBaseAlternating g' U' F φ f' p
    IsBaseChange B (alternatingCochainBaseChangeₗ g' U U' (Equiv.refl I) F hU' φ f f'
      (baseRingHom_comp_app φ f f' g' H) p) := by
  classical
  let : Algebra A B := φ.toAlgebra
  let G := (Scheme.Modules.pullback g').obj F
  let : ∀ W : X.Opens, Module A Γ(F, W) := sectionsModule f F
  let : ∀ W : X'.Opens, Module B Γ(G, W) := sectionsModule f' G
  let : ∀ W : X'.Opens, Module A Γ(G, W) := baseSectionsModule g' F φ f'
  have : ∀ W : X'.Opens, IsScalarTower A B Γ(G, W) :=
    isScalarTowerBaseSections g' F φ f'
  let := cochainModule f U F p
  let := cochainModule f' U' G p
  let := baseAlternatingModule g' U' F φ f' p
  let := isScalarTowerBaseAlternating g' U' F φ f' p
  let := ordCochainModule f U F p
  let := ordCochainModule f' U' G p
  let : Module A (Stacks.CechCochains.OrdCochain U' G.presheaf p) :=
    inferInstanceAs (Module A (∀ j : Stacks.CechCochains.OrdIndex (I := I) p,
      Γ(G, Stacks.CechCochains.inter U' j.val)))
  have : IsScalarTower A B (Stacks.CechCochains.OrdCochain U' G.presheaf p) :=
    inferInstanceAs (IsScalarTower A B (∀ j : Stacks.CechCochains.OrdIndex (I := I) p,
      Γ(G, Stacks.CechCochains.inter U' j.val)))
  have hbase := baseRingHom_comp_app φ f f' g' H
  have hInter (j : Stacks.CechCochains.OrdIndex (I := I) p) :
      Stacks.CechCochains.inter U' j.val = g' ⁻¹ᵁ Stacks.CechCochains.inter U j.val :=
    inter_eq_preimage g' U U' (Equiv.refl I) hU' j.val
  let c : ∀ j : Stacks.CechCochains.OrdIndex (I := I) p,
      Γ(F, Stacks.CechCochains.inter U j.val) →ₗ[A] Γ(G, Stacks.CechCochains.inter U' j.val) :=
    fun j ↦ ((sectionsCongrₗ f' G (hInter j).symm).restrictScalars A).toLinearMap.comp
      (pullbackSectionsBaseₗ g' F φ f f' hbase (Stacks.CechCochains.inter U j.val))
  have hc : ∀ j, IsBaseChange B (c j) := fun j ↦ by
    have h := isBaseChange_pullbackSectionsBaseₗ g' F φ f f' hbase (haff j)
      (isAffineOpen_preimage_of_isPullback φ f f' g' H (haff j))
      (isPushout_baseRingHom φ f f' g' H (haff j))
    refine (IsBaseChange.iff_of_equiv_comm (f' := c j)
      (LinearEquiv.refl A Γ(F, Stacks.CechCochains.inter U j.val))
      (sectionsCongrₗ f' G (hInter j).symm) ?_).mp h
    rfl
  refine (IsBaseChange.iff_of_equiv_comm (ordLinearEquiv f U F p)
    (ordLinearEquiv f' U' G p) ?_).mpr (isBaseChange_pi _ _ c hc)
  rfl

/-- The degree-zero part of the alternating Čech argument in
`cohomologyBaseChange_of_vanishing`, for a compact scheme with affine diagonal. -/
private theorem acyclicBaseChangeSections [CompactSpace X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (hflat : Stacks.AlgebraicGeometry.IsFlatOver f.toLRSHom.toShHom F)
    (hvan : ∀ i : ℕ, 0 < i → Subsingleton
      (((Stacks.AlgebraicGeometry.moduleGlobalSections X).rightDerived i).obj F)) :
    letI : Algebra A B := φ.toAlgebra
    letI := sectionsModule f F ⊤
    letI := sectionsModule f' ((Scheme.Modules.pullback g').obj F) (g' ⁻¹ᵁ ⊤)
    letI := baseSectionsModule g' F φ f' (g' ⁻¹ᵁ ⊤)
    letI := isScalarTowerBaseSections g' F φ f' (g' ⁻¹ᵁ ⊤)
    IsBaseChange B (pullbackSectionsBaseₗ g' F φ f f'
      (baseRingHom_comp_app φ f f' g' H) ⊤) := by
  classical
  obtain ⟨I, hI, U, hUaff, hcovU⟩ := Stacks.DerivedQCoh.exists_finite_affine_open_cover X
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  have hU := hcovU.symm
  have haff : ∀ (r : ℕ) (s : Fin (r + 1) → I), IsAffineOpen (⨅ k, U (s k)) :=
    fun _ s ↦ IsAffineOpen.iInf fun k ↦ hUaff (s k)
  let L := alternatingCechModuleComplex f U F
  -- Ordered cochains are finite products of sections on affine intersections.
  have : ∀ n, Module.Flat A (L.X n) := fun n ↦ by
    let := cochainModule f U F n
    let : ∀ i : Stacks.CechCochains.OrdIndex (I := I) n,
        Module A Γ(F, Stacks.CechCochains.inter U i.val) := fun _ ↦ sectionsModule f F _
    let := ordCochainModule f U F n
    have : ∀ i : Stacks.CechCochains.OrdIndex (I := I) n,
        Module.Flat A Γ(F, Stacks.CechCochains.inter U i.val) :=
      fun i ↦ sections_flat f F hflat _ (haff n i.val)
    have : Module.Flat A (Stacks.CechCochains.OrdCochain U F.presheaf n) :=
      flat_pi_of_finite fun i : Stacks.CechCochains.OrdIndex (I := I) n ↦
        Γ(F, Stacks.CechCochains.inter U i.val)
    exact Module.Flat.of_linearEquiv (ordLinearEquiv f U F n)
  have hN : ∀ m, Fintype.card I < m → Subsingleton (L.X m) := fun m hm ↦
    subsingleton_alternatingSubmodule f U F hm.le
  have hex : ∀ n, L.ExactAt (n + 1) := fun n ↦ by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    have e := (HomologicalComplex.homologyFunctor _ _ ((n + 1 : ℕ) : ℤ)).mapIso
      (baseAlternatingCechComplexIsoExtend f U hU F) ≪≫
      L.extendHomologyIso ComplexShape.embeddingUpNat
        (j := n + 1) (j' := ((n + 1 : ℕ) : ℤ)) rfl
    refine IsZero.of_iso ?_ (e.symm ≪≫ homologyBaseAlternatingCechComplexIso f U hU F haff (n + 1))
    exact @ModuleCat.isZero_of_subsingleton _ _ _ (hvan (n + 1) (Nat.succ_pos n))
  obtain ⟨-, hBrow⟩ := baseChange_exact_of_exactAt L (Fintype.card I) hN hex φ
  let U' : I → X'.Opens := fun i ↦ g' ⁻¹ᵁ U i
  have hU'eq : ∀ i, U' i = g' ⁻¹ᵁ U i := fun _ ↦ rfl
  have hU' : (⊤ : X'.Opens) = ⨆ i, U' i := top_eq_iSup_preimage g' U hU
  let : Algebra A B := φ.toAlgebra
  have hbase := baseRingHom_comp_app φ f f' g' H
  have hUW : ∀ i, U i ≤ (⊤ : X.Opens) := fun _ ↦ le_top
  have hcov : (⊤ : X.Opens) ≤ ⨆ i, U i := hU.le
  have hUW' := preimage_le_of_le U hUW g' U' (Equiv.refl I) hU'eq
  have hcov' : g' ⁻¹ᵁ (⊤ : X.Opens) ≤ ⨆ i, U' i := le_top.trans hU'.le
  let := sectionsModule f F ⊤
  let := sectionsModule f' ((Scheme.Modules.pullback g').obj F) (g' ⁻¹ᵁ ⊤)
  let := baseSectionsModule g' F φ f' (g' ⁻¹ᵁ ⊤)
  let := isScalarTowerBaseSections g' F φ f' (g' ⁻¹ᵁ ⊤)
  let := cochainModule f U F 0
  let := cochainModule f U F 1
  let := cochainModule f' U' ((Scheme.Modules.pullback g').obj F) 0
  let := cochainModule f' U' ((Scheme.Modules.pullback g').obj F) 1
  let := baseAlternatingModule g' U' F φ f' 0
  let := baseAlternatingModule g' U' F φ f' 1
  let := isScalarTowerBaseAlternating g' U' F φ f' 0
  let := isScalarTowerBaseAlternating g' U' F φ f' 1
  have hd0 : (L.d 0 1).hom = alternatingCechModuleD f U F 0 := by
    rw [show L.d 0 1 = alternatingCechModuleDiff f U F 0 from
      alternatingCechModuleComplex_d f U F 0]
    rfl
  have hrange := range_sectionsToAlternatingₗ f U F hUW hcov
  obtain ⟨inj₁, exact₁⟩ := hBrow (T := ModuleCat.of A Γ(F, ⊤))
    (ModuleCat.ofHom (sectionsToAlternatingₗ f U F hUW))
    (sectionsToAlternatingₗ_injective f U F hUW hcov) (by rwa [hd0])
  rw [hd0] at exact₁
  refine Stacks.StacksDraft.FlatComplex.isBaseChange_of_left_exact_of_baseChange B
    (pullbackSectionsBaseₗ g' F φ f f' hbase ⊤)
    (alternatingCochainBaseChangeₗ g' U U' (Equiv.refl I) F hU'eq φ f f' hbase 0)
    (alternatingCochainBaseChangeₗ g' U U' (Equiv.refl I) F hU'eq φ f f' hbase 1)
    (f := sectionsToAlternatingₗ f U F hUW) (g := alternatingCechModuleD f U F 0)
    (f' := sectionsToAlternatingₗ f' U' ((Scheme.Modules.pullback g').obj F) hUW')
    (g' := alternatingCechModuleD f' U' ((Scheme.Modules.pullback g').obj F) 0)
    ?_ ?_ (acyclicBaseChangeCochains φ H F U U' hU'eq 0 (fun j ↦ haff 0 j.val))
    (acyclicBaseChangeCochains φ H F U U' hU'eq 1 (fun j ↦ haff 1 j.val)) exact₁ inj₁
    (LinearMap.exact_iff.2 (range_sectionsToAlternatingₗ f' U'
      ((Scheme.Modules.pullback g').obj F) hUW' hcov').symm)
    (sectionsToAlternatingₗ_injective f' U' ((Scheme.Modules.pullback g').obj F) hUW' hcov')
  · ext s
    exact congrArg Subtype.val (alternatingCochainBaseChangeₗ_sectionsToAlternatingₗ f U F hUW
      g' U' (Equiv.refl I) hU'eq φ f' hbase s)
  · ext s
    exact (cochainBaseChange_cechD g' U U' (Equiv.refl I) F hU'eq 0 s.val).symm

include φ H in
/-- Positive cohomology after arbitrary base change for a compact scheme with affine diagonal. -/
theorem acyclicBaseChangePositive [CompactSpace X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (hflat : Stacks.AlgebraicGeometry.IsFlatOver f.toLRSHom.toShHom F)
    (hvan : ∀ i : ℕ, 0 < i → Subsingleton
      (((Stacks.AlgebraicGeometry.moduleGlobalSections X).rightDerived i).obj F)) :
    ∀ i : ℕ, 0 < i → Subsingleton
      (((Stacks.AlgebraicGeometry.moduleGlobalSections X').rightDerived i).obj
        ((Scheme.Modules.pullback g').obj F)) := by
  classical
  obtain ⟨I, hI, U, hUaff, hcovU⟩ := Stacks.DerivedQCoh.exists_finite_affine_open_cover X
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  have hU := hcovU.symm
  have haff : ∀ (r : ℕ) (s : Fin (r + 1) → I), IsAffineOpen (⨅ k, U (s k)) :=
    fun _ s ↦ IsAffineOpen.iInf fun k ↦ hUaff (s k)
  let L := alternatingCechModuleComplex f U F
  -- Ordered cochains are finite products of sections on affine intersections.
  have : ∀ n, Module.Flat A (L.X n) := fun n ↦ by
    let := cochainModule f U F n
    let : ∀ i : Stacks.CechCochains.OrdIndex (I := I) n,
        Module A Γ(F, Stacks.CechCochains.inter U i.val) := fun _ ↦ sectionsModule f F _
    let := ordCochainModule f U F n
    have : ∀ i : Stacks.CechCochains.OrdIndex (I := I) n,
        Module.Flat A Γ(F, Stacks.CechCochains.inter U i.val) :=
      fun i ↦ sections_flat f F hflat _ (haff n i.val)
    have : Module.Flat A (Stacks.CechCochains.OrdCochain U F.presheaf n) :=
      flat_pi_of_finite fun i : Stacks.CechCochains.OrdIndex (I := I) n ↦
        Γ(F, Stacks.CechCochains.inter U i.val)
    exact Module.Flat.of_linearEquiv (ordLinearEquiv f U F n)
  have hN : ∀ m, Fintype.card I < m → Subsingleton (L.X m) := fun m hm ↦
    subsingleton_alternatingSubmodule f U F hm.le
  have hex : ∀ n, L.ExactAt (n + 1) := fun n ↦ by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    have e := (HomologicalComplex.homologyFunctor _ _ ((n + 1 : ℕ) : ℤ)).mapIso
      (baseAlternatingCechComplexIsoExtend f U hU F) ≪≫
      L.extendHomologyIso ComplexShape.embeddingUpNat
        (j := n + 1) (j' := ((n + 1 : ℕ) : ℤ)) rfl
    refine IsZero.of_iso ?_ (e.symm ≪≫ homologyBaseAlternatingCechComplexIso f U hU F haff (n + 1))
    exact @ModuleCat.isZero_of_subsingleton _ _ _ (hvan (n + 1) (Nat.succ_pos n))
  obtain ⟨hBex, -⟩ := baseChange_exact_of_exactAt L (Fintype.card I) hN hex φ
  let U' : I → X'.Opens := fun i ↦ g' ⁻¹ᵁ U i
  have hU'eq : ∀ i, U' i = g' ⁻¹ᵁ U i := fun _ ↦ rfl
  have hU' : (⊤ : X'.Opens) = ⨆ i, U' i := top_eq_iSup_preimage g' U hU
  have : ((Scheme.Modules.pullback g').obj F).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback g' F
  have haff' : ∀ (r : ℕ) (s : Fin (r + 1) → I), IsAffineOpen (⨅ k, U' (s k)) := by
    intro r s
    have heq : (⨅ k, U' (s k)) = g' ⁻¹ᵁ (⨅ k, U (s k)) := by
      exact inter_eq_preimage g' U U' (Equiv.refl I) hU'eq s
    rw [heq]
    exact isAffineOpen_preimage_of_isPullback φ f f' g' H (haff r s)
  let D : ((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℕ)).obj L ≅
      alternatingCechModuleComplex f' U' ((Scheme.Modules.pullback g').obj F) := by
    let : Algebra A B := φ.toAlgebra
    let hbase := baseRingHom_comp_app φ f f' g' H
    let e (p : ℕ) : (ModuleCat.extendScalars φ).obj (alternatingCechModuleObj f U F p) ≅
        alternatingCechModuleObj f' U' ((Scheme.Modules.pullback g').obj F) p := by
      let := cochainModule f U F p
      let := cochainModule f' U' ((Scheme.Modules.pullback g').obj F) p
      let := baseAlternatingModule g' U' F φ f' p
      let := isScalarTowerBaseAlternating g' U' F φ f' p
      exact (acyclicBaseChangeCochains φ H F U U' hU'eq p (fun j ↦ haff p j.val)).equiv.toModuleIso
    have he (p : ℕ) :
        letI := cochainModule f U F p
        letI := cochainModule f' U' ((Scheme.Modules.pullback g').obj F) p
        letI := baseAlternatingModule g' U' F φ f' p
        letI := isScalarTowerBaseAlternating g' U' F φ f' p
        ∀ s : alternatingCechModuleObj f U F p,
          (e p).hom ((1 : B) ⊗ₜ[A] s) =
            alternatingCochainBaseChangeₗ g' U U' (Equiv.refl I) F hU'eq φ f f' hbase p s := by
      let := cochainModule f U F p
      let := cochainModule f' U' ((Scheme.Modules.pullback g').obj F) p
      let := baseAlternatingModule g' U' F φ f' p
      let := isScalarTowerBaseAlternating g' U' F φ f' p
      intro s
      exact ((acyclicBaseChangeCochains φ H F U U' hU'eq p
        (fun j ↦ haff p j.val)).equiv_tmul 1 s).trans (one_smul _ _)
    refine HomologicalComplex.Hom.isoOfComponents e ?_
    rintro p q (rfl : p + 1 = q)
    rw [Functor.mapHomologicalComplex_obj_d, alternatingCechModuleComplex_d,
      alternatingCechModuleComplex_d]
    refine ModuleCat.ExtendScalars.hom_ext fun s ↦ ?_
    have h2 : alternatingCechModuleDiff f' U' ((Scheme.Modules.pullback g').obj F) p
          (alternatingCochainBaseChangeₗ g' U U' (Equiv.refl I) F hU'eq φ f f' hbase p s) =
        alternatingCochainBaseChangeₗ g' U U' (Equiv.refl I) F hU'eq φ f f' hbase (p + 1)
          (alternatingCechModuleD f U F p s) :=
      Subtype.ext (cochainBaseChange_cechD g' U U' (Equiv.refl I) F hU'eq p s.val)
    change alternatingCechModuleDiff f' U' ((Scheme.Modules.pullback g').obj F) p
        ((e p).hom ((1 : B) ⊗ₜ[A] s)) =
      (e (p + 1)).hom ((ModuleCat.extendScalars φ).map
        (alternatingCechModuleDiff f U F p) ((1 : B) ⊗ₜ[A] s))
    rw [he p s]
    refine h2.trans ?_
    exact (he (p + 1) (alternatingCechModuleD f U F p s)).symm
  intro i hi
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  have hz : IsZero ((alternatingCechModuleComplex f' U'
      ((Scheme.Modules.pullback g').obj F)).homology (n + 1)) :=
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hBex n)).of_iso
      ((HomologicalComplex.homologyFunctor _ _ (n + 1)).mapIso D).symm
  let L' := alternatingCechModuleComplex f' U' ((Scheme.Modules.pullback g').obj F)
  have e' := (HomologicalComplex.homologyFunctor _ _ ((n + 1 : ℕ) : ℤ)).mapIso
    (baseAlternatingCechComplexIsoExtend f' U' hU' ((Scheme.Modules.pullback g').obj F)) ≪≫
    L'.extendHomologyIso ComplexShape.embeddingUpNat
      (j := n + 1) (j' := ((n + 1 : ℕ) : ℤ)) rfl
  have hz'' := hz.of_iso (e'.symm ≪≫
    homologyBaseAlternatingCechComplexIso f' U' hU' _ haff' (n + 1)).symm
  have hs := ModuleCat.subsingleton_of_isZero hz''
  exact hs

/-- Over spectra, both sides are quasi-coherent. Their global sections are identified
by the unique map that takes pulled-back sections to pulled-back sections. -/
private theorem acyclicBaseChangeSpec [QuasiCompact f] [QuasiSeparated f]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (hflat : Stacks.AlgebraicGeometry.IsFlatOver f.toLRSHom.toShHom F)
    (hvan : ∀ i : ℕ, 0 < i → Subsingleton
      (((Stacks.AlgebraicGeometry.moduleGlobalSections X).rightDerived i).obj F)) :
    IsIso (pushforwardBaseChange H.w F) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have := isQuasicoherent_pullback_pushforward (Spec.map (CommRingCat.ofHom φ)) f F
  have := isQuasicoherent_pushforward_pullback H F
  apply isIso_of_bijective_app_top
  have : ((Scheme.Modules.pushforward f).obj F).IsQuasicoherent :=
    isQuasicoherent_pushforward_of_qcqs f F
  let : Algebra A B := φ.toAlgebra
  have hbc₂ := acyclicBaseChangeSections φ H F hflat hvan
  have hbc₁ := isBaseChange_pullbackSectionsBaseₗ (Spec.map (CommRingCat.ofHom φ))
    ((Scheme.Modules.pushforward f).obj F) φ (𝟙 _) (𝟙 _)
    (baseRingHom_comp_app _ _ _ _ IsPullback.of_id_snd)
    (isAffineOpen_top (Spec (.of A))) (isAffineOpen_top (Spec (.of B)))
    (isPushout_baseRingHom φ (𝟙 _) (𝟙 _) _ IsPullback.of_id_snd (isAffineOpen_top _))
  let := sectionsModule (𝟙 (Spec (.of B)))
    ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom φ))).obj
      ((Scheme.Modules.pushforward f).obj F)) (Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ ⊤)
  let := sectionsModule f' ((Scheme.Modules.pullback g').obj F) (g' ⁻¹ᵁ ⊤)
  let := baseSectionsModule g' F φ f' (g' ⁻¹ᵁ ⊤)
  let := isScalarTowerBaseSections g' F φ f' (g' ⁻¹ᵁ ⊤)
  let := baseSectionsModule (Spec.map (CommRingCat.ofHom φ))
    ((Scheme.Modules.pushforward f).obj F) φ (𝟙 (Spec (.of B)))
    (Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ ⊤)
  let := isScalarTowerBaseSections (Spec.map (CommRingCat.ofHom φ))
    ((Scheme.Modules.pushforward f).obj F) φ (𝟙 (Spec (.of B)))
    (Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ ⊤)
  let := sectionsModule f F ⊤
  obtain ⟨e₁, h₁⟩ : ∃ e : B ⊗[A] Γ(F, (⊤ : X.Opens)) ≃ₗ[B]
        Γ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom φ))).obj
          ((Scheme.Modules.pushforward f).obj F), Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ ⊤),
      ∀ (b : B) (a : Γ(F, (⊤ : X.Opens))), e (b ⊗ₜ[A] a) =
        b • pullbackSections (Spec.map (CommRingCat.ofHom φ))
          ((Scheme.Modules.pushforward f).obj F) ⊤ a :=
    exists_linearEquiv_tmul_congr
      (iM := sectionsModule (𝟙 (Spec (.of A))) ((Scheme.Modules.pushforward f).obj F) ⊤)
      (jM := sectionsModule f F ⊤) (sectionsModule_pushforward f F) rfl _
      (by
        let := sectionsModule (𝟙 (Spec (.of A))) ((Scheme.Modules.pushforward f).obj F) ⊤
        exact ⟨hbc₁.equiv, hbc₁.equiv_tmul⟩)
  let ψ : Γ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom φ))).obj
        ((Scheme.Modules.pushforward f).obj F), Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ ⊤) →ₗ[B]
      Γ((Scheme.Modules.pullback g').obj F, g' ⁻¹ᵁ ⊤) :=
    { toFun := fun y => (pushforwardBaseChange H.w F).app ⊤ y
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun b y => by
        refine (Scheme.Modules.Hom.app_smul (pushforwardBaseChange H.w F)
          ((baseRingHom (𝟙 (Spec (.of B))) ⊤).hom b) y).trans ?_
        exact congrArg (fun s : Γ(X', (⊤ : X'.Opens)) =>
          s • (show Γ((Scheme.Modules.pullback g').obj F, (⊤ : X'.Opens)) from
            (pushforwardBaseChange H.w F).app ⊤ y))
          (baseRingHom_pushforward_apply f' b) }
  exact bijective_of_tmul_normalisation e₁ h₁ hbc₂.equiv hbc₂.equiv_tmul ψ
    (pushforwardBaseChange_app_top_unit H.w F)

end Spec

open Stacks.AlgebraicGeometry

/-- Transport the comparison over affine schemes to their spectra of global sections. -/
private theorem acyclicBaseChangeAffine {X' X S' S : Scheme.{u}} {g' : X' ⟶ X}
    {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S} [IsAffine S] [IsAffine S']
    (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (F : X.Modules) [F.IsQuasicoherent]
    (hflat : IsFlatOver f.toLRSHom.toShHom F)
    (hvan : ∀ i : ℕ, 0 < i → Subsingleton
      (((moduleGlobalSections X).rightDerived i).obj F)) :
    IsIso ((AffinePushforward.baseChangeNatTrans h.w).app F) := by
  let φ : Γ(S, ⊤) →+* Γ(S', ⊤) := (Spec.preimage (S'.isoSpec.inv ≫ g ≫ S.isoSpec.hom)).hom
  have hφ : Spec.map (CommRingCat.ofHom φ) = S'.isoSpec.inv ≫ g ≫ S.isoSpec.hom := by
    simp only [φ, CommRingCat.ofHom_hom, Spec.map_preimage]
  have H₂ : IsPullback g' (f' ≫ S'.isoSpec.hom) (f ≫ S.isoSpec.hom)
      (Spec.map (CommRingCat.ofHom φ)) :=
    h.of_iso (Iso.refl _) (Iso.refl _) S'.isoSpec S.isoSpec (by simp) (by simp) (by simp)
      (by rw [hφ]; simp)
  refine AffineBaseChangeIso.isIso_baseChangeNatTrans_of_cornerIso h.w H₂.w (a := 𝟙 X') (b := 𝟙 X)
    (c := S'.isoSpec.hom) (d := S.isoSpec.inv) (by simp) (by simp) (by simp)
    (by rw [hφ]; simp) F ?_
  rw [Stacks.AlgebraicGeometry.FlatBaseChange.baseChangeNatTrans_app_eq_pushforwardBaseChange]
  have : ((Scheme.Modules.pullback (𝟙 X)).obj F).IsQuasicoherent :=
    AffineBaseChange.isQuasicoherent_pullback (𝟙 X) F
  exact acyclicBaseChangeSpec φ H₂ _
    (isFlatOver_of_moduleIso _ ((Scheme.Modules.pullbackId X).app F).symm
      (isFlatOver_comp_iso f S.isoSpec F hflat))
    (fun i hi => subsingleton_rightDerived_of_iso ((Scheme.Modules.pullbackId X).app F).symm i
      (hvan i hi))

open TauCeti.AlgebraicGeometry

/-- The degree-zero comparison in the acyclic flat pushforward base-change theorem. -/
@[blueprint "acyclic_flat_pushforward_comparison_degree_zero"]
theorem acyclicFlatPushforwardComparisonDegreeZero
    {C S C' T : Scheme.{u}} {π : C ⟶ S} {π' : C' ⟶ T}
    {g : T ⟶ S} {g' : C' ⟶ C} (square : IsPullback g' π' π g)
    [QuasiCompact π] (hDiag : IsAffineHom (CategoryTheory.Limits.pullback.diagonal π))
    (E : C.Modules) [E.IsQuasicoherent]
    (hFlat : ∀ (U : S.Opens) (hU : IsAffineOpen U)
      (V : C.Opens) (hV : IsAffineOpen V) (hVU : V ≤ π ⁻¹ᵁ U),
      letI : Module Γ(S, U) Γ(E, V) :=
        Module.compHom _ (π.appLE U V hVU).hom
      Module.Flat Γ(S, U) Γ(E, V))
    (hAcyclic : ∀ (U : S.Opens), IsAffineOpen U → ∀ (i : ℕ), 1 ≤ i →
      Subsingleton (Scheme.Modules.cohomologyOn E i (π ⁻¹ᵁ U))) :
    IsIso ((Scheme.Modules.pushforwardBaseChange square.toCommSq).app E) := by
  have : IsAffineHom (CategoryTheory.Limits.pullback.diagonal π) := hDiag
  have : QuasiSeparated π := ⟨inferInstance⟩
  have hFlatOver : Stacks.AlgebraicGeometry.IsFlatOver π.toLRSHom.toShHom E := by
    apply ((Stacks.AlgebraicGeometry.isFlatOver_tfae π E).out 1 2).mpr
    intro V hV U hU hVU
    exact hFlat U hU V hV hVU
  -- The two library comparisons are mates of the same pushforward square.
  have hmate : (Scheme.Modules.pushforwardBaseChange square.toCommSq).app E =
      (AffinePushforward.baseChangeNatTrans square.w).app E := by
    rw [FlatBaseChange.baseChangeNatTrans_app_eq_pushforwardBaseChange]
    apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv
      ((Scheme.Modules.pushforward π).obj E)
      ((Scheme.Modules.pushforward π').obj ((Scheme.Modules.pullback g').obj E))).injective
    rw [FlatBaseChange.homEquiv_pushforwardBaseChange, Adjunction.homEquiv_unit]
    exact Scheme.Modules.unit_comp_pushforward_map_pushforwardBaseChange_app square.toCommSq E
  rw [hmate]
  apply FlatBaseChangeCohomology.isIso_baseChangeNatTrans_of_affineBases square.w E
  intro U V hVU hU hV
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  have hres := (isPullback_morphismRestrict π U).flip
  have : QuasiCompact (π ∣_ U) := MorphismProperty.of_isPullback hres inferInstance
  have : QuasiSeparated (π ∣_ U) := MorphismProperty.of_isPullback hres inferInstance
  let W := π ⁻¹ᵁ U
  -- View affine opens of W as opens of C above the same affine open U.
  have : IsAffineHom (pullback.diagonal (terminal.from W.toScheme)) := by
    refine isAffineHom_diagonal_iff.mpr fun _ _ A _ B _ hA hB ↦ ?_
    apply (W.ι.isAffineOpen_iff_of_isOpenImmersion).mp
    rw [Stacks.Cohomology.BaseChangeCover.image_inf_of_isOpenImmersion]
    exact isAffineHom_diagonal_iff.mp hDiag U hU
      _ ((W.ι.image_le_opensRange A).trans W.opensRange_ι.le)
      _ ((W.ι.image_le_opensRange B).trans W.opensRange_ι.le)
      (W.ι.isAffineOpen_iff_of_isOpenImmersion.mpr hA)
      (W.ι.isAffineOpen_iff_of_isOpenImmersion.mpr hB)
  let F := (Scheme.Modules.pullback W.ι).obj E
  have : F.IsQuasicoherent := AffineBaseChange.isQuasicoherent_pullback W.ι E
  have hflat : IsFlatOver (π ∣_ U).toLRSHom.toShHom F :=
    isFlatOver_of_moduleIso _ ((Stacks.ProjectiveBundleQuotients.pullbackIso W.ι).app E).symm
      (@modulePullback_isFlatOver _ _ _ _ _ _ _ _ hres E ‹_› hFlatOver)
  refine acyclicBaseChangeAffine
    (FlatBaseChangeCohomology.isPullback_restrictBasesSquare square U hVU) F hflat ?_
  intro i hi
  have hv : Subsingleton (Scheme.Modules.cohomologyOn E i W) := hAcyclic U hU i hi
  have ht : Subsingleton (Scheme.Modules.cohomologyOn F i ⊤) :=
    (Equiv.subsingleton_congr (Equiv.ofBijective _ (W.cohomologyOnPullbackι_bijective E i))).mp hv
  have hg : Subsingleton (Scheme.Modules.Cohomology F i) :=
    (Equiv.subsingleton_congr (Scheme.Modules.cohomologyOnTopIso F i).addCommGroupIsoToAddEquiv.toEquiv).mp ht
  exact ModuleCat.subsingleton_of_isZero
    (Stacks.Cohomology.Cech.isZero_rightDerived_evaluation_of_isZero_hgroup W.toScheme ⊤ F i
      ((Stacks.Cohomology.ModuleComparison.isZero_schemeHgroupTop_iff_subsingleton_sheafH
        W.toScheme i F).mpr hg))

end HodgeAtoms
