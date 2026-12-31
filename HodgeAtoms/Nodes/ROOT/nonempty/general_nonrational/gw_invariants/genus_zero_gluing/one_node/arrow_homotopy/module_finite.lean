module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.linearize_subquotient
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.module_chart
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Criterion
import Mathlib.RingTheory.OrzechProperty
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import Oka.Algebra.Category.ModuleCat.Sheaf.Generators
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Unit[" X "]" =>
  SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
local notation "Hcoh(" X "," i ")" =>
  DerivedCategory.homologyFunctor (DifferentialStackModules X) i

/-- A surjective endomorphism of a quasi-coherent module of finite type on a separated finite-type
Deligne–Mumford stack is an isomorphism. -/
theorem isIso_of_epi_finiteType {Z : StackOver S} (hZ : IsSeparatedDMFiniteType Z)
    (M : DifferentialStackModules Z.X)
    (hq : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)) M)
    (hf : M.IsFiniteType) (f : M ⟶ M) [Epi f] : IsIso f := by
  classical
  -- Where the sections of `M` are a finite module, the surjective map given by `f` is injective.
  have hinj : ∀ V : AlgebraicSpaceEtaleObject Z.X.toSchPseudofunctor, IsAffineEtaleObject V →
      Module.Finite ((structureSheafCommRing Z.X.toSchPseudofunctor).obj.obj (Opposite.op V))
        (M.val.obj (Opposite.op V)) → Function.Injective (f.val.app (Opposite.op V)).hom := by
    intro V hV hfin
    exact OrzechProperty.injective_of_surjective_endomorphism
      (R := (structureSheafCommRing Z.X.toSchPseudofunctor).obj.obj (Opposite.op V))
      (M := M.val.obj (Opposite.op V)) (f.val.app (Opposite.op V)).hom
      (affineSections_surjective_of_epi hZ.1 hq hq f V hV)
  -- These objects cover, so the kernel is zero.
  have hkerι : kernel.ι f = 0 := by
    apply SheafOfModules.Hom.ext
    ext W s
    apply M.isSheaf.isSeparated W.unop _ (coversByProperty_affineSections_finite hZ.1 hq hf W.unop)
      ((kernel.ι f).val.app (Opposite.op W.unop) s) 0
    rintro U a ⟨V, u, v, ⟨hV, hfin⟩, rfl⟩
    have hnat : (kernel.ι f).val.app (Opposite.op V) ((kernel f).val.map v.op s) =
        M.val.map v.op ((kernel.ι f).val.app (Opposite.op W.unop) s) :=
      PresheafOfModules.naturality_apply (kernel.ι f).val v.op s
    have h0 : f.val.app (Opposite.op V)
        ((kernel.ι f).val.app (Opposite.op V) ((kernel f).val.map v.op s)) = 0 :=
      SheafOfModules.val_app_apply_eq_zero_of_mem_kernel f (Opposite.op V) _
    have h1 : M.val.map v.op ((kernel.ι f).val.app (Opposite.op W.unop) s) = 0 := by
      rw [← hnat]
      exact hinj V hV hfin (h0.trans (map_zero _).symm)
    have h2 : M.val.presheaf.map v.op ((kernel.ι f).val.app (Opposite.op W.unop) s) = 0 := h1
    simp only [CategoryTheory.op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    rw [h2]
    simp only [map_zero]
  have : Mono f := Abelian.mono_of_kernel_ι_eq_zero f hkerι
  exact isIso_of_mono_of_epi f

/-- Over a Noetherian ring, a module with an injective map to a finite module is finite. -/
theorem moduleFinite_of_injective {A L N : Type*} [Ring A] [AddCommGroup L] [Module A L] [AddCommGroup N]
    [Module A N] (hA : IsNoetherianRing A) (hN : Module.Finite A N) (g : L →ₗ[A] N)
    (hg : Function.Injective g) : Module.Finite A L :=
  have := isNoetherian_of_isNoetherianRing_of_finite A N
  Module.Finite.of_injective g hg

/-- On a separated finite-type Deligne–Mumford stack, the kernel of a map from a quasi-coherent module of finite
type to a quasi-coherent module is of finite type. -/
theorem isFiniteType_kernel {Z : StackOver S} (hZ : IsSeparatedDMFiniteType Z) {M N : DifferentialStackModules Z.X}
    (hM : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)) M)
    (hN : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)) N)
    (hf : M.IsFiniteType) (f : M ⟶ N) : (kernel f).IsFiniteType := by
  have hK := HodgeAtoms.isQuasicoherent_of_isKernel hZ.1 hM hN f (kernel.ι f) (kernel.condition f)
    (kernelIsKernel f)
  refine isFiniteType_of_affineSections hZ.1 hK
    (fun W : {W : AlgebraicSpaceEtaleObject Z.X.toSchPseudofunctor // IsAffineEtaleObject W ∧
      Module.Finite ((structureSheafCommRing Z.X.toSchPseudofunctor).obj.obj (Opposite.op W))
        (M.val.obj (Opposite.op W))} => W.1) (fun W => W.2.1)
    (coversTop_affineSections_finite hZ.1 hM hf) (fun W => ?_)
  have hA := affineSections_isNoetherianRing
    ((dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff Z).2
      (by
        obtain ⟨h1, A, -, h2⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff Z).1 hZ.2.2
        exact ⟨h1, A, h2⟩)) W.1 W.2.1
  exact moduleFinite_of_injective hA W.2.2 ((kernel.ι f).val.app (Opposite.op W.1)).hom
    (SheafOfModules.kernel_ι_val_app_injective f _)

/-- The cohomology sheaves of the complex of a relative perfect obstruction theory on a separated
finite-type Deligne–Mumford stack are quasi-coherent of finite type. -/
theorem obstructionTheory_homology_finiteType {Z C : StackOver S} {d : ℤ}
    (hZ : IsSeparatedDMFiniteType Z) (hC : SmoothAlgebraicStackOfDimension C d)
    (P : StackOver.Hom Z C) (E : RelativePerfectObstructionTheory (X := Z.X) (Y := C.X) P.left hZ.1 hC.1) (i : ℤ) :
    SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor))
      (Hcoh(Z.X,i).obj (DerivedCategory.Q.obj E.resolution)) ∧
    ((Hcoh(Z.X,i).obj (DerivedCategory.Q.obj E.resolution)) :
      DifferentialStackModules Z.X).IsFiniteType := by
  classical
  have hZdm : IsDeligneMumford Z.X := hZ.1
  have := etaleSite_hasPullbacks Z.X.toSchPseudofunctor
  have := E.boundedBelow
  have := E.boundedAbove
  -- Finite type passes along epimorphisms of stack modules (the site has binary products).
  have hquot : ∀ {A B : DifferentialStackModules Z.X} (g : A ⟶ B) [Epi g]
      (hA : A.IsFiniteType), B.IsFiniteType := by
    intro A B g _ hA
    have := etaleSite_hasBinaryProducts Z.X hZdm
    have (Y : AlgebraicSpaceEtaleObject Z.X.toSchPseudofunctor) : Epi (g.over Y) :=
      inferInstance
    have := hA
    obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData A
    have := hσ
    exact {
      exists_localGeneratorsData := by
        exact ⟨σ.ofEpi g, inferInstance⟩ }
  -- Finite type of the two nonzero terms, from their finite locally free data.
  have hfin_m1 : (E.resolution.X (-1)).IsFiniteType := by
    obtain ⟨q, -, hq⟩ :=
      (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
        (E.resolution.X (-1))).mp E.finiteLocallyFreeMinusOne
    have := hq
    exact q.isFiniteType
  have hfin_0 : (E.resolution.X 0).IsFiniteType := by
    obtain ⟨q, -, hq⟩ :=
      (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
        (E.resolution.X 0)).mp E.finiteLocallyFreeZero
    have := hq
    exact q.isFiniteType
  -- Finite type transports along isomorphisms.
  have hfin_of_iso : ∀ {A B : DifferentialStackModules Z.X} (e : A ≅ B),
      A.IsFiniteType → B.IsFiniteType := by
    intro A B e hA
    have := hA
    obtain ⟨q, hq⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData A
    have := hq
    exact (q.ofIsIso e.hom).isFiniteType
  -- Finite type of a zero module from any finite type module.
  have hfinzero : ∀ {W : DifferentialStackModules Z.X}, IsZero W →
      (W.IsFiniteType) := by
    intro W hW
    have := hW
    have := etaleSite_hasBinaryProducts Z.X hZdm
    have : Epi (0 : E.resolution.X 0 ⟶ W) := ⟨fun g h _ => hW.eq_of_src g h⟩
    have (Y : AlgebraicSpaceEtaleObject Z.X.toSchPseudofunctor) :
        Epi ((0 : E.resolution.X 0 ⟶ W).over Y) := inferInstance
    have := hfin_0
    obtain ⟨σ, hσ⟩ :=
      SheafOfModules.IsFiniteType.exists_localGeneratorsData (E.resolution.X 0)
    have := hσ
    exact {
      exists_localGeneratorsData := by
        exact ⟨σ.ofEpi (0 : E.resolution.X 0 ⟶ W), inferInstance⟩ }
  -- Terms outside degrees -1 and 0 vanish.
  have hterm : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (E.resolution.X n) := by
    intro n hn1 hn0
    rcases lt_or_gt_of_ne hn1 with h | h
    · exact CochainComplex.isZero_of_isStrictlyGE E.resolution (-1) n h
    · have : 0 < n := by omega
      exact CochainComplex.isZero_of_isStrictlyLE E.resolution 0 n this
  have hqc_m1 : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor))
      (E.resolution.X (-1)) := by
    have := E.finiteLocallyFreeMinusOne.1
    infer_instance
  have hqc_0 : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor))
      (E.resolution.X 0) := by
    have := E.finiteLocallyFreeZero.1
    infer_instance
  have hqc_all : ∀ n : ℤ, SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor))
      (E.resolution.X n) := by
    intro n
    by_cases h1 : n = -1
    · subst h1; exact hqc_m1
    by_cases h0 : n = 0
    · subst h0; exact hqc_0
    · exact HodgeAtoms.isQuasicoherent_of_isZero hZdm hqc_0 (hterm n h1 h0)
  -- Quasi-coherence of homology, transferred along the derived/homotopy iso.
  have hqc_hom : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor))
      (E.resolution.homology i) :=
    HodgeAtoms.isQuasicoherent_homology hZdm E.resolution hqc_all i
  have e : (Hcoh(Z.X,i).obj (DerivedCategory.Q.obj E.resolution)) ≅
      E.resolution.homology i :=
    asIso ((DerivedCategory.homologyFunctorFactors (DifferentialStackModules Z.X) i).hom.app
      E.resolution)
  refine ⟨HodgeAtoms.isQuasicoherent_of_iso hZdm hqc_hom e.symm, ?_⟩
  -- Finite type of the homology sheaf, by degree.
  have hfin_hom : (E.resolution.homology i).IsFiniteType := by
    -- Cycles are kernels: transport finite type along the canonical iso.
    have hcyc_iso : ∀ k : ℤ, E.resolution.cycles k ≅
        kernel (E.resolution.d k (k + 1)) := by
      intro k
      have hC := E.resolution.cyclesIsKernel k (k + 1) (by simp)
      have hK := kernelIsKernel (E.resolution.d k (k + 1))
      let φ : E.resolution.cycles k ⟶ kernel (E.resolution.d k (k + 1)) :=
        (KernelFork.IsLimit.lift' hK (E.resolution.iCycles k)
          (E.resolution.iCycles_d k (k + 1))).1
      have hφ : φ ≫ kernel.ι (E.resolution.d k (k + 1)) = E.resolution.iCycles k :=
        (KernelFork.IsLimit.lift' hK _ _).2
      let ψ : kernel (E.resolution.d k (k + 1)) ⟶ E.resolution.cycles k :=
        (KernelFork.IsLimit.lift' hC (kernel.ι (E.resolution.d k (k + 1)))
          (kernel.condition _)).1
      have hψ : ψ ≫ E.resolution.iCycles k = kernel.ι (E.resolution.d k (k + 1)) :=
        (KernelFork.IsLimit.lift' hC _ _).2
      refine { hom := φ, inv := ψ, hom_inv_id := ?_, inv_hom_id := ?_ }
      · rw [← cancel_mono (E.resolution.iCycles k), Category.assoc, hψ, hφ,
          Category.id_comp]
      · rw [← cancel_mono (kernel.ι (E.resolution.d k (k + 1))), Category.assoc, hφ, hψ,
          Category.id_comp]
    by_cases hi0 : i = 0
    · subst hi0
      -- Cycles in degree 0 are the kernel of the zero map to the vanishing degree-1 term.
      have hX1 : IsZero (E.resolution.X 1) := hterm 1 (by norm_num) (by norm_num)
      have hd0 : E.resolution.d 0 (0 + 1) = 0 :=
        (hterm 1 (by norm_num) (by norm_num)).eq_of_tgt _ _
      have e0 : E.resolution.cycles 0 ≅ E.resolution.X 0 := by
        refine (hcyc_iso 0).trans ?_
        rw [hd0]
        exact kernelZeroIsoSource
      have hc0 : (E.resolution.cycles 0).IsFiniteType :=
        hfin_of_iso e0.symm hfin_0
      exact hquot (E.resolution.homologyπ 0) hc0
    by_cases him1 : i = -1
    · subst him1
      -- Cycles in degree -1 are the kernel of `d : E⁻¹ → E⁰`, finite type since `Z`
      -- is noetherian (checked on affine étale charts).
      have hcycm1 : (E.resolution.cycles (-1)).IsFiniteType :=
        hfin_of_iso (hcyc_iso (-1)).symm
          (isFiniteType_kernel hZ hqc_m1 (hqc_all _) hfin_m1 (E.resolution.d (-1) (-1 + 1)))
      exact hquot (E.resolution.homologyπ (-1)) hcycm1
    · have hz : IsZero (E.resolution.homology i) :=
        IsZero.of_epi (E.resolution.homologyπ i)
          (IsZero.of_mono (E.resolution.iCycles i) (hterm i him1 hi0))
      exact hfinzero hz
  exact hfin_of_iso e.symm hfin_hom

end HodgeAtoms.Stack
