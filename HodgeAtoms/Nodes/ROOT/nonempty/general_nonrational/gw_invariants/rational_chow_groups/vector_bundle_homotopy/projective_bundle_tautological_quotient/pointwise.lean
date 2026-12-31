module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.dual_map_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.scheme_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_determinant_iso.short_exact_dual_of_locally_free
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleSplitting.KernelConstantRank
import StacksFrontier.AlgebraicGeometry.ModuleDescent.InvertibleInput
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section ProjTautQuotPointwise

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
    (F.pullback x).rank t = ρ)

/-- The tautological line object has constant rank 1. -/
private theorem tautologicalLineObj_rank_one
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck)
    (t : y.base) :
    (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).rank t = 1 :=
  (stackTautologicalLineSubbundle Y hY F hF).line_rank_eq y t

/-- The dual of the tautological line object is invertible. -/
private theorem tautologicalLineObj_dual_isInvertible
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    Stacks.SheafOfModules.IsInvertible y.base.presheaf y.base.ringCatSheaf.property
      (FiniteLocallyFreeSheaf.dual (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)).obj := by
  let L := FiniteLocallyFreeSheaf.dual (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F)
    (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)
  have hr : ∀ t : y.base, L.rank t = 1 := fun t => by
    rw [FiniteLocallyFreeSheaf.rank_dual_apply]
    exact tautologicalLineObj_rank_one Y hY F hF y t
  exact Stacks.ModuleDescent.isInvertible_of_isFiniteLocallyFreeOfRank_one y.base L.obj
    (isFiniteLocallyFreeOfRank_of_forall_rank_eq L 1 hr)

/-- The kernel of the dual tautological inclusion at a test point, as a finite locally free
sheaf. -/
private noncomputable def projTautKernelFLF (hρ : 1 ≤ ρ)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    FiniteLocallyFreeSheaf y.base :=
  let M := FiniteLocallyFreeSheaf.dual (F.pullback (stackProjTestPoint Y hY
    (stackFiniteLocallyFree_toEtale F)
    (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y))
  have hM : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M.obj ((ρ - 1) + 1) :=
    isFiniteLocallyFreeOfRank_of_forall_rank_eq M ((ρ - 1) + 1) fun t => by
      rw [FiniteLocallyFreeSheaf.rank_dual_apply, hF, Nat.sub_add_cancel hρ]
  have hker := Stacks.ProjectiveBundleSplitting.isFiniteLocallyFreeOfRank_kernel_of_epi_isInvertible_pred
    (projTautDualMap Y hY F hF y).hom
    (projTautDualMap_epi Y hY F hF y)
    (tautologicalLineObj_dual_isInvertible Y hY F hF y)
    (ρ - 1) hM
  ⟨kernel (projTautDualMap Y hY F hF y).hom, isFiniteLocallyFree_of_stacks_of_rank _ (ρ - 1) hker⟩

/-- The kernel of the dual tautological inclusion has constant rank `ρ - 1`. -/
private theorem projTautKernelFLF_rank (hρ : 1 ≤ ρ)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck)
    (t : y.base) :
    (projTautKernelFLF Y hY F hF hρ y).rank t = ρ - 1 := by
  let M := FiniteLocallyFreeSheaf.dual (F.pullback (stackProjTestPoint Y hY
    (stackFiniteLocallyFree_toEtale F)
    (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y))
  have hM : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M.obj ((ρ - 1) + 1) :=
    isFiniteLocallyFreeOfRank_of_forall_rank_eq M ((ρ - 1) + 1) fun s => by
      rw [FiniteLocallyFreeSheaf.rank_dual_apply, hF, Nat.sub_add_cancel hρ]
  have hker := Stacks.ProjectiveBundleSplitting.isFiniteLocallyFreeOfRank_kernel_of_epi_isInvertible_pred
    (projTautDualMap Y hY F hF y).hom
    (projTautDualMap_epi Y hY F hF y)
    (tautologicalLineObj_dual_isInvertible Y hY F hF y)
    (ρ - 1) hM
  exact rank_eq_of_isFiniteLocallyFreeOfRank_sheaf (projTautKernelFLF Y hY F hF hρ y) (ρ - 1) hker t

/-- The quotient map at a test point to the dual of the kernel of the dual inclusion. -/
private noncomputable def projTautQuotπ' (hρ : 1 ≤ ρ)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    F.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y) ⟶
      (projTautKernelFLF Y hY F hF hρ y).dual :=
  doubleDualKernelMap (ObjectProperty.homMk (kernel.ι (projTautDualMap Y hY F hF y).hom))

/-- At a test point, the tautological inclusion followed by the quotient map to the dual of
the kernel of the dual inclusion is zero. -/
private theorem projTautIncl_comp_quotπ' (hρ : 1 ≤ ρ)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    (projTautInclFLF Y hY F hF y).hom ≫ (projTautQuotπ' Y hY F hF hρ y).hom = 0 :=
  let E := F.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
    (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)
  let K := projTautKernelFLF Y hY F hF hρ y
  let k : K ⟶ E.dual := ObjectProperty.homMk (kernel.ι (projTautDualMap Y hY F hF y).hom)
  comp_doubleDualKernelMap_zero (projTautInclFLF Y hY F hF y) k
    (by
      rw [← projTautDualMap_hom Y hY F hF y]
      exact kernel.condition (projTautDualMap Y hY F hF y).hom)

/-- At a test point, the tautological inclusion followed by the quotient map to the dual of
the kernel of the dual inclusion is short exact. -/
private theorem projTautSchemeShortExact' (hρ : 1 ≤ ρ)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    (ShortComplex.mk (projTautInclFLF Y hY F hF y).hom
      (projTautQuotπ' Y hY F hF hρ y).hom
      (projTautIncl_comp_quotπ' Y hY F hF hρ y)).ShortExact := by
  have : Epi (projTautDualMap Y hY F hF y).hom := projTautDualMap_epi Y hY F hF y
  let L := tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F)
    (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y
  let E := F.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
    (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)
  have hkerSE : (ShortComplex.mk (kernel.ι (projTautDualMap Y hY F hF y).hom)
      (projTautDualMap Y hY F hF y).hom
      (kernel.condition (projTautDualMap Y hY F hF y).hom)).ShortExact :=
    { exact := ShortComplex.exact_kernel (projTautDualMap Y hY F hF y).hom
      mono_f := inferInstance
      epi_g := inferInstance }
  have : L.dual.obj.IsLocallyFree := inferInstance
  have : L.dual.obj.IsFiniteType := inferInstance
  obtain ⟨hzero, hdualSE⟩ := HodgeAtoms.shortExactDualOfLocallyFree
    (D := L.dual.obj)
    (kernel.ι (projTautDualMap Y hY F hF y).hom)
    (projTautDualMap Y hY F hF y).hom
    (kernel.condition (projTautDualMap Y hY F hF y).hom)
    hkerSE
  let e : ShortComplex.mk (projTautInclFLF Y hY F hF y).hom
      (projTautQuotπ' Y hY F hF hρ y).hom
      (projTautIncl_comp_quotπ' Y hY F hF hρ y) ≅
    ShortComplex.mk
      ((MonoidalClosed.pre (projTautDualMap Y hY F hF y).hom).app (𝟙_ y.base.Modules))
      ((MonoidalClosed.pre (kernel.ι (projTautDualMap Y hY F hF y).hom)).app (𝟙_ y.base.Modules))
      hzero :=
    ShortComplex.isoMk
      ((ObjectProperty.ι _).mapIso L.evalIso)
      ((ObjectProperty.ι _).mapIso E.evalIso)
      (Iso.refl _)
      (by
        change L.evalIso.hom.hom ≫ (MonoidalClosed.pre (projTautDualMap Y hY F hF y).hom).app (𝟙_ y.base.Modules) =
          (projTautInclFLF Y hY F hF y).hom ≫ E.evalIso.hom.hom
        rw [FiniteLocallyFreeSheaf.evalIso_hom_hom, FiniteLocallyFreeSheaf.evalIso_hom_hom,
          projTautDualMap_hom Y hY F hF y]
        exact (TauCeti.doubleDualMap_naturality (projTautInclFLF Y hY F hF y).hom).symm)
      (by
        change E.evalIso.hom.hom ≫ (MonoidalClosed.pre (kernel.ι (projTautDualMap Y hY F hF y).hom)).app (𝟙_ y.base.Modules) =
          (projTautQuotπ' Y hY F hF hρ y).hom ≫ 𝟙 _
        rw [Category.comp_id, projTautQuotπ']
        exact (doubleDualKernelMap_hom
          (E := E) (K := projTautKernelFLF Y hY F hF hρ y)
          (ObjectProperty.homMk (kernel.ι (projTautDualMap Y hY F hF y).hom))).symm)
  exact (ShortComplex.shortExact_iff_of_iso e).2 hdualSE

/-- The cokernel of the tautological inclusion at a test point is the dual of the kernel of
the dual inclusion. -/
private noncomputable def projTautCokIso (hρ : 1 ≤ ρ)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    cokernel (projTautInclFLF Y hY F hF y).hom ≅
      ((projTautKernelFLF Y hY F hF hρ y).dual).obj :=
  ((projTautSchemeShortExact' Y hY F hF hρ y).gIsCokernel.coconePointUniqueUpToIso
    (colimit.isColimit _)).symm

/-- The tautological quotient at a test point, as a finite locally free sheaf. -/
noncomputable def projTautQuotObj (hρ : 1 ≤ ρ)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    FiniteLocallyFreeSheaf y.base :=
  ⟨cokernel (projTautInclFLF Y hY F hF y).hom,
    (Scheme.Modules.isFiniteLocallyFree y.base).prop_of_iso
      (projTautCokIso Y hY F hF hρ y).symm
      (projTautKernelFLF Y hY F hF hρ y).dual.property⟩

/-- The tautological quotient at a test point has constant rank `ρ - 1`. -/
theorem projTautQuotObj_rank (hρ : 1 ≤ ρ)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck)
    (t : y.base) :
    (projTautQuotObj Y hY F hF hρ y).rank t = ρ - 1 := by
  have h1 := FiniteLocallyFreeSheaf.rank_eq_of_iso (E := projTautQuotObj Y hY F hF hρ y)
    (F := (projTautKernelFLF Y hY F hF hρ y).dual) (projTautCokIso Y hY F hF hρ y)
  rw [show (projTautQuotObj Y hY F hF hρ y).rank t =
      ((projTautKernelFLF Y hY F hF hρ y).dual).rank t from congrFun (congrArg DFunLike.coe h1) t]
  rw [FiniteLocallyFreeSheaf.rank_dual_apply]
  exact projTautKernelFLF_rank Y hY F hF hρ y t

/-- The underlying scheme module of `projTautQuotObj` is the cokernel of `projTautInclFLF`. -/
theorem projTautQuotObj_obj (hρ : 1 ≤ ρ)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    (projTautQuotObj Y hY F hF hρ y).obj = cokernel (projTautInclFLF Y hY F hF y).hom := by
  rfl

/-- The quotient map at a test point. -/
noncomputable def projTautQuotπ (hρ : 1 ≤ ρ)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    F.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y) ⟶
      projTautQuotObj Y hY F hF hρ y :=
  ObjectProperty.homMk (cokernel.π (projTautInclFLF Y hY F hF y).hom)

/-- The underlying module morphism of `projTautQuotπ` is the cokernel projection. -/
theorem projTautQuotπ_hom (hρ : 1 ≤ ρ)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    (projTautQuotπ Y hY F hF hρ y).hom =
      cokernel.π (projTautInclFLF Y hY F hF y).hom ≫
        eqToHom (projTautQuotObj_obj Y hY F hF hρ y).symm := by
  rfl

/-- At a test point, the tautological inclusion followed by the quotient map is short exact
over the test scheme. -/
theorem projTautSchemeShortExact (hρ : 1 ≤ ρ)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    (ShortComplex.mk (projTautInclFLF Y hY F hF y).hom
      (projTautQuotπ Y hY F hF hρ y).hom
      (show (projTautInclFLF Y hY F hF y).hom ≫ (projTautQuotπ Y hY F hF hρ y).hom = 0 from by
        rw [projTautQuotπ_hom, ← Category.assoc, cokernel.condition, Limits.zero_comp])).ShortExact := by
  let S₁ := ShortComplex.mk (projTautInclFLF Y hY F hF y).hom
    (projTautQuotπ' Y hY F hF hρ y).hom
    (projTautIncl_comp_quotπ' Y hY F hF hρ y)
  let S₂ := ShortComplex.mk (projTautInclFLF Y hY F hF y).hom
    (projTautQuotπ Y hY F hF hρ y).hom
    (show (projTautInclFLF Y hY F hF y).hom ≫ (projTautQuotπ Y hY F hF hρ y).hom = 0 from by
      rw [projTautQuotπ_hom, ← Category.assoc, cokernel.condition, Limits.zero_comp])
  let e : S₂ ≅ S₁ := ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (projTautCokIso Y hY F hF hρ y) (by simp [S₁, S₂])
    (by
      change 𝟙 _ ≫ (projTautQuotπ' Y hY F hF hρ y).hom =
        cokernel.π (projTautInclFLF Y hY F hF y).hom ≫ (projTautCokIso Y hY F hF hρ y).hom
      rw [Category.id_comp]
      exact (IsColimit.comp_coconePointUniqueUpToIso_inv
        (projTautSchemeShortExact' Y hY F hF hρ y).gIsCokernel
        (colimit.isColimit _) .one).symm)
  exact (ShortComplex.shortExact_iff_of_iso e).2 (projTautSchemeShortExact' Y hY F hF hρ y)

end ProjTautQuotPointwise

end HodgeAtoms.Stack
