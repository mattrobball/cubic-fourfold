module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relProjDegreeOneQuotient_epi
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
public import StacksFrontier.Topology.Sheaves.Modules.FiniteLocallyFreePresentation
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- A finite locally free sheaf of constant pointwise rank `r` is `IsFiniteLocallyFreeOfRank r`. -/
theorem isFiniteLocallyFreeOfRank_of_forall_rank_eq
    {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X) (r : ℕ)
    (hr : ∀ t : X, E.rank t = r) :
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E.obj r := by
  choose U hU σ hσ hfin using E.exists_generatingSections
  let q : SheafOfModules.LocalGeneratorsData.{u, u, u, u} E.obj :=
    { I := X
      X := U
      coversTop := (Opens.coversTop_iff X U).mpr <|
        eq_top_iff.mpr fun t _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨t, hU t⟩
      generators := σ }
  have hq : SheafOfModules.LocalGeneratorsData.IsLocallyFreeData.{u, u, u, u} q :=
    { isIso := hσ }
  refine { exists_isFiniteLocallyFreeOfRankData := ⟨q, hq, fun t => ?_⟩ }
  have : IsIso (σ t).π := hσ t
  have : Finite (σ t).I := hfin t
  have hcard : Nat.card (σ t).I = r := by
    rw [← FiniteLocallyFreeSheaf.rank_apply_eq_natCard E (hU t) (σ t), hr t]
  exact ⟨Finite.equivFinOfCardEq hcard⟩

/-- A finite locally free sheaf that is `IsFiniteLocallyFreeOfRank r` has pointwise rank `r`. -/
theorem rank_eq_of_isFiniteLocallyFreeOfRank_sheaf
    {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X) (r : ℕ)
    (hE : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E.obj r)
    (t : X) :
    E.rank t = r := by
  obtain ⟨q, hq, hcard⟩ := hE.exists_isFiniteLocallyFreeOfRankData
  obtain ⟨i, hi⟩ := ((Opens.coversTop_iff _ _).1 q.coversTop).exists_mem t
  have : IsIso (q.generators i).π := hq.isIso i
  rw [FiniteLocallyFreeSheaf.rank_apply_eq_natCard E hi (q.generators i)]
  rw [Nat.card_congr (hcard i).some, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A `Stacks` finite locally free sheaf of fixed rank is finite locally free in TauCeti's
sense. -/
theorem isFiniteLocallyFree_of_stacks_of_rank
    {X : Scheme.{u}} (M : X.Modules) (r : ℕ)
    (hM : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r) :
    Scheme.Modules.isFiniteLocallyFree X M := by
  obtain ⟨q, hq, hcard⟩ := hM.exists_isFiniteLocallyFreeOfRankData
  have hfin : q.IsFiniteType :=
    { isFiniteType := fun i => { finite := Finite.of_equiv (Fin r) (hcard i).some.symm } }
  exact (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
    (R := X.sheaf) M).2 ⟨q, hq, hfin⟩

/-- Given `k : K ⟶ E^∨`, produce `E ⟶ K^∨` via the canonical bidual isomorphism `E ≅ E^{∨∨}`. -/
def doubleDualKernelMap {X : Scheme.{u}}
    {E K : FiniteLocallyFreeSheaf X} (k : K ⟶ E.dual) : E ⟶ K.dual :=
  ObjectProperty.homMk
    (E.evalIso.hom.hom ≫ (MonoidalClosed.pre k.hom).app (𝟙_ X.Modules))

/-- The underlying morphism of sheaves of modules of `doubleDualKernelMap`. -/
theorem doubleDualKernelMap_hom {X : Scheme.{u}}
    {E K : FiniteLocallyFreeSheaf X} (k : K ⟶ E.dual) :
    (doubleDualKernelMap k).hom =
      E.evalIso.hom.hom ≫ (MonoidalClosed.pre k.hom).app (𝟙_ X.Modules) := by
  rfl

/-- If `k ≫ i^∨ = 0` on underlying sheaves of modules, then `i ≫ doubleDualKernelMap k = 0`. -/
theorem comp_doubleDualKernelMap_zero {X : Scheme.{u}}
    {L E K : FiniteLocallyFreeSheaf X} (i : L ⟶ E) (k : K ⟶ E.dual)
    (hzero : k.hom ≫ (MonoidalClosed.pre i.hom).app (𝟙_ X.Modules) = 0) :
    i.hom ≫ (doubleDualKernelMap k).hom = 0 := by
  change i.hom ≫ E.evalIso.hom.hom ≫ (MonoidalClosed.pre k.hom).app (𝟙_ X.Modules) = 0
  rw [FiniteLocallyFreeSheaf.evalIso_hom_hom]
  have hnat : i.hom ≫ TauCeti.doubleDualMap E.obj =
      TauCeti.doubleDualMap L.obj ≫
        (MonoidalClosed.pre ((MonoidalClosed.pre i.hom).app (𝟙_ X.Modules))).app (𝟙_ X.Modules) :=
    TauCeti.doubleDualMap_naturality i.hom
  rw [← Category.assoc, hnat, Category.assoc]
  have hpre : (MonoidalClosed.pre ((MonoidalClosed.pre i.hom).app (𝟙_ X.Modules))).app (𝟙_ X.Modules) ≫
      (MonoidalClosed.pre k.hom).app (𝟙_ X.Modules) =
      (MonoidalClosed.pre (k.hom ≫ (MonoidalClosed.pre i.hom).app (𝟙_ X.Modules))).app (𝟙_ X.Modules) := by
    rw [MonoidalClosed.pre_map]
    rfl
  rw [hpre, hzero]
  have hpre0 : (MonoidalClosed.pre (0 : K.obj ⟶ (ihom L.obj).obj (𝟙_ X.Modules))).app
      (𝟙_ X.Modules) = 0 := by
    apply ((ihom.adjunction K.obj).homEquiv _ _).symm.injective
    change MonoidalClosed.uncurry ((MonoidalClosed.pre 0).app (𝟙_ X.Modules)) =
      MonoidalClosed.uncurry 0
    simp [MonoidalClosed.pre]
  rw [hpre0]
  exact Limits.comp_zero

end HodgeAtoms.Stack
