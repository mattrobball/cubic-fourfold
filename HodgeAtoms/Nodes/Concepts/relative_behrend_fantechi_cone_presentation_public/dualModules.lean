module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Dual
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Closed
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_test_module_etale_sections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module.api
import HodgeAtoms.Nodes.change.finite_locally_free_transition_id_of_comp
import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.TensorHomAdjunction

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Realize a small étale module of constant rank `ρ` by a Cartesian module:
the test modules of the module, assembled by the Cartesian constructor, have
constant rank `ρ` at every point, and the small étale realization of the
assembled module is isomorphic to the given module. -/
theorem stackFiniteLocallyFree_ofEtale_hasRank {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)) (ρ : ℕ)
    (hr : EtaleModuleHasRank L ρ) :
    ∃ E : StackFiniteLocallyFreeModule Y,
      (∀ (x : Y.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = ρ) ∧
      Nonempty (stackFiniteLocallyFree_toEtale E ≅ L) := by
  let obj := fun x : Y.toSchPseudofunctor.CoGrothendieck =>
    projectiveBundleTestModule hY L hr (projectiveBundlePoint x)
  let tr : ∀ {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x),
      (FiniteLocallyFreeSheaf.pullback a.base).obj (obj x) ≅ obj x' :=
    fun {_ _} a => stackProjNativeComparison Y hY L hr a
  have hi : ∀ x, tr (𝟙 x) = (FiniteLocallyFreeSheaf.pullbackId x.base).app (obj x) := by
    intro x
    apply finiteLocallyFree_transition_id_of_comp
    have htr : ∀ (a b : x ⟶ x), a = b → HEq (tr a).hom (tr b).hom := by
      rintro a _ rfl
      rfl
    have he : (tr (𝟙 x)).hom = (tr (𝟙 x ≫ 𝟙 x)).hom :=
      eq_of_heq (htr _ _ (Category.id_comp (𝟙 x)).symm)
    exact he.trans (stackProjNativeComparison_comp_hom hY L hr (𝟙 x) (𝟙 x))
  have hc : ∀ {x'' x' x : Y.toSchPseudofunctor.CoGrothendieck}
      (a : x'' ⟶ x') (b : x' ⟶ x), tr (a ≫ b) =
        ((FiniteLocallyFreeSheaf.pullbackComp a.base b.base).symm.app (obj x) ≪≫
          (FiniteLocallyFreeSheaf.pullback a.base).mapIso (tr b)) ≪≫ tr a := by
    intro x'' x' x a b
    apply Iso.ext
    simp only [Iso.trans_hom, Category.assoc]
    exact stackProjNativeComparison_comp_hom hY L hr a b
  let E := stackFiniteLocallyFree_ofTrans (Z := Y) obj tr hi hc
  refine ⟨E, ?_, stackFiniteLocallyFree_toEtale_of_localIso E L
    (nativeTestModule_etaleSections hY L hr hi hc)⟩
  intro x t
  change (obj x).rank t = ρ
  exact (FiniteLocallyFreeSheaf.isConstantRank_iff (obj x) ρ).mp
    (projectiveBundleTestModule_isConstantRank hY L hr (projectiveBundlePoint x)) t

section DualFrames

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  {R : Sheaf J CommRingCat.{u}} {X : C}

local instance : MonoidalCategory (SheafOfModules.{u} ((ringCatSheaf R).over X)) :=
  TauCeti.SheafOfModules.monoidalCategory (R.over X)

local instance : MonoidalClosed (SheafOfModules.{u} ((ringCatSheaf R).over X)) :=
  TauCeti.SheafOfModules.monoidalClosed (R.over X)

/-- Locally free frames for the dual of a module from locally free frames for
the module: on each slice of the cover, transport the free generators along
the dual-free identification, dualization of the frame isomorphism, and the
restriction formula for the dual. -/
theorem dual_localGeneratorsData {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X : C, (J.over X).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    {R : Sheaf J CommRingCat.{u}} (N : SheafOfModules.{u} (ringCatSheaf R)) {ρ : ℕ}
    (q : N.LocalGeneratorsData.{u}) (hq : q.IsLocallyFreeData)
    (hr : ∀ i, Nonempty ((q.generators i).I ≃ Fin ρ)) :
    ∃ q' : N.dual.LocalGeneratorsData.{u}, q'.IsLocallyFreeData ∧
      ∀ i, Nonempty ((q'.generators i).I ≃ Fin ρ) := by
  let σ' : ∀ i, ((N.dual).over (q.X i)).GeneratingSections := fun i =>
    let σ := q.generators i
    haveI : IsIso σ.π := hq.isIso i
    haveI : Finite σ.I := (hr i).some.finite_iff.mpr inferInstance
    let e1 : SheafOfModules.free (R := (ringCatSheaf R).over (q.X i)) σ.I ≅
        (ihom (N.over (q.X i))).obj (SheafOfModules.unit ((ringCatSheaf R).over (q.X i))) :=
      (TauCeti.SheafOfModules.dualFreeIso (R := R.over (q.X i)) σ.I).symm ≪≫
        (Stacks.CategoryTheory.MonoidalClosed.preIso (asIso σ.π)).symm.app _
    let e2 : (ihom (N.over (q.X i))).obj (SheafOfModules.unit ((ringCatSheaf R).over (q.X i))) ≅
        (N.dual).over (q.X i) :=
      (SheafOfModules.overDualIso (R := R) (X := q.X i) N).symm
    (SheafOfModules.free.generatingSections σ.I).equivOfIso (e1 ≪≫ e2)
  refine ⟨{ I := q.I, X := q.X, coversTop := q.coversTop, generators := σ' }, ⟨fun i => ?_⟩,
    fun i => hr i⟩
  haveI : Finite (q.generators i).I := (hr i).some.finite_iff.mpr inferInstance
  have hπ : (σ' i).π =
      (SheafOfModules.free.generatingSections (q.generators i).I).π ≫
        ((TauCeti.SheafOfModules.dualFreeIso (R := R.over (q.X i)) (q.generators i).I).symm ≪≫
          (Stacks.CategoryTheory.MonoidalClosed.preIso (asIso (q.generators i).π)).symm.app _ ≪≫
          (SheafOfModules.overDualIso (R := R) (X := q.X i) N).symm).hom := by
    simp only [σ', SheafOfModules.GeneratingSections.equivOfIso_apply_π, Iso.trans_hom,
      Category.assoc]
  rw [hπ, SheafOfModules.free.generatingSections_π]
  simp only [Category.id_comp]
  infer_instance

end DualFrames

end HodgeAtoms.Stack
