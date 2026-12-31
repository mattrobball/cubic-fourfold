module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.isAffineChartDerivationAction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.isAffineChartDerivationAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.squareZeroSchemeLiftPerturbation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.canonicalDerivationActionUnique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.chartLiftCompatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.lift_change.perturbation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_perturbation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_perturbation
public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening



set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Subtract two fixed-source lifts in the prescribed torsor. The resulting module
section realizes the difference on every lifted chart simultaneously. -/
theorem fixedSourceChartPerturbation_exists
    {S Y T T' : Scheme.{u}} [IsAffine T] [IsAffine T']
    (i : T ⟶ T') (hi : Thickening i) (b' : T' ⟶ S)
    (q : Y ⟶ S) [Smooth q] {X X' : AlgSpace.{u}}
    (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T)
    (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (square : IsPullback j π π' (AlgSpace.ofScheme.map i))
    (flat : HoldsViaSome @Flat π'.hom)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    (torsor : AddTorsor
      (Sheaf.H ((SheafOfModules.toSheaf (O X)).obj
        (coefficientSheaf q (i ≫ b') ((Scheme.Modules.pullback i).obj i.ker.sheaf)
          (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
          X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf)) 0)
      {g : X' ⟶ AlgSpace.ofScheme.obj Y //
        j ≫ g = f ∧ g ≫ AlgSpace.ofScheme.map q = π' ≫ AlgSpace.ofScheme.map b'})
    (law : fixedSourceGlobalLiftTorsorActionLaw i hi b' q j π π' square f hf torsor) :
      let Lift := {g : X' ⟶ AlgSpace.ofScheme.obj Y //
        j ≫ g = f ∧ g ≫ AlgSpace.ofScheme.map q = π' ≫ AlgSpace.ofScheme.map b'}
      let F := (SheafOfModules.toSheaf (O X)).obj
        (coefficientSheaf q (i ≫ b') ((Scheme.Modules.pullback i).obj i.ker.sheaf)
          (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
          X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf)
      let N := coefficientSheaf q (i ≫ b') ((Scheme.Modules.pullback i).obj i.ker.sheaf)
          (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
          X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf
      ∀ (g k : Lift), ∃ δ : SheafOfModules.unit (O X) ⟶ N, ∀ A,
        fixedSourceChartPerturbation i hi b' q j π π' square f hf g k A
          (δ.val.app (op A) (1 : (O X).obj.obj (op A))) := by
  intro Lift F N g k
  letI := torsor
  let D : Sheaf.H F 0 := k -ᵥ g
  let d := AddCommGrpCat.uliftZMultiplesAddEquiv _
    ((constantSheafΓAdj (Et X) AddCommGrpCat.{u + 1}).homEquiv _ F
      (Abelian.Ext.addEquiv₀ D))
  let v : N.sections := ⟨fun A => F.ΓRes A d, fun f =>
    ConcreteCategory.congr_hom (F.ΓRes_map f) d⟩
  refine ⟨N.unitHomEquiv.symm v, fun A => ?_⟩
  rw [← SheafOfModules.unitHomEquiv_apply_coe, Equiv.apply_symm_apply]
  have h := (fixedSourceLift_vadd_iff_restrict i hi b' q j π π' square flat f hf
    torsor law g k D).mp (vsub_vadd k g) A
  let E := abelianSheafToGrpSheafObjEquiv F (op A)
  let z := E (.ofAdd (F.ΓRes (op A) d))
  dsimp only [fixedSourceChartPerturbation]
  erw [h]
  have hz : (E.symm z).toAdd = F.ΓRes (op A) d := by
    dsimp only [z]
    rw [MulEquiv.symm_apply_apply]
    rfl
  have hpert := canonicalDerivationAction_unique_perturbation i hi b' q j π π' square f hf
    (op A) z
  dsimp only at hpert
  erw [hz] at hpert
  exact hpert _

open MonoidalCategory MonoidalClosed

/-- Compare a representing section with an ordinary differential through a pairing square. -/
theorem traceKernel_chart_curry {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalClosed C]
    {A B L A' B' : C} (a : A ≅ A') (b : B ≅ B') (e : L ≅ (ihom A').obj B')
    (ev : A ⊗ L ⟶ B) (φ : A ⟶ B) (σ : 𝟙_ C ⟶ L) (δ : 𝟙_ C ⟶ (ihom A').obj B')
    (he : (a.hom ⊗ₘ e.hom) ≫ (ihom.ev A').app B' = ev ≫ b.hom)
    (hs : A ◁ σ ≫ ev = (ρ_ A).hom ≫ φ)
    (hd : φ ≫ b.hom = a.hom ≫ (ρ_ A').inv ≫ A' ◁ δ ≫ (ihom.ev A').app B') :
    σ ≫ e.hom = δ := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
  apply (cancel_epi (a.hom ▷ 𝟙_ C)).mp
  rw [whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc, ← tensorHom_def_assoc,
    he, ← Category.assoc, hs, Category.assoc, hd, ← rightUnitor_naturality_assoc,
    Iso.hom_inv_id_assoc]

end HodgeAtoms.Stack
