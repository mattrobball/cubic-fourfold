module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_global_section_order
import all HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_global_section_order
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback.api.pullback_domain
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.dominant_rational_section_pullback_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_chart_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.global_twist_choice
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.SheafifiedComparisonEtale
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomRegularSection

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local irreducible] inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism

/-- The pullback of the everywhere-defined representative of one gives a
global trivialization of the pulled-back unit module. -/
theorem pullback_global_unit_frame
    {X Y : StackInGroupoids.{0}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : AlgebraicGeometry.Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' A)) :
    let F := SheafOfModules.unit.{1} (structureSheaf Y.toSchPseudofunctor)
    let M := rationalSectionPullbackTarget φ hX hY F
    let v := rationalSectionRepresentative.pullback φ hX hY F fPts hfPts hfPtsEq hPullDense
      (rationalSectionRepresentativeOfHom F (𝟙 F))
    ∃ e : SheafOfModules.unit (structureSheaf X.toSchPseudofunctor) ≅ M,
      ∀ (A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) hA,
        (M.unitHomEquiv e.hom).val (op A) = v.sectionData.val (op ⟨A, hA⟩) := by
  intro F M v
  let r := rationalSectionRepresentativeOfHom F (𝟙 F)
  have htop : v.denseOpen.val = Set.univ := by
    dsimp only [v]
    rw [rationalSectionRepresentative.pullback_domain]
    rfl
  let a (A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
      denseOpenEtaleSubcategory X v.denseOpen := ⟨A, fun _ _ _ => by rw [htop]; trivial⟩
  let : Category (denseOpenEtaleSubcategory X v.denseOpen) := ObjectProperty.FullSubcategory.category _
  let t : M.sections := ⟨fun V => v.sectionData.val (op (a V.unop)), by
    intro V W g
    exact Functor.sections_property v.sectionData
      (ObjectProperty.homMk g.unop : a W.unop ⟶ a V.unop).op⟩
  obtain ⟨U, q, hq, hsurj⟩ := hY.exists_etale_atlas
  obtain ⟨P, i, j, hi, hiS, ⟨η⟩⟩ := exists_surjective_etale_chart_span φ hX hY U q hq hsurj
  have cover := coversTop_of_etale_surjective_schemeChart hX P i hi hiS
  have hv : IsIso (M.unitHomEquiv.symm t) := by
    apply Stacks.SheafOfModules.isIso_of_bijective_app_of_coversTop cover
    intro _ A k
    apply (Function.bijective_iff_existsUnique _).mpr
    intro m
    refine rationalSectionPullback_slice_frame φ hX hY F fPts hfPts hfPtsEq hPullDense r
      U q hq (fun _ _ _ => Set.mem_univ _) ?_ P i hi j η
      (fun _ _ _ => by rw [show _ = Set.univ from htop]; trivial) k m
    intro T _ b
    change ∃! x : (structureSheaf Y.toSchPseudofunctor).obj.obj (op T),
      x * 1 = (show (structureSheaf Y.toSchPseudofunctor).obj.obj (op T) from b)
    exact ⟨b, mul_one _, fun x h => (mul_one x).symm.trans h⟩
  refine ⟨asIso (M.unitHomEquiv.symm t), fun A hA => ?_⟩
  exact congrArg (fun w : M.sections => w.val (op A)) (M.unitHomEquiv.apply_symm_apply t)

end HodgeAtoms.Stack
