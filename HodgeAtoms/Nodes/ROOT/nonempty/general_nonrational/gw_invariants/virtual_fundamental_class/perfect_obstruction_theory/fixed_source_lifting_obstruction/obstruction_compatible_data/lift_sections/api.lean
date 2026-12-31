module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.canonicalDerivationActionUnique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.global_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_delta_comparison.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_delta_comparison.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.isAffineChartDerivationAction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.lift_change.chart_map
import Mathlib.CategoryTheory.Sites.CoversTop.Basic

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "Charts" X => (InducedCategory (AlgebraicSpaceEtaleObject
    (ofAlgSpace X).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)

variable {S T T' Y : Scheme.{u}}
    [IsAffine T] [IsAffine T'] (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    (b' : T' ⟶ S)
    (q : Y ⟶ S) [Smooth q]
    {X X' : AlgSpace.{u}} (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T)
    (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (square : IsPullback j π π' (AlgSpace.ofScheme.map i))
    (proper : IsProperHom π.hom)
    (flat : HoldsViaSome @Flat π'.hom)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b'))

include hi square proper flat in
/-- Chart restrictions detect global lifts and carry their chosen action to translation. -/
theorem fixedSourceLift_chart_sections :
    letI : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) :=
      hasExt_of_enoughInjectives _
    let Lift := {g : X' ⟶ AlgSpace.ofScheme.obj Y //
      j ≫ g = f ∧ g ≫ AlgSpace.ofScheme.map q = π' ≫ AlgSpace.ofScheme.map b'}
    let p := AlgSpace.ofScheme.map q
    let X₀ := Over.mk (π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    let X₁ := Over.mk (π' ≫ AlgSpace.ofScheme.map b')
    let f₀ : X₀ ⟶ Over.mk p := Over.homMk f hf
    let j₀ : X₀ ⟶ X₁ := Over.homMk j (by
      change j ≫ π' ≫ AlgSpace.ofScheme.map b' = π ≫ AlgSpace.ofScheme.map (i ≫ b')
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, square.w])
    let hj := squareZeroBaseChange_nilpotent i hi j π π' square
    let L := algebraicSpaceLocalLiftSheaf p f₀ j₀ hj
    let F := (SheafOfModules.toSheaf (O X)).obj
      (coefficientSheaf q (i ≫ b')
        ((Scheme.Modules.pullback i).obj i.ker.sheaf)
        (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
        X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf)
    let inv := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
    let lift := inv.choose
    ∃ r : Lift → L.obj.sections,
      Function.Injective r ∧
      (∀ (g : Lift) (V : Charts X) (s : L.obj.obj (op V)),
        let V' := lift.functor.obj V
        s = (r g).val (op V) ↔
          AlgSpace.ofScheme.preimage (V'.chart.inv ≫ s.val.left) =
            schemeChartToBase V' (ofPresheafHom g.val.hom)) ∧
      (∀ (g : Lift) (D : Sheaf.H F 0) (V : Charts X),
        let torsor := ((fixedSourceObstructionClass_eq_zero_iff_exists_global_lift
          i hi b' q j π π' square proper flat f hf).2 g).choose
        let act := torsor.toAddAction.toAddSemigroupAction.toVAdd
        let a := abelianSheafToGrpSheafObjEquiv F (op V)
          (.ofAdd (F.ΓRes (op V) (PseudoTorsor.hZeroEquivGamma.{u+1,0,u+1,u+1} F D)))
        (r (act.vadd D g)).val (op V) =
          canonicalDerivationTranslate i hi b' q j π π' square f hf (op V) a
            ((r g).val (op V))) := by
  letI : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) :=
    hasExt_of_enoughInjectives _
  intro Lift p X₀ X₁ f₀ j₀ hj L F inv lift
  let restrictLifts := Equiv.ofBijective _ (HodgeAtoms.sheaf_of_local_lifts p f₀ j₀ hj).2
  let asOver (g : Lift) : {g' : X₁ ⟶ Over.mk p // j₀ ≫ g' = f₀} :=
    ⟨Over.homMk g.val g.property.2, Over.OverMorphism.ext g.property.1⟩
  let r : Lift → L.obj.sections := fun g => restrictLifts (asOver g)
  refine ⟨r, ?_, ?_, ?_⟩
  · intro g h e
    exact Subtype.ext (congrArg (fun z => z.val.left)
      (restrictLifts.injective (show restrictLifts (asOver g) = restrictLifts (asOver h) from e)))
  · intro g V s V'
    have hv : inv.choose_spec.choose_spec.choose.app V' =
        (⟨homOfStrongTrans V'.object.v⟩ : V'.object.V ⟶ X') :=
      ObjectProperty.hom_ext _ (inv.choose_spec.choose_spec.choose_spec.choose_spec.2.1 V')
    have h : AlgSpace.ofScheme.preimage (V'.chart.inv ≫ ((r g).val (op V)).val.left) =
        schemeChartToBase V' (ofPresheafHom g.val.hom) := by
      apply AlgSpace.ofScheme.map_injective
      rw [Functor.map_preimage, ofScheme_map_schemeChartToBase, ← hv]
      rfl
    exact ⟨fun e => e.symm ▸ h, fun e =>
      localLift_asScheme_injective p f₀ j₀ hj V s _ (e.trans h.symm)⟩
  · intro g D V
    exact ((fixedSourceObstructionClass_eq_zero_iff_exists_global_lift
      i hi b' q j π π' square proper flat f hf).2 g).choose_spec g D V

end HodgeAtoms.Stack
