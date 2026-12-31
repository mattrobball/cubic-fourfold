module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.isAffineChartDerivationAction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.isAffineChartDerivationAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.squareZeroSchemeLiftPerturbation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.canonicalDerivationActionUnique

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory MonoidalClosed
  TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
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

variable {B T T' Y : Scheme.{u}}
    (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    (b' : T' ⟶ B)
    (q : Y ⟶ B)
    {X X' : AlgSpace.{u}} (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T)
    (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (square : IsPullback j π π' (AlgSpace.ofScheme.map i))
    (flat : HoldsViaSome @Flat π'.hom)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b'))

include hi square flat in
/-- The sheaf of the canonical derivation pseudo-torsor is the sheaf of local lifts, and under this
identification a section of the coefficient sheaf acts on every scheme chart, affine or not, by
translating the lifted scheme map by the corresponding map of differentials. -/
theorem canonicalDerivationPseudoTorsor_exists_iso_localLift :
    let b := AlgSpace.ofScheme.map b'
    let p := AlgSpace.ofScheme.map q
    let X₀ : Over (AlgSpace.ofScheme.obj B) :=
      Over.mk (π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    let X₁ : Over (AlgSpace.ofScheme.obj B) := Over.mk (π' ≫ b)
    let f₀ : X₀ ⟶ Over.mk p := Over.homMk f hf
    let j₀ : X₀ ⟶ X₁ := Over.homMk j (by
      change j ≫ π' ≫ b = π ≫ AlgSpace.ofScheme.map (i ≫ b')
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, square.w])
    let hj := squareZeroBaseChange_nilpotent i hi j π π' square
    let L := algebraicSpaceLocalLiftSheaf p f₀ j₀ hj
    let J := (Scheme.Modules.pullback i).obj i.ker.sheaf
    let M := coefficientSheaf q (i ≫ b') J (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
      X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf
    let F := (SheafOfModules.toSheaf (O X)).obj M
    let P := canonicalDerivationPseudoTorsor i hi b' q j π π' square flat f hf
    let invariance := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
    let lift := invariance.choose
    let c := invariance.choose_spec.choose_spec.choose_spec.choose
    ∃ e : P.sheaf ≅ L, ∀ (A : Charts X) (s : P.sheaf.obj.obj (op A))
      (z : ((abelianSheafToGrpSheaf (Et X)).obj F).obj.obj (op A)),
      let A' := lift.functor.obj A
      let jA := AlgSpace.ofScheme.preimage (A.chart.inv ≫ c.app A ≫ A'.chart.hom)
      let πA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom π.hom)
      let πA' := schemeChartToBase A' (HodgeAtoms.Stack.ofPresheafHom π'.hom)
      let fA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom f.hom)
      let asScheme (l : L.obj.obj (op A)) : A'.U ⟶ Y :=
        AlgSpace.ofScheme.preimage (A'.chart.inv ≫ l.val.left)
      let θ := coefficientChartEquiv q (i ≫ b') J
        (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) X
        (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A
        (((abelianSheafToGrpSheafObjEquiv F (op A)).symm z).toAdd)
      ∀ hA : jA ≫ πA' = πA ≫ i,
        liftPerturbation q jA (i.ker.comap πA') fA (asScheme (e.hom.hom.app (op A) s))
          (asScheme (e.hom.hom.app (op A) (z • s)))
          (θ ≫ (Scheme.Modules.pullbackComp πA i).hom.app i.ker.sheaf ≫
            (Scheme.Modules.pullbackCongr hA.symm).hom.app i.ker.sheaf ≫
            (Scheme.Modules.pullbackComp jA πA').inv.app i.ker.sheaf ≫
            (Scheme.Modules.pullback jA).map (i.ker.pullbackSheafHom πA')) := by
  intro b p X₀ X₁ f₀ j₀ hj L J M F P invariance lift c
  refine ⟨Iso.refl _, fun A s z => ?_⟩
  intro A' jA πA πA' fA asScheme θ hA
  exact canonicalDerivationAction_unique_perturbation i hi b' q j π π' square f hf (op A) z s

end HodgeAtoms.Stack
