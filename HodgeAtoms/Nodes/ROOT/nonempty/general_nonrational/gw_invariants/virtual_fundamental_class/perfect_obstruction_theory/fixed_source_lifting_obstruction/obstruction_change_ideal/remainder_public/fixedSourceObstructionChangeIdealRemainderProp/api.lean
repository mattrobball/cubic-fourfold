module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.remainder_public.fixedSourceObstructionChangeIdealRemainderProp
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.remainder_public.fixedSourceObstructionChangeIdealRemainderProp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.module_identifications
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.coefficient_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.flat_chart_composite
import StacksFrontier.AlgebraicGeometry.FormalGeometry.AdicTowerTransitionKernel

public noncomputable section

open CategoryTheory Limits MonoidalClosed Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false
set_option maxRecDepth 4096

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (Et X) RingCat)

/-- After the affine square-zero maps and pushout identities are established, the base-change
geometry and coefficient comparison produce the full geometric obstruction package. -/
@[blueprint "fixed_source_obstruction_change_ideal_remainder"]
theorem fixedSourceObstructionChangeIdealRemainder
    {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (E : TauCeti.SquareZeroExtension.{u} A R M) (m : M →ₗ[R] N)
    {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of A)) [Smooth q]
    {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (π : X ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of R)))
    (π' : X' ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of E.Ring)))
    (sq : IsPullback j π π' (AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom E.π.toRingHom))))
    (pr : IsProperHom π.hom) (fl : HoldsViaSome @Flat π'.hom)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q =
      π ≫ AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom (algebraMap A R))))
    (hi : IsSquareZeroThickening (Spec.map (CommRingCat.ofHom E.π.toRingHom)))
    (hi' : IsSquareZeroThickening
      (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)))
    (ha : Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom) =
        Spec.map (CommRingCat.ofHom E.π.toRingHom))
    (hb : Spec.map (CommRingCat.ofHom E.π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A E.Ring)) =
        Spec.map (CommRingCat.ofHom (algebraMap A R)))
    (hb' : Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (E.pushout m).Ring)) =
        Spec.map (CommRingCat.ofHom (algebraMap A R))) :
  fixedSourceObstructionChangeIdealRemainderProp E m q j π π' sq pr fl f hf
    hi hi' ha hb hb' := by
  unfold fixedSourceObstructionChangeIdealRemainderProp
  let geo := fixedSourceObstructionChangeIdealGeometry E m j π π' sq
  let Xnew := geo.choose
  let geo₁ := geo.choose_spec
  let c' := geo₁.choose
  let geo₂ := geo₁.choose_spec
  let πnew := geo₂.choose
  let geo₃ := geo₂.choose_spec
  let baseChange := geo₃.choose
  let geo₄ := geo₃.choose_spec
  let sq' := geo₄.choose
  let geo₅ := geo₄.choose_spec
  let hflat := geo₅.left
  let hprojection := geo₅.right
  let modules := fixedSourceObstructionChangeIdealModuleIdentifications E m
  let eM := modules.choose
  let modules₁ := modules.choose_spec
  let eN := modules₁.choose
  let moduleFacts := modules₁.choose_spec
  let hM := moduleFacts.left
  let hN := moduleFacts.right
  refine ⟨Xnew, c', πnew, baseChange, ?_⟩
  refine ⟨sq', hflat fl, hprojection, E.toPushout_ι m, ?_⟩
  refine ⟨eM, eN, ?_⟩
  constructor
  · exact hM
  · constructor
    · exact hN
    · constructor
      · intro V V' p p' hp' jV sV
        letI : IsClosedImmersion
            (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)) := hi'.1
        refine ⟨?_, ?_⟩
        · infer_instance
        · refine ⟨Scheme.IdealSheafData.pullbackSheafHom_sheafι
              ((Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker) p', ?_⟩
          refine ⟨Stacks.AdicTower.ker_of_isPullback sV, ?_⟩
          exact fixedSourceObstructionChangeIdealFlatChartComposite E m eN p p' jV sV
      · as_aux_lemma =>
          exact fixedSourceObstructionChangeIdealCoefficientNaturality
            E m q j π π' sq fl f hf c' πnew baseChange (hflat fl) sq' eM eN hM hN

end HodgeAtoms.Stack
