module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.isAffineChartDerivationAction
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.edge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.pseudo_torsor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.local_lift_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.derivation_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.squareZeroSchemeLiftPerturbation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.chartLiftCompatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.canonicalDerivationActionUnique

@[expose] public noncomputable section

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
theorem traceKernel_coefficient_action_value :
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
    let S := (ofAlgSpace X).toSchPseudofunctor
    let OS : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf S, (Presheaf.isSheaf_iff_isSheaf_comp _ _
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let J := (Scheme.Modules.pullback i).obj i.ker.sheaf
    let M : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      coefficientSheaf q (i ≫ b') J (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
        X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf
    let G := (abelianSheafToGrpSheaf (Et X)).obj ((SheafOfModules.toSheaf (O X)).obj M)
    let P := canonicalDerivationPseudoTorsor i hi b' q j π π' square flat f hf
    let e := canonicalDerivationPseudoTorsor_sheaf i hi b' q j π π' square flat f hf
    let gT := HodgeAtoms.Stack.ofPresheafHom π.hom
    let gT' := HodgeAtoms.Stack.ofPresheafHom π'.hom
    let gY := HodgeAtoms.Stack.ofPresheafHom f.hom
    let invariance := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
    let lift := invariance.choose
    let c := invariance.choose_spec.choose_spec.choose_spec.choose
      ∀ (A : Charts X), IsAffine A.U →
      let A' := lift.functor.obj A
      let jA := AlgSpace.ofScheme.preimage (A.chart.inv ≫ c.app A ≫ A'.chart.hom)
      let πA := schemeChartToBase A gT
      let πA' := schemeChartToBase A' gT'
      let fA := schemeChartToBase A gY
      let I := i.ker.comap πA'
      ∃ hA : jA ≫ πA' = πA ≫ i,
      let comparison : (Scheme.Modules.pullback πA).obj J ⟶
          (Scheme.Modules.pullback jA).obj I.sheaf :=
        ((Scheme.Modules.pullbackComp πA i).app i.ker.sheaf).hom ≫
          ((Scheme.Modules.pullbackCongr hA.symm).app i.ker.sheaf).hom ≫
          ((Scheme.Modules.pullbackComp jA πA').app i.ker.sheaf).inv ≫
          (Scheme.Modules.pullback jA).map (i.ker.pullbackSheafHom πA')
      ∀ (s t : P.sheaf.obj.obj (op A)) (D : M.val.obj (op A)),
        abelianSheafToGrpSheafObjEquiv ((SheafOfModules.toSheaf (O X)).obj M)
          (op A) (.ofAdd D) • s = t →
        let gP := cast (congrArg (fun L₀ : Sheaf (Et X) (Type (u + 1)) =>
          L₀.obj.obj (op A)) e)
        let asScheme (l : L.obj.obj (op A)) :=
          AlgSpace.ofScheme.preimage (A'.chart.inv ≫ l.val.left)
        let g := asScheme (gP s)
        let g' := asScheme (gP t)
        ∀ (U : Y.Opens) (hU : ⊤ ≤ fA ⁻¹ᵁ U) (a : Γ(Y, U)),
          let v := derivationValue q (i ≫ b') X π f hf J
            (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) A D U hU a
          ∃ (hg : ⊤ ≤ g ⁻¹ᵁ U) (hg' : ⊤ ≤ g' ⁻¹ᵁ U) (k : Γ(I.sheaf, ⊤)),
            g'.appLE U ⊤ hg' a = g.appLE U ⊤ hg a + (show Γ(A'.U, ⊤) from I.sheafι.app ⊤ k) ∧
            ∀ y : Γ((Scheme.Modules.pullback πA).obj J, ⊤), v = y ↔
              ((Scheme.Modules.pullbackPushforwardAdjunction jA).unit.app I.sheaf).app ⊤ k =
              comparison.app ⊤ y := by
  intro b p X₀ X₁ f₀ j₀ hj L S OS J M G P e gT gT' gY invariance lift c A hAaff A' jA πA πA' fA I
  have hchart := affineChartSquareZeroLiftAction_chartFormula i hi b' q j π π' square flat f hf
  obtain ⟨hA, hformula⟩ := hchart A hAaff
  refine ⟨hA, ?_⟩
  intro comparison s t D ht gP asScheme g g' U hU a
  subst ht
  obtain ⟨hg, hg', k, happ, hunit⟩ := hformula s D U hU a
  refine ⟨hg, hg', k, happ, ?_⟩
  intro y
  haveI : Flat πA' := chartProjection_flat π' flat A'
  haveI : IsIso comparison := by
    unfold comparison
    infer_instance
  have hinj : Function.Injective (comparison.app ⊤) := by
    intro x₁ x₂ h
    have h2 := congrArg ((asIso comparison).inv.app ⊤) h
    simpa using h2
  constructor
  · intro hy
    exact hunit.trans (congrArg (comparison.app ⊤) hy)
  · intro hy
    apply hinj
    exact hunit.symm.trans hy

end HodgeAtoms.Stack
