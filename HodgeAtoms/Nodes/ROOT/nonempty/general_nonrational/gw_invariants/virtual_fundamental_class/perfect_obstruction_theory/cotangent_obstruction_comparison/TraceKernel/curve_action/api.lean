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



/-- Check fixed-source translation by comparing the induced morphisms on lifted charts. -/
theorem fixedSourceLift_vadd_of_perturbation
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
      let p := AlgSpace.ofScheme.map q
      let X₀ := Over.mk (π ≫ AlgSpace.ofScheme.map (i ≫ b'))
      let X₁ := Over.mk (π' ≫ AlgSpace.ofScheme.map b')
      let f₀ : X₀ ⟶ Over.mk p := Over.homMk f hf
      let j₀ : X₀ ⟶ X₁ := Over.homMk j (by
        change j ≫ π' ≫ AlgSpace.ofScheme.map b' = π ≫ AlgSpace.ofScheme.map (i ≫ b')
        rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, square.w])
      let hj := squareZeroBaseChange_nilpotent i hi j π π' square
      let restrictLifts := Equiv.ofBijective _ (HodgeAtoms.sheaf_of_local_lifts p f₀ j₀ hj).2
      let asOver (g : Lift) : {g' : X₁ ⟶ Over.mk p // j₀ ≫ g' = f₀} :=
        ⟨Over.homMk g.val g.property.2, Over.OverMorphism.ext g.property.1⟩
      let F := (SheafOfModules.toSheaf (O X)).obj
        (coefficientSheaf q (i ≫ b') ((Scheme.Modules.pullback i).obj i.ker.sheaf)
          (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
          X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf)
      let toSections (D : Sheaf.H F 0) :=
        AddCommGrpCat.uliftZMultiplesAddEquiv _
          ((constantSheafΓAdj (Et X) AddCommGrpCat.{u + 1}).homEquiv _ F
            (Abelian.Ext.addEquiv₀ D))
      let ChartsX := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
      letI := torsor
      let J := (Scheme.Modules.pullback i).obj i.ker.sheaf
      let L := algebraicSpaceLocalLiftSheaf p f₀ j₀ hj
    let invariance := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
    let lift := invariance.choose
    let c := invariance.choose_spec.choose_spec.choose_spec.choose
      ∀ (g k : Lift) (D : Sheaf.H F 0), (∀ A : ChartsX,
      let A' := lift.functor.obj A
      let jA := AlgSpace.ofScheme.preimage (A.chart.inv ≫ c.app A ≫ A'.chart.hom)
      let πA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom π.hom)
      let πA' := schemeChartToBase A' (HodgeAtoms.Stack.ofPresheafHom π'.hom)
      let fA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom f.hom)
      let asScheme (l : L.obj.obj (op A)) :=
        AlgSpace.ofScheme.preimage (A'.chart.inv ≫ l.val.left)
      let hA := (localLift_chartCompatibility i hi b' q j π π' square f hf A).1.w
      let comparison : (Scheme.Modules.pullback πA).obj J ⟶
          (Scheme.Modules.pullback jA).obj (i.ker.comap πA').sheaf :=
        ((Scheme.Modules.pullbackComp πA i).app i.ker.sheaf).hom ≫
          ((Scheme.Modules.pullbackCongr hA.symm).app i.ker.sheaf).hom ≫
          ((Scheme.Modules.pullbackComp jA πA').app i.ker.sheaf).inv ≫
          (Scheme.Modules.pullback jA).map (i.ker.pullbackSheafHom πA')
      let θ := coefficientChartEquiv q (i ≫ b') J
        (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) X
        (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A
        (F.ΓRes (op A) (toSections D))
      liftPerturbation q jA (i.ker.comap πA') fA
        (asScheme ((restrictLifts (asOver g)).val (op A)))
        (asScheme ((restrictLifts (asOver k)).val (op A)))
        (θ ≫ comparison)) → D +ᵥ g = k := by
  intro Lift p X₀ X₁ f₀ j₀ hj restrictLifts asOver F toSections ChartsX J L invariance lift c g k D h
  apply (fixedSourceLift_vadd_iff_restrict i hi b' q j π π' square flat f hf torsor law g k D).2
  intro A
  let s := (restrictLifts (asOver g)).val (op A)
  let t := (restrictLifts (asOver k)).val (op A)
  let E := abelianSheafToGrpSheafObjEquiv F (op A)
  let δ := F.ΓRes (op A) (toSections D)
  let z := E (.ofAdd δ)
  let r := canonicalDerivationTranslate i hi b' q j π π' square f hf (op A) z s
  change t = r
  let A' := lift.functor.obj A
  let jA := AlgSpace.ofScheme.preimage (A.chart.inv ≫ c.app A ≫ A'.chart.hom)
  let πA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom π.hom)
  let πA' := schemeChartToBase A' (HodgeAtoms.Stack.ofPresheafHom π'.hom)
  let fA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom f.hom)
  let asScheme (l : L.obj.obj (op A)) :=
    AlgSpace.ofScheme.preimage (A'.chart.inv ≫ l.val.left)
  let hA := (localLift_chartCompatibility i hi b' q j π π' square f hf A).1.w
  let comparison : (Scheme.Modules.pullback πA).obj J ⟶
      (Scheme.Modules.pullback jA).obj (i.ker.comap πA').sheaf :=
    ((Scheme.Modules.pullbackComp πA i).app i.ker.sheaf).hom ≫
      ((Scheme.Modules.pullbackCongr hA.symm).app i.ker.sheaf).hom ≫
      ((Scheme.Modules.pullbackComp jA πA').app i.ker.sheaf).inv ≫
      (Scheme.Modules.pullback jA).map (i.ker.pullbackSheafHom πA')
  let θ := coefficientChartEquiv q (i ≫ b') J
    (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) X
    (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A
    δ
  have ht := h A
  have hr : liftPerturbation q jA (i.ker.comap πA') fA (asScheme s) (asScheme r)
      (θ ≫ comparison) := by
    have hz : (E.symm z).toAdd = δ := by
      dsimp only [z]
      rw [MulEquiv.symm_apply_apply]
      rfl
    have hpert := canonicalDerivationAction_unique_perturbation i hi b' q j π π' square f hf
      (op A) z s
    let θ' := coefficientChartEquiv q (i ≫ b') J
      (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) X
      (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A (E.symm z).toAdd
    have ht' : θ' = θ := congrArg _ hz
    change liftPerturbation q jA (i.ker.comap πA') fA (asScheme s) (asScheme r)
      (θ' ≫ comparison) at hpert
    rw [ht'] at hpert
    exact hpert
  have hc := localLift_chartCompatibility i hi b' q j π π' square f hf A
  have he := liftPerturbation_unique q i πA πA' jA hA hc.2.1 hc.2.2.1 fA
    (asScheme s) (asScheme t) (asScheme r) (hc.2.2.2.1 s).1 (hc.2.2.2.1 t).1
    (hc.2.2.2.1 r).1 θ ht hr
  have he' := congrArg AlgSpace.ofScheme.map he
  dsimp only [asScheme] at he'
  rw [Functor.map_preimage, Functor.map_preimage] at he'
  exact Subtype.ext (Over.OverMorphism.ext ((cancel_epi A'.chart.inv).mp he'))

end HodgeAtoms.Stack
