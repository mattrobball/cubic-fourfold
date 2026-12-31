module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_perturbation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_perturbation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_generator.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pullback_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_curry_value
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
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

open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

/-- On a chart mapping into the domain of a function, the perturbation
takes its differential to the ideal section given by the difference of the two lifts. -/
theorem traceKernel_affine_perturbation
    {S Y T T' : Scheme.{u}} [IsAffine T] [IsAffine T']
    (i : T ⟶ T') (hi : Thickening i) (b' : T' ⟶ S)
    (q : Y ⟶ S) [Smooth q] {X X' : AlgSpace.{u}}
    (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T)
    (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (square : IsPullback j π π' (AlgSpace.ofScheme.map i))
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b')) :
      let Lift := {g : X' ⟶ AlgSpace.ofScheme.obj Y //
        j ≫ g = f ∧ g ≫ AlgSpace.ofScheme.map q = π' ≫ AlgSpace.ofScheme.map b'}
      let ChartsX := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
      let J := (Scheme.Modules.pullback i).obj i.ker.sheaf
      let Ω := (schemeDifferentialPair q).1
      let RC : Sheaf (Et X) CommRingCat.{u + 1} :=
        ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
          (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u + 1})).2
            (chartRealizationStructureRingPresheaf_isSheaf X)⟩
      let M : SheafOfModules.{u+1} (ringCatSheaf RC) := quasiCoherentPullback X Y f Ω (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
      let N : SheafOfModules.{u+1} (ringCatSheaf RC) := quasiCoherentPullback X T π J (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
      ∀ (g k : Lift) (A : ChartsX) (l : M ⟶ N),
      let σ := curry ((ρ_ M).hom ≫ l)
      let v := σ.val.app (op A) (1 : RC.obj.obj (op A))
      fixedSourceChartPerturbation i hi b' q j π π' square f hf g k A v →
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
      let L := algebraicSpaceLocalLiftSheaf p f₀ j₀ hj
      let invariance := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
      let lift := invariance.choose
      let c := invariance.choose_spec.choose_spec.choose_spec.choose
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
      let _θ := coefficientChartEquiv q (i ≫ b') J
        (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) X
        (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A
        v
      let gA := asScheme ((restrictLifts (asOver g)).val (op A))
      let kA := asScheme ((restrictLifts (asOver k)).val (op A))
      ∀ (U : Y.Opens) (x : Γ(Y,U)) (h : ⊤ ≤ fA ⁻¹ᵁ U),
      let z := fA.pullbackSectionsLE Ω U ⊤ h ((schemeDifferentialPair q).2.d x)
      let I := i.ker.comap πA'
      ∃ (hg : ⊤ ≤ gA ⁻¹ᵁ U) (hk : ⊤ ≤ kA ⁻¹ᵁ U) (s : Γ(I.sheaf,⊤)),
        kA.appLE U ⊤ hk x = gA.appLE U ⊤ hg x + (show Γ(A'.U, ⊤) from I.sheafι.app ⊤ s) ∧
        jA.pullbackSections I.sheaf ⊤ s =
          comparison.app ⊤ ((l.val.app (op A) (ULift.up z)).down) := by
  intro Lift ChartsX J Ω RC M N g k A l σ v hv p X₀ X₁ f₀ j₀ hj restrictLifts
    asOver L invariance lift c A' jA πA πA' fA asScheme hA comparison θ gA kA U x h z I
  have hp : liftPerturbation q jA I fA gA kA (θ ≫ comparison) := hv
  obtain ⟨hg,hk,s,hs,hs'⟩ := liftPerturbation_apply q hp U ⊤ h x
  refine ⟨hg,hk,s,hs,?_⟩
  have ht := traceKernel_chart_curry_top i b' q π f hf J
    (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) A l (ULift.up z)
  have he : θ.app ⊤ z = (l.val.app (op A) (ULift.up z)).down := ht
  refine Eq.trans ?_ (congrArg (comparison.app ⊤) he)
  dsimp only [z]
  rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply, Scheme.Hom.pullbackSections_apply]
  exact hs'

end HodgeAtoms.Stack
