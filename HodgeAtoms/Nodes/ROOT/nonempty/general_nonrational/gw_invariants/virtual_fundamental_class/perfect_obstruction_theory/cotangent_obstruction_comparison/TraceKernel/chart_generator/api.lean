module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_generator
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

/-- On an arbitrary lifted chart it suffices to test the ideal section given by
the difference of the two pullbacks. Flatness makes the ideal comparison invertible. -/
theorem traceKernel_chart_generator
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
      let F := (SheafOfModules.toSheaf (O X)).obj
        (coefficientSheaf q (i ≫ b') ((Scheme.Modules.pullback i).obj i.ker.sheaf)
          (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
          X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf)
      let ChartsX := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
      ∀ (_flat : HoldsViaSome @Flat π'.hom) (g k : Lift) (A : ChartsX) (v : F.obj.obj (op A)),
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
      let J := (Scheme.Modules.pullback i).obj i.ker.sheaf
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
      let θ := coefficientChartEquiv q (i ≫ b') J
        (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) X
        (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A
        v
      let gA := asScheme ((restrictLifts (asOver g)).val (op A))
      let kA := asScheme ((restrictLifts (asOver k)).val (op A))
      let hg : jA ≫ gA = fA :=
        ((localLift_chartCompatibility i hi b' q j π π' square f hf A).2.2.2.1
          ((restrictLifts (asOver g)).val (op A))).1
      let Ω := (schemeDifferentialPair q).1
      ∀ (ψ : (Scheme.Modules.pullback fA).obj Ω ⟶ (Scheme.Modules.pullback πA).obj J)
        (U : Y.Opens) (x : Γ(Y,U)),
        let dx := ((Scheme.Modules.pullbackPushforwardAdjunction fA).unit.app Ω).app U
          ((schemeDifferentialPair q).2.d x)
        let W := gA ⁻¹ᵁ U
        let hU : jA ⁻¹ᵁ W ≤ fA ⁻¹ᵁ U := by
          change (jA ≫ gA) ⁻¹ᵁ U ≤ fA ⁻¹ᵁ U
          rw [hg]
        let dx' := ((Scheme.Modules.pullback fA).obj Ω).val.map (homOfLE hU).op dx
        let I := i.ker.comap πA'
        ψ.app (fA ⁻¹ᵁ U) dx = θ.app (fA ⁻¹ᵁ U) dx ↔
          ∃ (hk : W ≤ kA ⁻¹ᵁ U) (s : Γ(I.sheaf, W)),
            kA.appLE U W hk x = gA.appLE U W le_rfl x + (show Γ(A'.U, W) from I.sheafι.app W s) ∧
            ((Scheme.Modules.pullbackPushforwardAdjunction jA).unit.app I.sheaf).app W s =
              (ψ ≫ comparison).app (jA ⁻¹ᵁ W) dx' := by
  intro Lift F ChartsX flat g k A v hv p X₀ X₁ f₀ j₀ hj restrictLifts asOver J L invariance
    lift c A' jA πA πA' fA asScheme hA comparison θ gA kA hg Ω ψ U x
  haveI : Flat πA' := chartProjection_flat π' flat A'
  haveI : IsIso comparison := by
    unfold comparison
    infer_instance
  exact traceKernel_perturbation_generator q jA (i.ker.comap πA') fA gA kA hg
    comparison θ ψ hv U x

end HodgeAtoms.Stack
