module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_perturbation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.affine_perturbation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.affine_chart_ext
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

/-- For a flat family, a map agrees with the given perturbation if it takes
affine chart generators to the ideal sections measuring the difference of the lifts. -/
theorem traceKernel_affine_compare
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
      ∀ (_flat : HoldsViaSome @Flat π'.hom) (g k : Lift) (l : M ⟶ N)
        (δ : 𝟙_ (SheafOfModules.{u+1} (ringCatSheaf RC)) ⟶ (ihom M).obj N),
      (∀ A : ChartsX, fixedSourceChartPerturbation i hi b' q j π π' square f hf g k A
        (δ.val.app (op A) (1 : RC.obj.obj (op A)))) →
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
      (∀ (A : ChartsX) (_aff : IsAffine A.U),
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
      let gA := asScheme ((restrictLifts (asOver g)).val (op A))
      let kA := asScheme ((restrictLifts (asOver k)).val (op A))
      ∀ (U : Y.Opens) (x : Γ(Y,U)) (h : ⊤ ≤ fA ⁻¹ᵁ U),
      let z := fA.pullbackSectionsLE Ω U ⊤ h ((schemeDifferentialPair q).2.d x)
      let I := i.ker.comap πA'
      ∀ (hg : ⊤ ≤ gA ⁻¹ᵁ U) (hk : ⊤ ≤ kA ⁻¹ᵁ U) (s : Γ(I.sheaf,⊤)),
        kA.appLE U ⊤ hk x = gA.appLE U ⊤ hg x + (show Γ(A'.U, ⊤) from I.sheafι.app ⊤ s) →
        jA.pullbackSections I.sheaf ⊤ s =
          comparison.app ⊤ ((l.val.app (op A) (ULift.up z)).down)) →
      l = (ρ_ M).inv ≫ M ◁ δ ≫ (ihom.ev M).app N := by
  intro Lift ChartsX J Ω RC M N flat g k l δ hδ p X₀ X₁ f₀ j₀ hj restrictLifts asOver L invariance lift c h
  let l' := (ρ_ M).inv ≫ M ◁ δ ≫ (ihom.ev M).app N
  have he : curry ((ρ_ M).hom ≫ l') = δ := by
    dsimp only [l']
    rw [Iso.hom_inv_id_assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.curry_uncurry]
  refine traceKernel_chart_affine_ext q (i ≫ b') π f hf J
    (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) l l' ?_
  intro A aff U x a hU z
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
  have : Flat πA' := chartProjection_flat π' flat A'
  have hiso : IsIso comparison := by
    unfold comparison
    infer_instance
  have hp := traceKernel_affine_perturbation i hi b' q j π π' square f hf g k A l'
    (by rw [he]; exact hδ A) U x hU
  obtain ⟨hg,hk,s,hs,hv⟩ := hp
  have H := (h A aff U x hU hg hk s hs).symm.trans hv
  exact (ConcreteCategory.bijective_of_isIso (comparison.app ⊤)).injective H

end HodgeAtoms.Stack
