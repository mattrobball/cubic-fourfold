module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.affine_coefficient_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.coefficient_action_value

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
theorem traceKernel_action_ext :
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
    let _G := (abelianSheafToGrpSheaf (Et X)).obj ((SheafOfModules.toSheaf (O X)).obj M)
    let P := canonicalDerivationPseudoTorsor i hi b' q j π π' square flat f hf
    let e := canonicalDerivationPseudoTorsor_sheaf i hi b' q j π π' square flat f hf
    let gT := HodgeAtoms.Stack.ofPresheafHom π.hom
    let gT' := HodgeAtoms.Stack.ofPresheafHom π'.hom
    let gY := HodgeAtoms.Stack.ofPresheafHom f.hom
    let invariance := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
    let lift := invariance.choose
    let c := invariance.choose_spec.choose_spec.choose_spec.choose
    ∀ (V : Charts X) (s t : P.sheaf.obj.obj (op V)) (D E : M.val.obj (op V)),
    abelianSheafToGrpSheafObjEquiv ((SheafOfModules.toSheaf (O X)).obj M)
      (op V) (.ofAdd D) • s = t →
    (∀ (A : Charts X) (m : A ⟶ V) (_ha : IsAffine A.U),
      let A' := lift.functor.obj A
      let jA := AlgSpace.ofScheme.preimage (A.chart.inv ≫ c.app A ≫ A'.chart.hom)
      let πA := schemeChartToBase A gT
      let πA' := schemeChartToBase A' gT'
      let fA := schemeChartToBase A gY
      let I := i.ker.comap πA'
      ∀ hA : jA ≫ πA' = πA ≫ i,
      let comparison : (Scheme.Modules.pullback πA).obj J ⟶
          (Scheme.Modules.pullback jA).obj I.sheaf :=
        ((Scheme.Modules.pullbackComp πA i).app i.ker.sheaf).hom ≫
          ((Scheme.Modules.pullbackCongr hA.symm).app i.ker.sheaf).hom ≫
          ((Scheme.Modules.pullbackComp jA πA').app i.ker.sheaf).inv ≫
          (Scheme.Modules.pullback jA).map (i.ker.pullbackSheafHom πA')
        let gP := cast (congrArg (fun L₀ : Sheaf (Et X) (Type (u + 1)) =>
          L₀.obj.obj (op A)) e)
        let asScheme (l : L.obj.obj (op A)) :=
          AlgSpace.ofScheme.preimage (A'.chart.inv ≫ l.val.left)
        let g := asScheme (gP (P.sheaf.obj.map m.op s))
        let g' := asScheme (gP (P.sheaf.obj.map m.op t))
        ∀ (U : Y.Opens) (hU : ⊤ ≤ fA ⁻¹ᵁ U) (a : Γ(Y, U)),
          let v := derivationValue q (i ≫ b') X π f hf J
            (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) A (M.val.map m.op E) U hU a
          ∀ (hg : ⊤ ≤ g ⁻¹ᵁ U) (hg' : ⊤ ≤ g' ⁻¹ᵁ U) (k : Γ(I.sheaf, ⊤)),
            g'.appLE U ⊤ hg' a = g.appLE U ⊤ hg a + (show Γ(A'.U, ⊤) from I.sheafι.app ⊤ k) →
            ((Scheme.Modules.pullbackPushforwardAdjunction jA).unit.app I.sheaf).app ⊤ k =
              comparison.app ⊤ v) → D = E := by
  intro b p X₀ X₁ f₀ j₀ hj L S OS J M _G P e gT gT' gY invariance lift c V s t D E hst h
  refine traceKernel_affine_coefficient_ext q (i ≫ b') π f hf J
    (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) V D E ?_
  intro A m ha U hu a
  obtain ⟨hA, formula⟩ := traceKernel_coefficient_action_value i hi b' q j π π' square flat f hf A ha
  have hr := P.map_smul _ _ m.op (abelianSheafToGrpSheafObjEquiv
    ((SheafOfModules.toSheaf (O X)).obj M) (op V) (.ofAdd D)) s
  rw [hst] at hr
  obtain ⟨hg,hg',k,hk,he⟩ := formula (P.sheaf.obj.map m.op s) (P.sheaf.obj.map m.op t)
    (M.val.map m.op D) hr.symm U hu a
  exact (he _).2 (h A m ha hA U hu a hg hg' k hk)

end HodgeAtoms.Stack
