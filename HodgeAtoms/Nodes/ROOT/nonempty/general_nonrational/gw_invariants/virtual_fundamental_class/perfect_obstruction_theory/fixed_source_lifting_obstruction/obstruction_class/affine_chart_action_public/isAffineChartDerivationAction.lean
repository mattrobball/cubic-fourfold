module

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

include hi square in
/-- For a coefficient-sheaf pseudo-torsor identified with the local-lift sheaf, the
action changes pullbacks of target functions on lifted affine étale charts by ideal
sections. Their pullbacks to the original charts agree with evaluation on the universal
differentials, via the canonical map of pulled-back ideals. -/
@[blueprint "isAffineChartDerivationAction"]
def isAffineChartDerivationAction :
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
    (P : HodgeAtoms.PseudoTorsor G) → P.sheaf = L → Prop := by
  intro b p X₀ X₁ f₀ j₀ hj L S OS J M G P e
  exact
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
      ∀ (s : P.sheaf.obj.obj (op A)) (D : M.val.obj (op A)),
        let gP := cast (congrArg (fun L₀ : Sheaf (Et X) (Type (u + 1)) =>
          L₀.obj.obj (op A)) e)
        let asScheme (l : L.obj.obj (op A)) :=
          AlgSpace.ofScheme.preimage (A'.chart.inv ≫ l.val.left)
        let g := asScheme (gP s)
        let g' := asScheme (gP (abelianSheafToGrpSheafObjEquiv
          ((SheafOfModules.toSheaf (O X)).obj M) (op A) (.ofAdd D) • s))
        ∀ (U : Y.Opens) (hU : ⊤ ≤ fA ⁻¹ᵁ U) (a : Γ(Y, U)),
          let v := derivationValue q (i ≫ b') X π f hf J
            (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) A D U hU a
          ∃ (hg : ⊤ ≤ g ⁻¹ᵁ U) (hg' : ⊤ ≤ g' ⁻¹ᵁ U) (k : Γ(I.sheaf, ⊤)),
            g'.appLE U ⊤ hg' a = g.appLE U ⊤ hg a + (show Γ(A'.U, ⊤) from I.sheafι.app ⊤ k) ∧
              ((Scheme.Modules.pullbackPushforwardAdjunction jA).unit.app I.sheaf).app ⊤ k =
              comparison.app ⊤ v

include hi square flat in
/-- The sectionwise canonical derivation action: on each chart, the unique local lift
whose transported scheme map on every admissible lifted chart satisfies the derivation
perturbation equation for the coefficient section extracted from a group section
(characterized by `canonicalDerivationAction_existsUnique` and proved independent of the
chosen étale-lifting equivalence and comparison in
`canonicalDerivationAction_unique_choiceIndependent`). -/
private def canonicalDerivationAction :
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
    ∀ (U : (Charts X)ᵒᵖ), G.obj.obj U → L.obj.obj U → L.obj.obj U := by
  intro b p X₀ X₁ f₀ j₀ hj L S OS J M G U z s
  let _ := flat
  exact canonicalDerivationTranslate i hi b' q j π π' square f hf U z s

include hi square flat in
/-- Existence of the derivation translate of a local lift by a coefficient
section on a single chart: a lift whose scheme map differs from the
original by the evaluation of the section on universal differentials. This is
the sectionwise construction of the canonical action; the chart formula for
the resulting pseudo-torsor is proved separately. -/
private theorem canonicalDerivationTranslation_exists :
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
    let gT := HodgeAtoms.Stack.ofPresheafHom π.hom
    let gT' := HodgeAtoms.Stack.ofPresheafHom π'.hom
    let gY := HodgeAtoms.Stack.ofPresheafHom f.hom
    let invariance := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
    let lift := invariance.choose
    let c := invariance.choose_spec.choose_spec.choose_spec.choose
    ∀ (A : Charts X),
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
      let F := (SheafOfModules.toSheaf (O X)).obj M
      let e := abelianSheafToGrpSheafObjEquiv F (op A)
      ∃ τ : ((abelianSheafToGrpSheaf (Et X)).obj F).obj.obj (op A) → L.obj.obj (op A) → L.obj.obj (op A),
        ∀ z s,
          let D := (e.symm z).toAdd
          let g := AlgSpace.ofScheme.preimage (A'.chart.inv ≫ s.val.left)
          let g' := AlgSpace.ofScheme.preimage (A'.chart.inv ≫ (τ z s).val.left)
          let θ := coefficientChartEquiv q (i ≫ b') J
            (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) X
            (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A D
          liftPerturbation q jA I fA g g' (θ ≫ comparison) ∧
          ∀ (U : Y.Opens) (hU : ⊤ ≤ fA ⁻¹ᵁ U) (a : Γ(Y, U)),
            let v := derivationValue q (i ≫ b') X π f hf J
              (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) A D U hU a
            ∃ (hg : ⊤ ≤ g ⁻¹ᵁ U) (hg' : ⊤ ≤ g' ⁻¹ᵁ U) (k : Γ(I.sheaf, ⊤)),
              g'.appLE U ⊤ hg' a = g.appLE U ⊤ hg a + (show Γ(A'.U, ⊤) from I.sheafι.app ⊤ k) ∧
                ((Scheme.Modules.pullbackPushforwardAdjunction jA).unit.app I.sheaf).app ⊤ k =
                comparison.app ⊤ v := by
  intro b p X₀ X₁ f₀ j₀ hj L S OS J M gT gT' gY invariance lift c A A' jA πA πA' fA I
  refine ⟨(localLift_chartCompatibility i hi b' q j π π' square f hf A).1.w, ?_⟩
  intro comparison F e
  refine ⟨canonicalDerivationAction i hi b' q j π π' square flat f hf (op A), ?_⟩
  intro z s D g g' θ
  have hformula : liftPerturbation q jA I fA g g' (θ ≫ comparison) := by
    dsimp only [g', canonicalDerivationAction]
    exact canonicalDerivationAction_unique_perturbation i hi b' q j π π' square f hf (op A) z s
  refine ⟨hformula, ?_⟩
  obtain ⟨θ', hident, hθ⟩ := chartCoefficient_differentialHom_exists i b' q π f hf J
    (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) A D
  intro U hU a v
  obtain ⟨hg, hg', k, happ, hunit⟩ := liftPerturbation_apply q hformula U ⊤ hU a
  let Ω := (HodgeAtoms.schemeDifferentialPair q).1
  let dx := ((Scheme.Modules.pullback fA).obj Ω).val.map (homOfLE hU).op
    (((Scheme.Modules.pullbackPushforwardAdjunction fA).unit.app Ω).app U
      ((HodgeAtoms.schemeDifferentialPair q).2.d a))
  have hcomp : (θ ≫ comparison).app ⊤ dx = comparison.app ⊤ (θ.app ⊤ dx) := by
    exact (congrArg (fun m => m dx)
      (Scheme.Modules.Hom.comp_app (U := ⊤) θ comparison)).trans
        (ConcreteCategory.comp_apply (θ.app ⊤) (comparison.app ⊤) dx)
  have heval : θ.app ⊤ dx = v := by
    dsimp only [θ]
    rw [← hident]
    exact hθ U hU a
  exact ⟨hg, hg', k, happ, hunit.trans (hcomp.trans (congrArg (comparison.app ⊤) heval))⟩

include hi square flat in
/-- Derivation translation commutes with restriction on the small étale site. -/
private theorem canonicalDerivationAction_restrict :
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
    (∀ (U V : (Charts X)ᵒᵖ) (k : U ⟶ V) (g : G.obj.obj U) (p : L.obj.obj U),
      L.obj.map k
        (canonicalDerivationAction i hi b' q j π π' square flat f hf U g p) =
      canonicalDerivationAction i hi b' q j π π' square flat f hf V
        (G.obj.map k g) (L.obj.map k p)) := by
  intro b p X₀ X₁ f₀ j₀ hj L S OS J M G
  have chart := localLift_chartCompatibility i hi b' q j π π' square f hf
  let invariance := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
  let lift := invariance.choose
  let c := invariance.choose_spec.choose_spec.choose_spec.choose
  intro U V k g s
  let A := U.unop
  let C := V.unop
  let r : C ⟶ A := k.unop
  let A' := lift.functor.obj A
  let C' := lift.functor.obj C
  let r' : C' ⟶ A' := lift.functor.map r
  let u := AlgSpace.ofScheme.preimage (C.chart.inv ≫ r.hom.φ ≫ A.chart.hom)
  let w := AlgSpace.ofScheme.preimage (C'.chart.inv ≫ r'.hom.φ ≫ A'.chart.hom)
  let jA := AlgSpace.ofScheme.preimage (A.chart.inv ≫ c.app A ≫ A'.chart.hom)
  let jC := AlgSpace.ofScheme.preimage (C.chart.inv ≫ c.app C ≫ C'.chart.hom)
  have e : u ≫ jA = jC ≫ w := by
    have nat : r.hom.φ ≫ c.app A = c.app C ≫ r'.hom.φ := c.naturality r
    apply AlgSpace.ofScheme.map_injective
    dsimp only [u, w, jA, jC]
    rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage,
      Functor.map_preimage, Functor.map_preimage]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc r.hom.φ, nat, Category.assoc]
  let a := fun D : Charts X => schemeChartToBase D (HodgeAtoms.Stack.ofPresheafHom f.hom)
  let pr := fun D : Charts X => schemeChartToBase D (HodgeAtoms.Stack.ofPresheafHom π.hom)
  let pr' := fun D : Charts X' => schemeChartToBase D (HodgeAtoms.Stack.ofPresheafHom π'.hom)
  have ha : u ≫ a A = a C := chartRealizationRestrictionBaseCompatibility S Y U V k
    (HodgeAtoms.Stack.ofPresheafHom f.hom)
  have hp : u ≫ pr A = pr C := chartRealizationRestrictionBaseCompatibility S T U V k
    (HodgeAtoms.Stack.ofPresheafHom π.hom)
  have hr : w ≫ pr' A' = pr' C' := chartRealizationRestrictionBaseCompatibility
    (ofAlgSpace X').toSchPseudofunctor T' (op A') (op C') r'.op
    (HodgeAtoms.Stack.ofPresheafHom π'.hom)
  let asA (l : L.obj.obj U) := AlgSpace.ofScheme.preimage (A'.chart.inv ≫ l.val.left)
  let asC (l : L.obj.obj V) := AlgSpace.ofScheme.preimage (C'.chart.inv ≫ l.val.left)
  have hres (x : L.obj.obj U) : w ≫ asA x = asC (L.obj.map k x) := by
    apply AlgSpace.ofScheme.map_injective
    dsimp only [w, asA, asC]
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage, Functor.map_preimage]
    simp only [Category.assoc]
    exact (congrArg (fun y => C'.chart.inv ≫ r'.hom.φ ≫ y)
      (A'.chart.hom_inv_id_assoc x.val.left)).trans rfl
  have inj : Function.Injective asC := by
    intro s t h
    have he := congrArg AlgSpace.ofScheme.map h
    dsimp only [asC] at he
    rw [Functor.map_preimage, Functor.map_preimage] at he
    exact Subtype.ext (Over.OverMorphism.ext ((cancel_epi C'.chart.inv).mp he))
  let F := (SheafOfModules.toSheaf (O X)).obj M
  let z := ((abelianSheafToGrpSheafObjEquiv F U).symm g).toAdd
  let z' := ((abelianSheafToGrpSheafObjEquiv F V).symm (G.obj.map k g)).toAdd
  let E := fun D : Charts X => coefficientChartEquiv q (i ≫ b') J
    (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) X
    (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf D
  have hz : M.val.map k z = z' := Sheaf.map_abelianSheafToGrpSheafObjEquiv_symm_toAdd F k g
  have he := chartCoefficient_restrict i b' q π f hf J
    (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) r ha hp z
  obtain ⟨hpbA, _, _, hA, _⟩ := chart A
  obtain ⟨hpbC, hl, hI, hC, _⟩ := chart C
  apply inj
  refine (hres _).symm.trans ?_
  refine liftTranslate_baseChange i q (pr A) (pr' A') jA hpbA.w u w jC e
    (pr C) (pr' C') hp hr hpbC.w hl hI (a A) (a C) ha
    (asA s) (asA (canonicalDerivationAction i hi b' q j π π' square flat f hf U g s))
    (asC (L.obj.map k s))
    (asC (canonicalDerivationAction i hi b' q j π π' square flat f hf V
      (G.obj.map k g) (L.obj.map k s)))
    (hA s).1 (hA _).1 (hC (L.obj.map k s)).1 (hC _).1
    (hres s) (E A z) (E C z') ((congrArg (E C) hz.symm).trans he) ?_ ?_
  · simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Category.assoc]
    dsimp only [canonicalDerivationAction]
    exact canonicalDerivationAction_unique_perturbation i hi b' q j π π' square f hf U g s
  · simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Category.assoc]
    dsimp only [canonicalDerivationAction]
    exact canonicalDerivationAction_unique_perturbation i hi b' q j π π' square f hf V (G.obj.map k g)
      (L.obj.map k s)

include hi square flat in
/-- The canonical derivation action satisfies the pseudo-torsor laws:
identity, associativity, restriction compatibility, and simple transitivity. -/
private theorem canonicalDerivationAction_laws :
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
    (∀ (U : (Charts X)ᵒᵖ) (s : L.obj.obj U),
      canonicalDerivationAction i hi b' q j π π' square flat f hf U 1 s = s) ∧
    (∀ (U : (Charts X)ᵒᵖ) (a b : G.obj.obj U) (s : L.obj.obj U),
      canonicalDerivationAction i hi b' q j π π' square flat f hf U (a * b) s =
      canonicalDerivationAction i hi b' q j π π' square flat f hf U a
        (canonicalDerivationAction i hi b' q j π π' square flat f hf U b s)) ∧
    (∀ (U V : (Charts X)ᵒᵖ) (k : U ⟶ V) (g : G.obj.obj U) (p : L.obj.obj U),
      L.obj.map k
        (canonicalDerivationAction i hi b' q j π π' square flat f hf U g p) =
      canonicalDerivationAction i hi b' q j π π' square flat f hf V
        (G.obj.map k g) (L.obj.map k p)) ∧
    (∀ (U : (Charts X)ᵒᵖ),
      Function.Bijective fun x : G.obj.obj U × L.obj.obj U ↦
        (canonicalDerivationAction i hi b' q j π π' square flat f hf U x.1 x.2, x.2)) := by
  intro b p X₀ X₁ f₀ j₀ hj L S OS J M G
  have chart := localLift_chartCompatibility i hi b' q j π π' square f hf
  let invariance := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
  let lift := invariance.choose
  let c := invariance.choose_spec.choose_spec.choose_spec.choose
  let act := canonicalDerivationAction i hi b' q j π π' square flat f hf
  have laws (U : (Charts X)ᵒᵖ) :
      (∀ s, act U 1 s = s) ∧
      (∀ z w s, act U (z * w) s = act U z (act U w s)) ∧
      Function.Bijective (fun x : G.obj.obj U × L.obj.obj U =>
        (act U x.1 x.2, x.2)) := by
    let A := U.unop
    let A' := lift.functor.obj A
    let k := AlgSpace.ofScheme.preimage (A.chart.inv ≫ c.app A ≫ A'.chart.hom)
    let pA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom π.hom)
    let pA' := schemeChartToBase A' (HodgeAtoms.Stack.ofPresheafHom π'.hom)
    let a := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom f.hom)
    let I := i.ker.comap pA'
    let g (s : L.obj.obj U) := AlgSpace.ofScheme.preimage (A'.chart.inv ≫ s.val.left)
    have ginj : Function.Injective g := by
      intro s t h
      have he := congrArg AlgSpace.ofScheme.map h
      dsimp only [g] at he
      rw [Functor.map_preimage, Functor.map_preimage] at he
      exact Subtype.ext (Over.OverMorphism.ext ((cancel_epi A'.chart.inv).mp he))
    obtain ⟨hpb, hk, hI, hg, _⟩ := chart A
    let cmp : (Scheme.Modules.pullback pA).obj J ⟶
        (Scheme.Modules.pullback k).obj I.sheaf :=
      ((Scheme.Modules.pullbackComp pA i).app i.ker.sheaf).hom ≫
        ((Scheme.Modules.pullbackCongr hpb.w.symm).app i.ker.sheaf).hom ≫
        ((Scheme.Modules.pullbackComp k pA').app i.ker.sheaf).inv ≫
        (Scheme.Modules.pullback k).map (i.ker.pullbackSheafHom pA')
    have hp : Flat pA' := chartProjection_flat π' flat A'
    have : IsIso cmp := by dsimp only [cmp]; infer_instance
    let e := abelianSheafToGrpSheafObjEquiv ((SheafOfModules.toSheaf (O X)).obj M) U
    let E := coefficientChartEquiv q (i ≫ b') J
      (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) X
      (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A
    refine liftTranslation_chartLaws q k hk I hI a (act U) g ginj
      (fun s => (hg s).1) (fun s t => (hg t).2.trans (hg s).2.symm)
      ((Scheme.Modules.pullback pA).obj J) e E cmp ?_
    intro z s
    dsimp only [act, canonicalDerivationAction]
    exact canonicalDerivationAction_unique_perturbation i hi b' q j π π' square f hf U z s
  refine ⟨fun U => (laws U).1, fun U => (laws U).2.1, ?_,
    fun U => (laws U).2.2⟩
  exact canonicalDerivationAction_restrict i hi b' q j π π' square flat f hf

end HodgeAtoms.Stack
end

public noncomputable section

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
def canonicalDerivationPseudoTorsor :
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
    HodgeAtoms.PseudoTorsor G := by
  intro b p X₀ X₁ f₀ j₀ hj L S OS J M G
  let laws := canonicalDerivationAction_laws i hi b' q j π π' square flat f hf
  refine { sheaf := L, mulAction := ?_, map_smul := ?_, bijective_action := ?_ }
  · exact fun U => { smul := canonicalDerivationAction i hi b' q j π π' square flat f hf U, one_smul := laws.1 U, mul_smul := laws.2.1 U }
  · exact laws.2.2.1
  · exact laws.2.2.2

include hi square flat in
/-- The underlying sheaf of the canonical derivation pseudo-torsor is the local-lift sheaf. -/
theorem canonicalDerivationPseudoTorsor_sheaf :
    let p := AlgSpace.ofScheme.map q
    let X₀ : Over (AlgSpace.ofScheme.obj B) :=
      Over.mk (π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    let X₁ : Over (AlgSpace.ofScheme.obj B) := Over.mk (π' ≫ AlgSpace.ofScheme.map b')
    let f₀ : X₀ ⟶ Over.mk p := Over.homMk f hf
    let j₀ : X₀ ⟶ X₁ := Over.homMk j (by
      change j ≫ π' ≫ AlgSpace.ofScheme.map b' = π ≫ AlgSpace.ofScheme.map (i ≫ b')
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, square.w])
    let hj := squareZeroBaseChange_nilpotent i hi j π π' square
    (canonicalDerivationPseudoTorsor i hi b' q j π π' square flat f hf).sheaf =
      algebraicSpaceLocalLiftSheaf p f₀ j₀ hj := by
  rfl

include hi square flat in
/-- The canonical derivation pseudo-torsor satisfies the affine chart
derivation-action condition. The sign is `+D` by construction of the
translate; negating the action can violate the formula for `D`, but need
not always do so (when negation is the identity on the coefficient sheaf,
translating by `-D` is translating by `D`). -/
theorem affineChartSquareZeroLiftAction_chartFormula :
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
    isAffineChartDerivationAction i hi b' q j π π' square f hf
      (canonicalDerivationPseudoTorsor i hi b' q j π π' square flat f hf)
      (canonicalDerivationPseudoTorsor_sheaf i hi b' q j π π' square flat f hf) := by
  intro b p X₀ X₁ f₀ j₀ hj L S OS J M G A _ A' jA πA πA' fA I
  refine ⟨(localLift_chartCompatibility i hi b' q j π π' square f hf A).1.w, ?_⟩
  intro comparison s D
  let e := abelianSheafToGrpSheafObjEquiv ((SheafOfModules.toSheaf (O X)).obj M) (op A)
  have hD : (e.symm (e (.ofAdd D))).toAdd = D := by
    rw [MulEquiv.symm_apply_apply]
    rfl
  let asScheme (l : L.obj.obj (op A)) :=
    AlgSpace.ofScheme.preimage (A'.chart.inv ≫ l.val.left)
  let D' := (e.symm (e (.ofAdd D))).toAdd
  let θ := coefficientChartEquiv q (i ≫ b') J
    (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) X
    (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A D'
  have hformula : liftPerturbation q jA I fA (asScheme s)
      (asScheme (canonicalDerivationAction i hi b' q j π π' square flat f hf (op A)
        (e (.ofAdd D)) s)) (θ ≫ comparison) := by
    dsimp only [canonicalDerivationAction]
    exact canonicalDerivationAction_unique_perturbation i hi b' q j π π' square f hf (op A)
      (e (.ofAdd D)) s
  have hθD : θ = coefficientChartEquiv q (i ≫ b') J
      (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) X
      (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A D := congrArg _ hD
  obtain ⟨θ', hident, hθ⟩ := chartCoefficient_differentialHom_exists i b' q π f hf J
    (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) A D
  intro _ _ _ _ U hU a v
  let translates (t : L.obj.obj (op A)) : Prop :=
    ∃ (hg : ⊤ ≤ asScheme s ⁻¹ᵁ U) (hg' : ⊤ ≤ asScheme t ⁻¹ᵁ U) (k : Γ(I.sheaf, ⊤)),
      (asScheme t).appLE U ⊤ hg' a = (asScheme s).appLE U ⊤ hg a +
        (show Γ(A'.U, ⊤) from I.sheafι.app ⊤ k) ∧
      ((Scheme.Modules.pullbackPushforwardAdjunction jA).unit.app I.sheaf).app ⊤ k =
        comparison.app ⊤ v
  change translates (canonicalDerivationAction i hi b' q j π π' square flat f hf (op A)
    (e (.ofAdd D)) s)
  obtain ⟨hg, hg', k, happ, hunit⟩ := liftPerturbation_apply q hformula U ⊤ hU a
  let Ω := (HodgeAtoms.schemeDifferentialPair q).1
  let dx := ((Scheme.Modules.pullback fA).obj Ω).val.map (homOfLE hU).op
    (((Scheme.Modules.pullbackPushforwardAdjunction fA).unit.app Ω).app U
      ((HodgeAtoms.schemeDifferentialPair q).2.d a))
  have hcomp : (θ ≫ comparison).app ⊤ dx = comparison.app ⊤ (θ.app ⊤ dx) := by
    exact (congrArg (fun m => m dx)
      (Scheme.Modules.Hom.comp_app (U := ⊤) θ comparison)).trans
        (ConcreteCategory.comp_apply (θ.app ⊤) (comparison.app ⊤) dx)
  have heval : θ.app ⊤ dx = v := by
    rw [hθD, ← hident]
    exact hθ U hU a
  exact ⟨hg, hg', k, happ, hunit.trans (hcomp.trans (congrArg (comparison.app ⊤) heval))⟩

variable [smooth : Smooth q]

include hi square flat smooth in
/-- The sheaf of local lifts is a pseudo-torsor under the coefficient sheaf,
with its action given by adding the derivation corresponding to a coefficient section. -/
@[blueprint "affine_chart_square_zero_lift_action"]
theorem affineChartSquareZeroLiftAction :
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
    ∃ (P : HodgeAtoms.PseudoTorsor G) (e : P.sheaf = L),
      isAffineChartDerivationAction i hi b' q j π π' square f hf P e := by
  exact ⟨canonicalDerivationPseudoTorsor i hi b' q j π π' square flat f hf,
    canonicalDerivationPseudoTorsor_sheaf i hi b' q j π π' square flat f hf,
    affineChartSquareZeroLiftAction_chartFormula i hi b' q j π π' square flat f hf⟩

end HodgeAtoms.Stack
