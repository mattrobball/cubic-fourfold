module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.global_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_chart_coefficient_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.isAffineChartDerivationAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.isAffineChartDerivationAction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.canonicalDerivationActionUnique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.chartLiftCompatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.lift_change.chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.lift_change.lift_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.local_lift_pullback.chart_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.local_lift_pullback.lift_translate_two_bases
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.coefficient_map_core
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.square_category.api
import HodgeAtoms.Blueprint.Attr

public noncomputable section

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

private theorem liftPerturbation_congr_theta
    {B Y V V' : Scheme.{u}} (q : Y ⟶ B) (k : V ⟶ V')
    (I : V'.IdealSheafData) (a : V ⟶ Y) (g g' : V' ⟶ Y)
    {θ θ' : (Scheme.Modules.pullback a).obj
        (HodgeAtoms.schemeDifferentialPair q).1 ⟶
      (Scheme.Modules.pullback k).obj I.sheaf}
    (hθ : θ = θ') (h : liftPerturbation q k I a g g' θ) :
    liftPerturbation q k I a g g' θ' := by
  rw [← hθ]
  exact h

/-- Reassociate the coefficient comparison as the isomorphism of the chart square. -/
theorem liftPerturbation_of_chart_square
    {B Y T T' A A' : Scheme.{u}} (q : Y ⟶ B) (i : T ⟶ T')
    (p : A ⟶ T) (r : A' ⟶ T') (j : A ⟶ A') (h : j ≫ r = p ≫ i)
    (f : A ⟶ Y) (g t : A' ⟶ Y)
    (θ : (Scheme.Modules.pullback f).obj (HodgeAtoms.schemeDifferentialPair q).1 ⟶
      (Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf))
    (ht : liftPerturbation q j (i.ker.comap r) f g t (θ ≫
      (Scheme.Modules.pullbackComp p i).hom.app i.ker.sheaf ≫
      (Scheme.Modules.pullbackCongr h.symm).hom.app i.ker.sheaf ≫
      (Scheme.Modules.pullbackComp j r).inv.app i.ker.sheaf ≫
      (Scheme.Modules.pullback j).map (i.ker.pullbackSheafHom r))) :
    liftPerturbation q j (i.ker.comap r) f g t (θ ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk h.symm)).hom.app i.ker.sheaf ≫
      (Scheme.Modules.pullback j).map (i.ker.pullbackSheafHom r)) := by
  simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Category.assoc]
  exact ht

/-- Lift the chart squares and precompose local lifts, compatibly with restriction. -/
theorem exists_chart_localLiftMap
    {R : Type u} [CommRing R] {Y T₁ T₁' T₂ T₂' : Scheme.{u}}
    [IsAffine T₁] [IsAffine T₁'] [IsAffine T₂] [IsAffine T₂']
    (q : Y ⟶ Spec (CommRingCat.of R)) [Smooth q]
    (i₁ : T₁ ⟶ T₁') (hi₁ : IsSquareZeroThickening i₁)
    (i₂ : T₂ ⟶ T₂') (hi₂ : IsSquareZeroThickening i₂)
    (b₁ : T₁' ⟶ Spec (CommRingCat.of R)) (b₂ : T₂' ⟶ Spec (CommRingCat.of R))
    {X₁ X₁' X₂ X₂' : AlgSpace.{u}}
    (j₁ : X₁ ⟶ X₁') (π₁ : X₁ ⟶ AlgSpace.ofScheme.obj T₁)
    (π₁' : X₁' ⟶ AlgSpace.ofScheme.obj T₁')
    (sq₁ : IsPullback j₁ π₁ π₁' (AlgSpace.ofScheme.map i₁))
    (pr₁ : IsProperHom π₁.hom) (fl₁ : HoldsViaSome @Flat π₁'.hom)
    (j₂ : X₂ ⟶ X₂') (π₂ : X₂ ⟶ AlgSpace.ofScheme.obj T₂)
    (π₂' : X₂' ⟶ AlgSpace.ofScheme.obj T₂')
    (sq₂ : IsPullback j₂ π₂ π₂' (AlgSpace.ofScheme.map i₂))
    (pr₂ : IsProperHom π₂.hom) (fl₂ : HoldsViaSome @Flat π₂'.hom)
    (f₁ : X₁ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₁ : f₁ ≫ AlgSpace.ofScheme.map q = π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁))
    (f₂ : X₂ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₂ : f₂ ≫ AlgSpace.ofScheme.map q = π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂))
    (a : T₁ ⟶ T₂) (a' : T₁' ⟶ T₂') (ha : a ≫ i₂ = i₁ ≫ a')
    (ha' : a' ≫ b₂ = b₁)
    (c : X₁ ⟶ X₂) (c' : X₁' ⟶ X₂')
    (hc : j₁ ≫ c' = c ≫ j₂) (hcπ : c ≫ π₂ = π₁ ≫ AlgSpace.ofScheme.map a)
    (hcπ' : c' ≫ π₂' = π₁' ≫ AlgSpace.ofScheme.map a')
    (hcf : c ≫ f₂ = f₁) :
    letI : HasExt.{u + 1} (Sheaf (Et X₁) AddCommGrpCat.{u + 1}) :=
      hasExt_of_enoughInjectives _
    letI : HasExt.{u + 1} (Sheaf (Et X₂) AddCommGrpCat.{u + 1}) :=
      hasExt_of_enoughInjectives _
    let J₁ := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
    let J₂ := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
    let hJ₁ := Scheme.Modules.isQuasicoherent_pullback i₁ i₁.ker.sheaf
    let hJ₂ := Scheme.Modules.isQuasicoherent_pullback i₂ i₂.ker.sheaf
    let F₁ := (SheafOfModules.toSheaf (O X₁)).obj
      (coefficientSheaf q (i₁ ≫ b₁) J₁ hJ₁ X₁
        (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁)
    let F₂ := (SheafOfModules.toSheaf (O X₂)).obj
      (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂
        (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)
    let hj₁ := squareZeroBaseChange_nilpotent i₁ hi₁ j₁ π₁ π₁' sq₁
    let inv₁ := exists_algebraic_space_etale_nilpotent_thickening_lift j₁ hj₁
    let lift₁ := inv₁.choose
    let c₁ := inv₁.choose_spec.choose_spec.choose_spec.choose
    let hj₂ := squareZeroBaseChange_nilpotent i₂ hi₂ j₂ π₂ π₂' sq₂
    let inv₂ := exists_algebraic_space_etale_nilpotent_thickening_lift j₂ hj₂
    let lift₂ := inv₂.choose
    let c₂ := inv₂.choose_spec.choose_spec.choose_spec.choose
    let X0₁ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of R))) :=
      Over.mk (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁))
    let X1₁ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of R))) :=
      Over.mk (π₁' ≫ AlgSpace.ofScheme.map b₁)
    let f0₁ : X0₁ ⟶ Over.mk (AlgSpace.ofScheme.map q) := Over.homMk f₁ hf₁
    let j0₁ : X0₁ ⟶ X1₁ := Over.homMk j₁ (by
      change j₁ ≫ π₁' ≫ AlgSpace.ofScheme.map b₁ =
        π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, sq₁.w])
    let L₁ := algebraicSpaceLocalLiftSheaf (AlgSpace.ofScheme.map q) f0₁ j0₁ hj₁
    let X0₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of R))) :=
      Over.mk (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂))
    let X1₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of R))) :=
      Over.mk (π₂' ≫ AlgSpace.ofScheme.map b₂)
    let f0₂ : X0₂ ⟶ Over.mk (AlgSpace.ofScheme.map q) := Over.homMk f₂ hf₂
    let j0₂ : X0₂ ⟶ X1₂ := Over.homMk j₂ (by
      change j₂ ≫ π₂' ≫ AlgSpace.ofScheme.map b₂ =
        π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, sq₂.w])
    let L₂ := algebraicSpaceLocalLiftSheaf (AlgSpace.ofScheme.map q) f0₂ j0₂ hj₂
    let P₁ := canonicalDerivationPseudoTorsor i₁ hi₁ b₁ q j₁ π₁ π₁' sq₁ fl₁ f₁ hf₁
    let P₂ := canonicalDerivationPseudoTorsor i₂ hi₂ b₂ q j₂ π₂ π₂' sq₂ fl₂ f₂ hf₂
    let G₁ := (abelianSheafToGrpSheaf (Et X₁)).obj F₁
    let G₂ := (abelianSheafToGrpSheaf (Et X₂)).obj F₂
    let B := inverseImageSquareCategory X₁ X₂ c
    let p₁ := B.2.1
    let p₂ := B.2.2
    ∃ (w : ∀ W : B.1, (lift₁.functor.obj (p₁.obj W)).U ⟶
          (lift₂.functor.obj (p₂.obj W)).U)
      (ρ : p₂.op ⋙ L₂.obj ⟶ p₁.op ⋙ L₁.obj),
      (∀ W : B.1,
        AlgSpace.ofScheme.preimage
            ((p₁.obj W).chart.inv ≫ c₁.app (p₁.obj W) ≫
              (lift₁.functor.obj (p₁.obj W)).chart.hom) ≫ w W =
          AlgSpace.ofScheme.preimage
              ((p₁.obj W).chart.inv ≫ W.obj.hom ≫ (p₂.obj W).chart.hom) ≫
            AlgSpace.ofScheme.preimage
              ((p₂.obj W).chart.inv ≫ c₂.app (p₂.obj W) ≫
                (lift₂.functor.obj (p₂.obj W)).chart.hom)) ∧
      (∀ W : B.1,
        w W ≫ schemeChartToBase (lift₂.functor.obj (p₂.obj W))
            (HodgeAtoms.Stack.ofPresheafHom π₂'.hom) =
          schemeChartToBase (lift₁.functor.obj (p₁.obj W))
              (HodgeAtoms.Stack.ofPresheafHom π₁'.hom) ≫ a') ∧
      (∀ (W : B.1) (s : L₂.obj.obj (op (p₂.obj W))),
        AlgSpace.ofScheme.preimage
            ((lift₁.functor.obj (p₁.obj W)).chart.inv ≫ (ρ.app (op W) s).val.left) =
          w W ≫ AlgSpace.ofScheme.preimage
            ((lift₂.functor.obj (p₂.obj W)).chart.inv ≫ s.val.left)) ∧
          (∀ {W W' : B.1} (r : W ⟶ W')
              (s : L₂.obj.obj (op (p₂.obj W'))),
            L₁.obj.map (p₁.map r).op (ρ.app (op W') s) =
              ρ.app (op W) (L₂.obj.map (p₂.map r).op s)) ∧
          (∀ (g : X₂' ⟶ AlgSpace.ofScheme.obj Y),
            j₂ ≫ g = f₂ →
            g ≫ AlgSpace.ofScheme.map q = π₂' ≫ AlgSpace.ofScheme.map b₂ →
            ∀ (W : B.1) (s : L₂.obj.obj (op (p₂.obj W))),
              let A₁ := p₁.obj W
              let A₂ := p₂.obj W
              let A₁' := lift₁.functor.obj A₁
              let A₂' := lift₂.functor.obj A₂
              AlgSpace.ofScheme.preimage (A₂'.chart.inv ≫ s.val.left) =
                  schemeChartToBase A₂'
                      (HodgeAtoms.Stack.ofPresheafHom g.hom) →
                AlgSpace.ofScheme.preimage
                      (A₁'.chart.inv ≫ (ρ.app (op W) s).val.left) =
                    schemeChartToBase A₁'
                      (HodgeAtoms.Stack.ofPresheafHom (c' ≫ g).hom)) := by
  classical
  letI : HasExt.{u + 1} (Sheaf (Et X₁) AddCommGrpCat.{u + 1}) :=
    hasExt_of_enoughInjectives _
  letI : HasExt.{u + 1} (Sheaf (Et X₂) AddCommGrpCat.{u + 1}) :=
    hasExt_of_enoughInjectives _
  intro J₁ J₂ hJ₁ hJ₂ F₁ F₂ hj₁ inv₁ lift₁ c₁ hj₂ inv₂ lift₂ c₂
    X0₁ X1₁ f0₁ j0₁ L₁ X0₂ X1₂ f0₂ j0₂ L₂ P₁ P₂ G₁ G₂ B p₁ p₂
  let v'₁ := inv₁.choose_spec.choose_spec.choose
  let v'₂ := inv₂.choose_spec.choose_spec.choose
  have hv'₁app : ∀ A : Charts X₁', v'₁.app A =
      (⟨homOfStrongTrans A.object.v⟩ : A.object.V ⟶ X₁') := fun A =>
    ObjectProperty.hom_ext _
      (inv₁.choose_spec.choose_spec.choose_spec.choose_spec.2.1 A)
  have hv'₂app : ∀ A : Charts X₂', v'₂.app A =
      (⟨homOfStrongTrans A.object.v⟩ : A.object.V ⟶ X₂') := fun A =>
    ObjectProperty.hom_ext _
      (inv₂.choose_spec.choose_spec.choose_spec.choose_spec.2.1 A)
  let sChart : ∀ W : B.1, (p₁.obj W).U ⟶ (p₂.obj W).U := fun W =>
    AlgSpace.ofScheme.preimage
      ((p₁.obj W).chart.inv ≫ W.obj.hom ≫ (p₂.obj W).chart.hom)
  let jA₁ : ∀ W : B.1, (p₁.obj W).U ⟶
      (lift₁.functor.obj (p₁.obj W)).U := fun W =>
    AlgSpace.ofScheme.preimage
      ((p₁.obj W).chart.inv ≫ c₁.app (p₁.obj W) ≫
        (lift₁.functor.obj (p₁.obj W)).chart.hom)
  let jA₂ : ∀ W : B.1, (p₂.obj W).U ⟶
      (lift₂.functor.obj (p₂.obj W)).U := fun W =>
    AlgSpace.ofScheme.preimage
      ((p₂.obj W).chart.inv ≫ c₂.app (p₂.obj W) ≫
        (lift₂.functor.obj (p₂.obj W)).chart.hom)
  let asScheme₁ : ∀ W : B.1, ∀ l : L₁.obj.obj (op (p₁.obj W)),
      (lift₁.functor.obj (p₁.obj W)).U ⟶ Y := fun W l =>
    AlgSpace.ofScheme.preimage
      ((lift₁.functor.obj (p₁.obj W)).chart.inv ≫ l.val.left)
  let asScheme₂ : ∀ W : B.1, ∀ l : L₂.obj.obj (op (p₂.obj W)),
      (lift₂.functor.obj (p₂.obj W)).U ⟶ Y := fun W l =>
    AlgSpace.ofScheme.preimage
      ((lift₂.functor.obj (p₂.obj W)).chart.inv ≫ l.val.left)
  let fA₁ : ∀ W : B.1, (p₁.obj W).U ⟶ Y := fun W =>
    schemeChartToBase (p₁.obj W)
      (HodgeAtoms.Stack.ofPresheafHom f₁.hom)
  let fA₂ : ∀ W : B.1, (p₂.obj W).U ⟶ Y := fun W =>
    schemeChartToBase (p₂.obj W)
      (HodgeAtoms.Stack.ofPresheafHom f₂.hom)
  let πA₁' : ∀ W : B.1, (lift₁.functor.obj (p₁.obj W)).U ⟶ T₁' := fun W =>
    schemeChartToBase (lift₁.functor.obj (p₁.obj W))
      (HodgeAtoms.Stack.ofPresheafHom π₁'.hom)
  let πA₂' : ∀ W : B.1, (lift₂.functor.obj (p₂.obj W)).U ⟶ T₂' := fun W =>
    schemeChartToBase (lift₂.functor.obj (p₂.obj W))
      (HodgeAtoms.Stack.ofPresheafHom π₂'.hom)
  let πA₁ : ∀ W : B.1, (p₁.obj W).U ⟶ T₁ := fun W =>
    schemeChartToBase (p₁.obj W)
      (HodgeAtoms.Stack.ofPresheafHom π₁.hom)
  let πA₂ : ∀ W : B.1, (p₂.obj W).U ⟶ T₂ := fun W =>
    schemeChartToBase (p₂.obj W)
      (HodgeAtoms.Stack.ofPresheafHom π₂.hom)
  obtain ⟨ω, w, hwmap, hω₁, hω₂, hω₃, hover, hrest, hbase, hnatScheme⟩ :=
    exists_inverseImageSquareChartTransport q i₁ hi₁ i₂ hi₂ b₁ b₂
      j₁ π₁ π₁' sq₁ fl₁ j₂ π₂ π₂' sq₂ fl₂ f₁ hf₁ f₂ hf₂
      a a' ha ha' c c' hc hcπ hcπ'
  have hgeo₁ : ∀ W : B.1,
      IsPullback (jA₁ W)
          (schemeChartToBase (p₁.obj W) (HodgeAtoms.Stack.ofPresheafHom π₁.hom))
          (πA₁' W) i₁ ∧
        IsSquareZeroThickening (jA₁ W) ∧
        (jA₁ W).ker = i₁.ker.comap (πA₁' W) ∧
        (∀ l : L₁.obj.obj (op (p₁.obj W)),
          jA₁ W ≫ asScheme₁ W l = fA₁ W ∧
            asScheme₁ W l ≫ q = πA₁' W ≫ b₁) ∧
        (∀ (g : (lift₁.functor.obj (p₁.obj W)).U ⟶ Y),
          jA₁ W ≫ g = fA₁ W →
          g ≫ q = πA₁' W ≫ b₁ → ∃ l, asScheme₁ W l = g) := fun W =>
    localLift_chartCompatibility i₁ hi₁ b₁ q j₁ π₁ π₁' sq₁ f₁ hf₁ (p₁.obj W)
  have hgeo₂ : ∀ W : B.1,
      IsPullback (jA₂ W)
          (schemeChartToBase (p₂.obj W) (HodgeAtoms.Stack.ofPresheafHom π₂.hom))
          (πA₂' W) i₂ ∧
        IsSquareZeroThickening (jA₂ W) ∧
        (jA₂ W).ker = i₂.ker.comap (πA₂' W) ∧
        (∀ l : L₂.obj.obj (op (p₂.obj W)),
          jA₂ W ≫ asScheme₂ W l = fA₂ W ∧
            asScheme₂ W l ≫ q = πA₂' W ≫ b₂) ∧
        (∀ (g : (lift₂.functor.obj (p₂.obj W)).U ⟶ Y),
          jA₂ W ≫ g = fA₂ W →
          g ≫ q = πA₂' W ≫ b₂ → ∃ l, asScheme₂ W l = g) := fun W =>
    localLift_chartCompatibility i₂ hi₂ b₂ q j₂ π₂ π₂' sq₂ f₂ hf₂ (p₂.obj W)
  have asScheme₁_inj : ∀ W : B.1,
      ∀ s t : L₁.obj.obj (op (p₁.obj W)),
        asScheme₁ W s = asScheme₁ W t → s = t := by
    intro W s t h
    have he := congrArg AlgSpace.ofScheme.map h
    dsimp only [asScheme₁] at he
    rw [Functor.map_preimage, Functor.map_preimage] at he
    exact Subtype.ext (Over.OverMorphism.ext
      ((cancel_epi ((lift₁.functor.obj (p₁.obj W)).chart.inv)).mp he))
  have hchart_y : ∀ W : B.1, sChart W ≫ fA₂ W = fA₁ W := by
    intro W
    have h := schemeChartToBase_square_comp_y c W f₂
    rw [hcf] at h
    exact h
  have hex : ∀ (W : B.1) (s : L₂.obj.obj (op (p₂.obj W))),
      ∃ l : L₁.obj.obj (op (p₁.obj W)),
        asScheme₁ W l = w W ≫ asScheme₂ W s := by
    intro W s
    have h1 : jA₁ W ≫ (w W ≫ asScheme₂ W s) = fA₁ W := by
      have hrestW := hrest W
      have hof2 := (hgeo₂ W).2.2.2.1 s
      calc
        jA₁ W ≫ (w W ≫ asScheme₂ W s)
            = (jA₁ W ≫ w W) ≫ asScheme₂ W s :=
                (Category.assoc (jA₁ W) (w W) (asScheme₂ W s)).symm
        _ = (sChart W ≫ jA₂ W) ≫ asScheme₂ W s :=
                congrArg (fun m => m ≫ asScheme₂ W s) hrestW
        _ = sChart W ≫ (jA₂ W ≫ asScheme₂ W s) :=
                Category.assoc (sChart W) (jA₂ W) (asScheme₂ W s)
        _ = sChart W ≫ fA₂ W :=
                congrArg (fun m => sChart W ≫ m) hof2.1
        _ = fA₁ W := hchart_y W
    have h2 : (w W ≫ asScheme₂ W s) ≫ q = πA₁' W ≫ b₁ := by
      have hof2 := (hgeo₂ W).2.2.2.1 s
      have h1' : w W ≫ asScheme₂ W s ≫ q = w W ≫ (πA₂' W ≫ b₂) :=
        congrArg (fun m => w W ≫ m) hof2.2
      have h2' : w W ≫ (πA₂' W ≫ b₂) =
          (w W ≫ πA₂' W) ≫ b₂ :=
        (Category.assoc (w W) (πA₂' W) b₂).symm
      have h3' : (w W ≫ πA₂' W) ≫ b₂ =
          (πA₁' W ≫ a') ≫ b₂ :=
        congrArg (fun m => m ≫ b₂) (hbase W)
      have h4' : (πA₁' W ≫ a') ≫ b₂ =
          πA₁' W ≫ b₁ := by
        rw [Category.assoc, ha']
      calc
        (w W ≫ asScheme₂ W s) ≫ q
            = w W ≫ (asScheme₂ W s ≫ q) :=
                Category.assoc (w W) (asScheme₂ W s) q
        _ = w W ≫ (πA₂' W ≫ b₂) :=
                congrArg (fun m => w W ≫ m) hof2.2
        _ = (w W ≫ πA₂' W) ≫ b₂ :=
                (Category.assoc (w W) (πA₂' W) b₂).symm
        _ = (πA₁' W ≫ a') ≫ b₂ :=
                congrArg (fun m => m ≫ b₂) (hbase W)
        _ = πA₁' W ≫ b₁ := by rw [Category.assoc, ha']
    obtain ⟨l, hl⟩ := (hgeo₁ W).2.2.2.2 (w W ≫ asScheme₂ W s) h1 h2
    exact ⟨l, hl⟩
  choose Rmap hRmap using hex
  have hRnat : ∀ {W W' : B.1} (r : W ⟶ W')
      (s : L₂.obj.obj (op (p₂.obj W'))),
      L₁.obj.map (p₁.map r).op (Rmap W' s) =
        Rmap W (L₂.obj.map (p₂.map r).op s) := by
    intro W W' r s
    let r₁ := AlgSpace.ofScheme.preimage
      ((lift₁.functor.obj (p₁.obj W)).chart.inv ≫
        (lift₁.functor.map (p₁.map r)).hom.φ ≫
        (lift₁.functor.obj (p₁.obj W')).chart.hom)
    let r₂ := AlgSpace.ofScheme.preimage
      ((lift₂.functor.obj (p₂.obj W)).chart.inv ≫
        (lift₂.functor.map (p₂.map r)).hom.φ ≫
        (lift₂.functor.obj (p₂.obj W')).chart.hom)
    have h₁ : r₁ ≫ asScheme₁ W' (Rmap W' s) =
        asScheme₁ W (L₁.obj.map (p₁.map r).op (Rmap W' s)) :=
      localLift_restrict_asScheme (AlgSpace.ofScheme.map q) f0₁ j0₁ hj₁
        (p₁.map r) (Rmap W' s)
    have h₂ : r₂ ≫ asScheme₂ W' s =
        asScheme₂ W (L₂.obj.map (p₂.map r).op s) :=
      localLift_restrict_asScheme (AlgSpace.ofScheme.map q) f0₂ j0₂ hj₂
        (p₂.map r) s
    apply asScheme₁_inj W
    exact h₁.symm.trans
      ((congrArg (fun m => r₁ ≫ m) (hRmap W' s)).trans
        ((Category.assoc r₁ (w W') (asScheme₂ W' s)).symm.trans
          ((congrArg (fun m => m ≫ asScheme₂ W' s)
              (hnatScheme r)).trans
            ((Category.assoc (w W) r₂ (asScheme₂ W' s)).trans
              ((congrArg (fun m => w W ≫ m) h₂).trans
                (hRmap W (L₂.obj.map (p₂.map r).op s)).symm)))))
  let rho : p₂.op ⋙ L₂.obj ⟶ p₁.op ⋙ L₁.obj :=
    { app := fun X => ↾ fun s => Rmap X.unop s
      naturality := by
        intro X Y f
        ext s
        exact (hRnat f.unop s).symm }
  refine ⟨w, rho, hrest, hbase, hRmap, hRnat, ?_⟩
  · intro g hg hgq W s
    dsimp only
    intro hs
    let A₁' := lift₁.functor.obj (p₁.obj W)
    let A₂' := lift₂.functor.obj (p₂.obj W)
    have hs' : asScheme₂ W s =
        schemeChartToBase A₂' (HodgeAtoms.Stack.ofPresheafHom g.hom) := hs
    have hchartW : w W ≫
        schemeChartToBase A₂' (HodgeAtoms.Stack.ofPresheafHom g.hom) =
        schemeChartToBase A₁' (HodgeAtoms.Stack.ofPresheafHom (c' ≫ g).hom) := by
      apply AlgSpace.ofScheme.map_injective
      rw [Functor.map_comp, ofScheme_map_schemeChartToBase, ofScheme_map_schemeChartToBase,
        ← hv'₂app A₂', ← hv'₁app A₁']
      simpa only [Category.assoc] using congrArg (fun v => v ≫ g) (hover W)
    exact (hRmap W s).trans ((congrArg (fun v => w W ≫ v) hs').trans hchartW)

section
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
/-- The chart perturbation formula with an additive coefficient and the square comparison. -/
theorem chartTranslation_perturbation :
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
    let invariance := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
    let lift := invariance.choose
    let c := invariance.choose_spec.choose_spec.choose_spec.choose
    let F := (SheafOfModules.toSheaf (O X)).obj M
    ∀ (A : Charts X) (D : F.obj.obj (op A)) (s : L.obj.obj (op A)),
      let A' := lift.functor.obj A
      let jA := AlgSpace.ofScheme.preimage (A.chart.inv ≫ c.app A ≫ A'.chart.hom)
      let πA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom π.hom)
      let πA' := schemeChartToBase A' (HodgeAtoms.Stack.ofPresheafHom π'.hom)
      let fA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom f.hom)
      let asScheme (l : L.obj.obj (op A)) :=
        AlgSpace.ofScheme.preimage (A'.chart.inv ≫ l.val.left)
      let z := abelianSheafToGrpSheafObjEquiv F (op A) (.ofAdd D)
      let t := canonicalDerivationTranslate i hi b' q j π π' square f hf (op A) z s
      let θ := coefficientChartEquiv q (i ≫ b') J
        (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) X
        (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A D
      ∀ h : jA ≫ πA' = πA ≫ i,
        liftPerturbation q jA (i.ker.comap πA') fA (asScheme s) (asScheme t)
          (θ ≫ (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk h.symm)).hom.app i.ker.sheaf ≫
            (Scheme.Modules.pullback jA).map (i.ker.pullbackSheafHom πA')) := by
  intro b p X₀ X₁ f₀ j₀ hj L S OS J M G invariance lift c F A D s A' jA πA πA' fA asScheme z t θ h
  let cmp :=
    (Scheme.Modules.pullbackComp πA i).hom.app i.ker.sheaf ≫
      (Scheme.Modules.pullbackCongr h.symm).hom.app i.ker.sheaf ≫
      (Scheme.Modules.pullbackComp jA πA').inv.app i.ker.sheaf ≫
      (Scheme.Modules.pullback jA).map (i.ker.pullbackSheafHom πA')
  have hz : ((abelianSheafToGrpSheafObjEquiv F (op A)).symm z).toAdd = D := by
    unfold z
    rw [MulEquiv.symm_apply_apply, toAdd_ofAdd]
  have hθ : coefficientChartEquiv q (i ≫ b') J
      (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) X
      (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A
      (((abelianSheafToGrpSheafObjEquiv F (op A)).symm z).toAdd) = θ :=
    by rw [hz]
  exact liftPerturbation_of_chart_square q i πA πA' jA h fA (asScheme s) (asScheme t) θ
    (liftPerturbation_congr_theta q jA (i.ker.comap πA') fA (asScheme s) (asScheme t)
      (congrArg (fun m => m ≫ cmp) hθ)
      (canonicalDerivationAction_unique_perturbation i hi b' q j π π' square f hf (op A) z s))

end

/-- Translation commutes with a single lifted chart square whose coefficients agree. -/
theorem chartTranslation_twoBases
    {R : Type u} [CommRing R] {Y T₁ T₁' T₂ T₂' : Scheme.{u}}
    [IsAffine T₁] [IsAffine T₁'] [IsAffine T₂] [IsAffine T₂']
    (q : Y ⟶ Spec (CommRingCat.of R)) [Smooth q]
    (i₁ : T₁ ⟶ T₁') (hi₁ : IsSquareZeroThickening i₁)
    (i₂ : T₂ ⟶ T₂') (hi₂ : IsSquareZeroThickening i₂)
    (b₁ : T₁' ⟶ Spec (CommRingCat.of R)) (b₂ : T₂' ⟶ Spec (CommRingCat.of R))
    {X₁ X₁' X₂ X₂' : AlgSpace.{u}}
    (j₁ : X₁ ⟶ X₁') (π₁ : X₁ ⟶ AlgSpace.ofScheme.obj T₁)
    (π₁' : X₁' ⟶ AlgSpace.ofScheme.obj T₁')
    (sq₁ : IsPullback j₁ π₁ π₁' (AlgSpace.ofScheme.map i₁))
    (j₂ : X₂ ⟶ X₂') (π₂ : X₂ ⟶ AlgSpace.ofScheme.obj T₂)
    (π₂' : X₂' ⟶ AlgSpace.ofScheme.obj T₂')
    (sq₂ : IsPullback j₂ π₂ π₂' (AlgSpace.ofScheme.map i₂))
    (f₁ : X₁ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₁ : f₁ ≫ AlgSpace.ofScheme.map q = π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁))
    (f₂ : X₂ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₂ : f₂ ≫ AlgSpace.ofScheme.map q = π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂))
    (a : T₁ ⟶ T₂) (a' : T₁' ⟶ T₂') (ha : a ≫ i₂ = i₁ ≫ a')
    (k : (Scheme.Modules.pullback a').obj i₂.ker.sheaf ⟶ i₁.ker.sheaf)
    (hk : k ≫ i₁.ker.sheafι = i₂.ker.pullbackSheafHom a' ≫ (i₂.ker.comap a').sheafι)
    (A₁ : Charts X₁) (A₂ : Charts X₂) :
    let J₁ := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
    let J₂ := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
    let hJ₁ := Scheme.Modules.isQuasicoherent_pullback i₁ i₁.ker.sheaf
    let hJ₂ := Scheme.Modules.isQuasicoherent_pullback i₂ i₂.ker.sheaf
    let F₁ := (SheafOfModules.toSheaf (O X₁)).obj
      (coefficientSheaf q (i₁ ≫ b₁) J₁ hJ₁ X₁
        (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁)
    let F₂ := (SheafOfModules.toSheaf (O X₂)).obj
      (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂
        (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)
    let hj₁ := squareZeroBaseChange_nilpotent i₁ hi₁ j₁ π₁ π₁' sq₁
    let inv₁ := exists_algebraic_space_etale_nilpotent_thickening_lift j₁ hj₁
    let lift₁ := inv₁.choose
    let c₁ := inv₁.choose_spec.choose_spec.choose_spec.choose
    let hj₂ := squareZeroBaseChange_nilpotent i₂ hi₂ j₂ π₂ π₂' sq₂
    let inv₂ := exists_algebraic_space_etale_nilpotent_thickening_lift j₂ hj₂
    let lift₂ := inv₂.choose
    let c₂ := inv₂.choose_spec.choose_spec.choose_spec.choose
    let X0₁ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of R))) :=
      Over.mk (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁))
    let X1₁ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of R))) :=
      Over.mk (π₁' ≫ AlgSpace.ofScheme.map b₁)
    let f0₁ : X0₁ ⟶ Over.mk (AlgSpace.ofScheme.map q) := Over.homMk f₁ hf₁
    let j0₁ : X0₁ ⟶ X1₁ := Over.homMk j₁ (by
      change j₁ ≫ π₁' ≫ AlgSpace.ofScheme.map b₁ =
        π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, sq₁.w])
    let L₁ := algebraicSpaceLocalLiftSheaf (AlgSpace.ofScheme.map q) f0₁ j0₁ hj₁
    let X0₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of R))) :=
      Over.mk (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂))
    let X1₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of R))) :=
      Over.mk (π₂' ≫ AlgSpace.ofScheme.map b₂)
    let f0₂ : X0₂ ⟶ Over.mk (AlgSpace.ofScheme.map q) := Over.homMk f₂ hf₂
    let j0₂ : X0₂ ⟶ X1₂ := Over.homMk j₂ (by
      change j₂ ≫ π₂' ≫ AlgSpace.ofScheme.map b₂ =
        π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, sq₂.w])
    let L₂ := algebraicSpaceLocalLiftSheaf (AlgSpace.ofScheme.map q) f0₂ j0₂ hj₂
    let G₁ := (abelianSheafToGrpSheaf (Et X₁)).obj F₁
    let G₂ := (abelianSheafToGrpSheaf (Et X₂)).obj F₂
    let V₁ := lift₁.functor.obj A₁
    let jA₁ := AlgSpace.ofScheme.preimage (A₁.chart.inv ≫ c₁.app A₁ ≫ V₁.chart.hom)
    let asScheme₁ (l : L₁.obj.obj (op A₁)) :=
      AlgSpace.ofScheme.preimage (V₁.chart.inv ≫ l.val.left)
    let fA₁ := schemeChartToBase A₁ (algebraicSpaceStackMap f₁)
    let πA₁ := schemeChartToBase A₁ (algebraicSpaceStackMap π₁)
    let πA₁' := schemeChartToBase V₁ (HodgeAtoms.Stack.ofPresheafHom π₁'.hom)
    let V₂ := lift₂.functor.obj A₂
    let jA₂ := AlgSpace.ofScheme.preimage (A₂.chart.inv ≫ c₂.app A₂ ≫ V₂.chart.hom)
    let asScheme₂ (l : L₂.obj.obj (op A₂)) :=
      AlgSpace.ofScheme.preimage (V₂.chart.inv ≫ l.val.left)
    let fA₂ := schemeChartToBase A₂ (algebraicSpaceStackMap f₂)
    let πA₂ := schemeChartToBase A₂ (algebraicSpaceStackMap π₂)
    let πA₂' := schemeChartToBase V₂ (HodgeAtoms.Stack.ofPresheafHom π₂'.hom)
    ∀ (v : A₁.U ⟶ A₂.U) (w : V₁.U ⟶ V₂.U)
      (hp : v ≫ πA₂ = πA₁ ≫ a) (_ : w ≫ πA₂' = πA₁' ≫ a')
      (_ : v ≫ jA₂ = jA₁ ≫ w) (hy : v ≫ fA₂ = fA₁)
      (D₂ : F₂.obj.obj (op A₂)) (D₁ : F₁.obj.obj (op A₁))
      (s : L₂.obj.obj (op A₂)) (s₁ : L₁.obj.obj (op A₁))
      (_ : w ≫ asScheme₂ s = asScheme₁ s₁),
    let z₂ : G₂.obj.obj (op A₂) :=
      (abelianSheafToGrpSheafObjEquiv F₂ (op A₂)) (Multiplicative.ofAdd D₂)
    let z₁ : G₁.obj.obj (op A₁) :=
      (abelianSheafToGrpSheafObjEquiv F₁ (op A₁)) (Multiplicative.ofAdd D₁)
    let θ₂ := coefficientChartEquiv q (i₂ ≫ b₂) J₂ hJ₂ X₂
      (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂ A₂ D₂
    let θ₁ := coefficientChartEquiv q (i₁ ≫ b₁) J₁ hJ₁ X₁
      (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁ A₁ D₁
    ∀ (_ : θ₁ =
        (Scheme.Modules.pullbackCongr hy).inv.app
            (HodgeAtoms.schemeDifferentialPair q).1 ≫
          (Scheme.Modules.pullbackComp v (fA₂)).inv.app
            (HodgeAtoms.schemeDifferentialPair q).1 ≫
          (Scheme.Modules.pullback v).map θ₂ ≫
          (Scheme.Modules.pullbackComp v (πA₂)).hom.app J₂ ≫
          (Scheme.Modules.pullbackCongr hp).hom.app J₂ ≫
          (Scheme.Modules.pullbackComp (πA₁) a).inv.app J₂ ≫
          (Scheme.Modules.pullback (πA₁)).map
            ((Scheme.Modules.pullbackComp a i₂).hom.app i₂.ker.sheaf ≫
              (Scheme.Modules.pullbackCongr ha).hom.app i₂.ker.sheaf ≫
              (Scheme.Modules.pullbackComp i₁ a').inv.app i₂.ker.sheaf ≫
              (Scheme.Modules.pullback i₁).map k)),
    let t₂ : L₂.obj.obj (op A₂) :=
      canonicalDerivationTranslate i₂ hi₂ b₂ q j₂ π₂ π₂' sq₂ f₂ hf₂ (op A₂) z₂ s
    let t₁ : L₁.obj.obj (op A₁) :=
      canonicalDerivationTranslate i₁ hi₁ b₁ q j₁ π₁ π₁' sq₁ f₁ hf₁ (op A₁) z₁ s₁
    w ≫ asScheme₂ t₂ = asScheme₁ t₁ := by
  intro J₁ J₂ hJ₁ hJ₂ F₁ F₂ hj₁ inv₁ lift₁ c₁ hj₂ inv₂ lift₂ c₂
    X0₁ X1₁ f0₁ j0₁ L₁ X0₂ X1₂ f0₂ j0₂ L₂ G₁ G₂
    V₁ jA₁ asScheme₁ fA₁ πA₁ πA₁' V₂ jA₂ asScheme₂ fA₂ πA₂ πA₂'
    v w hp hbaseW hrestW hy D₂ D₁ s s₁ hg z₂ z₁ θ₂ θ₁ hθ t₂ t₁
  have hgeo₁ := localLift_chartCompatibility i₁ hi₁ b₁ q j₁ π₁ π₁' sq₁ f₁ hf₁ A₁
  have hgeo₂ := localLift_chartCompatibility i₂ hi₂ b₂ q j₂ π₂ π₂' sq₂ f₂ hf₂ A₂
  have hA₁_w : jA₁ ≫ πA₁' = πA₁ ≫ i₁ := hgeo₁.1.w
  have hA₂_w : jA₂ ≫ πA₂' = πA₂ ≫ i₂ := hgeo₂.1.w
  have hsq : IsSquareZeroThickening (jA₁) := hgeo₁.2.1
  have hideal : (jA₁).ker = i₁.ker.comap (πA₁') := hgeo₁.2.2.1
  have hg₂ : jA₂ ≫ asScheme₂ s = fA₂ := (hgeo₂.2.2.2.1 s).1
  have ht₂ : jA₂ ≫ asScheme₂ t₂ = fA₂ := (hgeo₂.2.2.2.1 t₂).1
  have hg₁ : jA₁ ≫ asScheme₁ s₁ = fA₁ := (hgeo₁.2.2.2.1 s₁).1
  have ht₁ : jA₁ ≫ asScheme₁ t₁ = fA₁ := (hgeo₁.2.2.2.1 t₁).1
  have hA₂ := chartTranslation_perturbation i₂ hi₂ b₂ q j₂ π₂ π₂' sq₂ f₂ hf₂ A₂ D₂ s hA₂_w
  have hA₁ := chartTranslation_perturbation i₁ hi₁ b₁ q j₁ π₁ π₁' sq₁ f₁ hf₁ A₁ D₁ s₁ hA₁_w
  exact liftTranslate_twoBases q i₁ i₂ a a' ha k hk
    (πA₁) (πA₁') (jA₁) hA₁_w
    (πA₂) (πA₂') (jA₂) hA₂_w
    v (w) hp hbaseW hrestW hsq hideal
    (fA₂) (asScheme₂ s) (asScheme₂ t₂) hg₂ ht₂
    (fA₁) (asScheme₁ s₁) (asScheme₁ t₁) hg₁ ht₁
    hy hg θ₂ θ₁ hθ hA₂ hA₁

/-- Under a compatible map of fixed-source lifting data with a coefficient-sheaf map `φ`
satisfying the chart formula, precomposition by the lift of a chart square gives a natural map
`ρ` on the canonical derivation pseudo-torsors. It is equivariant for the coefficient actions
and intertwines restrictions of global lifts. -/
theorem obstructionCompatibleLocalLiftPullback
    {R : Type u} [CommRing R] {Y T₁ T₁' T₂ T₂' : Scheme.{u}}
    [IsAffine T₁] [IsAffine T₁'] [IsAffine T₂] [IsAffine T₂']
    (q : Y ⟶ Spec (CommRingCat.of R)) [Smooth q]
    (i₁ : T₁ ⟶ T₁') (hi₁ : IsSquareZeroThickening i₁)
    (i₂ : T₂ ⟶ T₂') (hi₂ : IsSquareZeroThickening i₂)
    (b₁ : T₁' ⟶ Spec (CommRingCat.of R)) (b₂ : T₂' ⟶ Spec (CommRingCat.of R))
    {X₁ X₁' X₂ X₂' : AlgSpace.{u}}
    (j₁ : X₁ ⟶ X₁') (π₁ : X₁ ⟶ AlgSpace.ofScheme.obj T₁)
    (π₁' : X₁' ⟶ AlgSpace.ofScheme.obj T₁')
    (sq₁ : IsPullback j₁ π₁ π₁' (AlgSpace.ofScheme.map i₁))
    (pr₁ : IsProperHom π₁.hom) (fl₁ : HoldsViaSome @Flat π₁'.hom)
    (j₂ : X₂ ⟶ X₂') (π₂ : X₂ ⟶ AlgSpace.ofScheme.obj T₂)
    (π₂' : X₂' ⟶ AlgSpace.ofScheme.obj T₂')
    (sq₂ : IsPullback j₂ π₂ π₂' (AlgSpace.ofScheme.map i₂))
    (pr₂ : IsProperHom π₂.hom) (fl₂ : HoldsViaSome @Flat π₂'.hom)
    (f₁ : X₁ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₁ : f₁ ≫ AlgSpace.ofScheme.map q = π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁))
    (f₂ : X₂ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₂ : f₂ ≫ AlgSpace.ofScheme.map q = π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂))
    (a : T₁ ⟶ T₂) (a' : T₁' ⟶ T₂') (ha : a ≫ i₂ = i₁ ≫ a')
    (ha' : a' ≫ b₂ = b₁)
    (c : X₁ ⟶ X₂) (c' : X₁' ⟶ X₂')
    (hc : j₁ ≫ c' = c ≫ j₂) (hcπ : c ≫ π₂ = π₁ ≫ AlgSpace.ofScheme.map a)
    (hcπ' : c' ≫ π₂' = π₁' ≫ AlgSpace.ofScheme.map a')
    (hcf : c ≫ f₂ = f₁) :
    letI : HasExt.{u + 1} (Sheaf (Et X₁) AddCommGrpCat.{u + 1}) :=
      hasExt_of_enoughInjectives _
    letI : HasExt.{u + 1} (Sheaf (Et X₂) AddCommGrpCat.{u + 1}) :=
      hasExt_of_enoughInjectives _
    let J₁ := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
    let J₂ := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
    let hJ₁ := Scheme.Modules.isQuasicoherent_pullback i₁ i₁.ker.sheaf
    let hJ₂ := Scheme.Modules.isQuasicoherent_pullback i₂ i₂.ker.sheaf
    let F₁ := (SheafOfModules.toSheaf (O X₁)).obj
      (coefficientSheaf q (i₁ ≫ b₁) J₁ hJ₁ X₁
        (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁)
    let F₂ := (SheafOfModules.toSheaf (O X₂)).obj
      (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂
        (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)
    let hj₁ := squareZeroBaseChange_nilpotent i₁ hi₁ j₁ π₁ π₁' sq₁
    let inv₁ := exists_algebraic_space_etale_nilpotent_thickening_lift j₁ hj₁
    let lift₁ := inv₁.choose
    let c₁ := inv₁.choose_spec.choose_spec.choose_spec.choose
    let hj₂ := squareZeroBaseChange_nilpotent i₂ hi₂ j₂ π₂ π₂' sq₂
    let inv₂ := exists_algebraic_space_etale_nilpotent_thickening_lift j₂ hj₂
    let lift₂ := inv₂.choose
    let c₂ := inv₂.choose_spec.choose_spec.choose_spec.choose
    let X0₁ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of R))) :=
      Over.mk (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁))
    let X1₁ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of R))) :=
      Over.mk (π₁' ≫ AlgSpace.ofScheme.map b₁)
    let f0₁ : X0₁ ⟶ Over.mk (AlgSpace.ofScheme.map q) := Over.homMk f₁ hf₁
    let j0₁ : X0₁ ⟶ X1₁ := Over.homMk j₁ (by
      change j₁ ≫ π₁' ≫ AlgSpace.ofScheme.map b₁ =
        π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, sq₁.w])
    let L₁ := algebraicSpaceLocalLiftSheaf (AlgSpace.ofScheme.map q) f0₁ j0₁ hj₁
    let X0₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of R))) :=
      Over.mk (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂))
    let X1₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of R))) :=
      Over.mk (π₂' ≫ AlgSpace.ofScheme.map b₂)
    let f0₂ : X0₂ ⟶ Over.mk (AlgSpace.ofScheme.map q) := Over.homMk f₂ hf₂
    let j0₂ : X0₂ ⟶ X1₂ := Over.homMk j₂ (by
      change j₂ ≫ π₂' ≫ AlgSpace.ofScheme.map b₂ =
        π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, sq₂.w])
    let L₂ := algebraicSpaceLocalLiftSheaf (AlgSpace.ofScheme.map q) f0₂ j0₂ hj₂
    let P₁ := canonicalDerivationPseudoTorsor i₁ hi₁ b₁ q j₁ π₁ π₁' sq₁ fl₁ f₁ hf₁
    let P₂ := canonicalDerivationPseudoTorsor i₂ hi₂ b₂ q j₂ π₂ π₂' sq₂ fl₂ f₂ hf₂
    let G₁ := (abelianSheafToGrpSheaf (Et X₁)).obj F₁
    let G₂ := (abelianSheafToGrpSheaf (Et X₂)).obj F₂
    let B := inverseImageSquareCategory X₁ X₂ c
    let p₁ := B.2.1
    let p₂ := B.2.2
    ∀ (k : (Scheme.Modules.pullback a').obj i₂.ker.sheaf ⟶ i₁.ker.sheaf),
      k ≫ i₁.ker.sheafι =
        i₂.ker.pullbackSheafHom a' ≫ (i₂.ker.comap a').sheafι →
      (∀ (φ : (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage.obj F₂ ⟶ F₁),
        (∀ (W : B.1)
          (ey : AlgSpace.ofScheme.preimage
              (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom) ≫
                schemeChartToBase (p₂.obj W) (algebraicSpaceStackMap f₂) =
              schemeChartToBase (p₁.obj W) (algebraicSpaceStackMap f₁))
          (et : AlgSpace.ofScheme.preimage
              (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom) ≫
                schemeChartToBase (p₂.obj W) (algebraicSpaceStackMap π₂) =
              schemeChartToBase (p₁.obj W) (algebraicSpaceStackMap π₁) ≫ a)
          (D₂ : F₂.obj.obj (op (p₂.obj W))),
          coefficientChartEquiv q (i₁ ≫ b₁) J₁ hJ₁ X₁
              (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁
              (p₁.obj W)
              (φ.hom.app (op (p₁.obj W))
                (((etaleChartAbelianPullbackData X₁ X₂ c).chartUnit F₂).app
                  (op W) D₂)) =
            (Scheme.Modules.pullbackCongr ey).inv.app
                (HodgeAtoms.schemeDifferentialPair q).1 ≫
              (Scheme.Modules.pullbackComp
                (AlgSpace.ofScheme.preimage
                  (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom))
                (schemeChartToBase (p₂.obj W)
                  (algebraicSpaceStackMap f₂))).inv.app
                  (HodgeAtoms.schemeDifferentialPair q).1 ≫
              (Scheme.Modules.pullback
                (AlgSpace.ofScheme.preimage
                  (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom))).map
                  (coefficientChartEquiv q (i₂ ≫ b₂) J₂ hJ₂ X₂
                    (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂
                    (p₂.obj W) D₂) ≫
              (Scheme.Modules.pullbackComp
                (AlgSpace.ofScheme.preimage
                  (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom))
                (schemeChartToBase (p₂.obj W)
                  (algebraicSpaceStackMap π₂))).hom.app J₂ ≫
              (Scheme.Modules.pullbackCongr et).hom.app J₂ ≫
              (Scheme.Modules.pullbackComp
                (schemeChartToBase (p₁.obj W)
                  (algebraicSpaceStackMap π₁)) a).inv.app J₂ ≫
              (Scheme.Modules.pullback
                (schemeChartToBase (p₁.obj W)
                  (algebraicSpaceStackMap π₁))).map
                ((Scheme.Modules.pullbackComp a i₂).hom.app i₂.ker.sheaf ≫
                  (Scheme.Modules.pullbackCongr ha).hom.app i₂.ker.sheaf ≫
                  (Scheme.Modules.pullbackComp i₁ a').inv.app i₂.ker.sheaf ≫
                  (Scheme.Modules.pullback i₁).map k)) →
        ∃ ρ : p₂.op ⋙ L₂.obj ⟶ p₁.op ⋙ L₁.obj,
          (∀ {W W' : B.1} (r : W ⟶ W')
              (s : L₂.obj.obj (op (p₂.obj W'))),
            L₁.obj.map (p₁.map r).op (ρ.app (op W') s) =
              ρ.app (op W) (L₂.obj.map (p₂.map r).op s)) ∧
          (∀ (W : B.1) (D₂ : F₂.obj.obj (op (p₂.obj W)))
              (s : L₂.obj.obj (op (p₂.obj W))),
            let A₁ := p₁.obj W
            let A₂ := p₂.obj W
            let z₂ := (abelianSheafToGrpSheafObjEquiv F₂ (op A₂))
              (Multiplicative.ofAdd D₂)
            let D₁ := φ.hom.app (op A₁)
              (((etaleChartAbelianPullbackData X₁ X₂ c).chartUnit F₂).app
                (op W) D₂)
            let z₁ := (abelianSheafToGrpSheafObjEquiv F₁ (op A₁))
              (Multiplicative.ofAdd D₁)
            ρ.app (op W)
                (canonicalDerivationTranslate i₂ hi₂ b₂ q j₂ π₂ π₂' sq₂
                  f₂ hf₂ (op A₂) z₂ s) =
              canonicalDerivationTranslate i₁ hi₁ b₁ q j₁ π₁ π₁' sq₁
                f₁ hf₁ (op A₁) z₁ (ρ.app (op W) s)) ∧
          (∀ (g : X₂' ⟶ AlgSpace.ofScheme.obj Y),
            j₂ ≫ g = f₂ →
            g ≫ AlgSpace.ofScheme.map q = π₂' ≫ AlgSpace.ofScheme.map b₂ →
            ∀ (W : B.1) (s : L₂.obj.obj (op (p₂.obj W))),
              let A₁ := p₁.obj W
              let A₂ := p₂.obj W
              let A₁' := lift₁.functor.obj A₁
              let A₂' := lift₂.functor.obj A₂
              AlgSpace.ofScheme.preimage (A₂'.chart.inv ≫ s.val.left) =
                  schemeChartToBase A₂'
                      (HodgeAtoms.Stack.ofPresheafHom g.hom) →
                AlgSpace.ofScheme.preimage
                      (A₁'.chart.inv ≫ (ρ.app (op W) s).val.left) =
                    schemeChartToBase A₁'
                      (HodgeAtoms.Stack.ofPresheafHom (c' ≫ g).hom))) := by
  classical
  letI : HasExt.{u + 1} (Sheaf (Et X₁) AddCommGrpCat.{u + 1}) :=
    hasExt_of_enoughInjectives _
  letI : HasExt.{u + 1} (Sheaf (Et X₂) AddCommGrpCat.{u + 1}) :=
    hasExt_of_enoughInjectives _
  intro J₁ J₂ hJ₁ hJ₂ F₁ F₂ hj₁ inv₁ lift₁ c₁ hj₂ inv₂ lift₂ c₂
    X0₁ X1₁ f0₁ j0₁ L₁ X0₂ X1₂ f0₂ j0₂ L₂ P₁ P₂ G₁ G₂ B p₁ p₂
    k hk φ hchart
  let sChart : ∀ W : B.1, (p₁.obj W).U ⟶ (p₂.obj W).U := fun W =>
    AlgSpace.ofScheme.preimage
      ((p₁.obj W).chart.inv ≫ W.obj.hom ≫ (p₂.obj W).chart.hom)
  let asScheme₁ : ∀ W : B.1, ∀ l : L₁.obj.obj (op (p₁.obj W)),
      (lift₁.functor.obj (p₁.obj W)).U ⟶ Y := fun W l =>
    AlgSpace.ofScheme.preimage
      ((lift₁.functor.obj (p₁.obj W)).chart.inv ≫ l.val.left)
  let asScheme₂ : ∀ W : B.1, ∀ l : L₂.obj.obj (op (p₂.obj W)),
      (lift₂.functor.obj (p₂.obj W)).U ⟶ Y := fun W l =>
    AlgSpace.ofScheme.preimage
      ((lift₂.functor.obj (p₂.obj W)).chart.inv ≫ l.val.left)
  let fA₁ : ∀ W : B.1, (p₁.obj W).U ⟶ Y := fun W =>
    schemeChartToBase (p₁.obj W)
      (algebraicSpaceStackMap f₁)
  let fA₂ : ∀ W : B.1, (p₂.obj W).U ⟶ Y := fun W =>
    schemeChartToBase (p₂.obj W)
      (algebraicSpaceStackMap f₂)
  obtain ⟨w, rho, hrest, hbase, hRmap, hRnat, hglobal⟩ :=
    exists_chart_localLiftMap q i₁ hi₁ i₂ hi₂ b₁ b₂
      j₁ π₁ π₁' sq₁ pr₁ fl₁ j₂ π₂ π₂' sq₂ pr₂ fl₂ f₁ hf₁ f₂ hf₂
      a a' ha ha' c c' hc hcπ hcπ' hcf
  let Rmap : ∀ W : B.1, L₂.obj.obj (op (p₂.obj W)) → L₁.obj.obj (op (p₁.obj W)) :=
    fun W x => rho.app (op W) x
  have hchart_y : ∀ W : B.1, sChart W ≫ fA₂ W = fA₁ W := by
    intro W
    have h := schemeChartToBase_square_comp_y c W f₂
    rw [hcf] at h
    exact h
  have hchart_t : ∀ W : B.1,
      sChart W ≫
          schemeChartToBase (p₂.obj W)
            (algebraicSpaceStackMap π₂) =
        schemeChartToBase (p₁.obj W)
            (algebraicSpaceStackMap π₁) ≫ a := fun W =>
    schemeChartToBase_square_comp_t c W π₁ π₂ a hcπ
  refine ⟨rho, hRnat, ?_, hglobal⟩
  · intro W D₂ s
    dsimp only
    let A₁ := p₁.obj W
    let A₂ := p₂.obj W
    let D₁ := φ.hom.app (op A₁)
      (((etaleChartAbelianPullbackData X₁ X₂ c).chartUnit F₂).app (op W) D₂)
    let z₂ : G₂.obj.obj (op A₂) :=
      (abelianSheafToGrpSheafObjEquiv F₂ (op A₂)) (Multiplicative.ofAdd D₂)
    let z₁ : G₁.obj.obj (op A₁) :=
      (abelianSheafToGrpSheafObjEquiv F₁ (op A₁)) (Multiplicative.ofAdd D₁)
    let t₂ : L₂.obj.obj (op A₂) :=
      canonicalDerivationTranslate i₂ hi₂ b₂ q j₂ π₂ π₂' sq₂ f₂ hf₂ (op A₂) z₂ s
    let s₁ : L₁.obj.obj (op A₁) := Rmap W s
    let t₁ : L₁.obj.obj (op A₁) :=
      canonicalDerivationTranslate i₁ hi₁ b₁ q j₁ π₁ π₁' sq₁ f₁ hf₁ (op A₁) z₁ s₁
    have hact : w W ≫ asScheme₂ W t₂ = asScheme₁ W t₁ :=
      chartTranslation_twoBases q i₁ hi₁ i₂ hi₂ b₁ b₂ j₁ π₁ π₁' sq₁ j₂ π₂ π₂' sq₂
        f₁ hf₁ f₂ hf₂ a a' ha k hk A₁ A₂ (sChart W) (w W) (hchart_t W)
        (hbase W) (hrest W).symm (hchart_y W) D₂ D₁ s s₁ (hRmap W s).symm
        (hchart W (hchart_y W) (hchart_t W) D₂)
    exact localLift_asScheme_injective (AlgSpace.ofScheme.map q) f0₁ j0₁ hj₁ A₁
      (Rmap W t₂) t₁ ((hRmap W t₂).trans hact)

end HodgeAtoms.Stack
