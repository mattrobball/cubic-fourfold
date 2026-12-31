module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.chartLiftCompatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.lift_change.thickening_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.lift_change.chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.lift_change.lift_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.thickening_etale_lift_object
public import HodgeAtoms.Nodes.def.stack_layer.discrete_hom_composition.homOfStrongTrans_app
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

/-- On the square category of a morphism `c : X₁ ⟶ X₂`, compatible liftings of scheme charts
along the square-zero thickenings `Xᵢ ⊂ Xᵢ'` give natural maps of the lifted charts over `c'`,
which restrict to the given chart maps over `c` and are compatible with the base maps. -/
theorem exists_inverseImageSquareChartTransport
    {R : Type u} [CommRing R] {Y T₁ T₁' T₂ T₂' : Scheme.{u}}
    [IsAffine T₁] [IsAffine T₁'] [IsAffine T₂] [IsAffine T₂']
    (q : Y ⟶ Spec (CommRingCat.of R))
    (i₁ : T₁ ⟶ T₁') (hi₁ : IsSquareZeroThickening i₁)
    (i₂ : T₂ ⟶ T₂') (hi₂ : IsSquareZeroThickening i₂)
    (b₁ : T₁' ⟶ Spec (CommRingCat.of R)) (b₂ : T₂' ⟶ Spec (CommRingCat.of R))
    {X₁ X₁' X₂ X₂' : AlgSpace.{u}}
    (j₁ : X₁ ⟶ X₁') (π₁ : X₁ ⟶ AlgSpace.ofScheme.obj T₁)
    (π₁' : X₁' ⟶ AlgSpace.ofScheme.obj T₁')
    (sq₁ : IsPullback j₁ π₁ π₁' (AlgSpace.ofScheme.map i₁))
    (fl₁ : HoldsViaSome @Flat π₁'.hom)
    (j₂ : X₂ ⟶ X₂') (π₂ : X₂ ⟶ AlgSpace.ofScheme.obj T₂)
    (π₂' : X₂' ⟶ AlgSpace.ofScheme.obj T₂')
    (sq₂ : IsPullback j₂ π₂ π₂' (AlgSpace.ofScheme.map i₂))
    (fl₂ : HoldsViaSome @Flat π₂'.hom)
    (f₁ : X₁ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₁ : f₁ ≫ AlgSpace.ofScheme.map q = π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁))
    (f₂ : X₂ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₂ : f₂ ≫ AlgSpace.ofScheme.map q = π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂))
    (a : T₁ ⟶ T₂) (a' : T₁' ⟶ T₂') (ha : a ≫ i₂ = i₁ ≫ a')
    (ha' : a' ≫ b₂ = b₁)
    (c : X₁ ⟶ X₂) (c' : X₁' ⟶ X₂')
    (hc : j₁ ≫ c' = c ≫ j₂)
    (hcπ : c ≫ π₂ = π₁ ≫ AlgSpace.ofScheme.map a)
    (hcπ' : c' ≫ π₂' = π₁' ≫ AlgSpace.ofScheme.map a') :
    let hj₁ := squareZeroBaseChange_nilpotent i₁ hi₁ j₁ π₁ π₁' sq₁
    let inv₁ := exists_algebraic_space_etale_nilpotent_thickening_lift j₁ hj₁
    let lift₁ := inv₁.choose
    let v'₁ := inv₁.choose_spec.choose_spec.choose
    let c₁ := inv₁.choose_spec.choose_spec.choose_spec.choose
    let hj₂ := squareZeroBaseChange_nilpotent i₂ hi₂ j₂ π₂ π₂' sq₂
    let inv₂ := exists_algebraic_space_etale_nilpotent_thickening_lift j₂ hj₂
    let lift₂ := inv₂.choose
    let v'₂ := inv₂.choose_spec.choose_spec.choose
    let c₂ := inv₂.choose_spec.choose_spec.choose_spec.choose
    let B := inverseImageSquareCategory X₁ X₂ c
    let p₁ := B.2.1
    let p₂ := B.2.2
    ∃ (ω : ∀ W : B.1, (lift₁.functor.obj (p₁.obj W)).object.V ⟶
          (lift₂.functor.obj (p₂.obj W)).object.V)
      (w : ∀ W : B.1, (lift₁.functor.obj (p₁.obj W)).U ⟶
          (lift₂.functor.obj (p₂.obj W)).U),
      (∀ W : B.1,
        AlgSpace.ofScheme.map (w W) =
          (lift₁.functor.obj (p₁.obj W)).chart.inv ≫ ω W ≫
            (lift₂.functor.obj (p₂.obj W)).chart.hom) ∧
      (∀ W : B.1,
        ω W ≫ v'₂.app (lift₂.functor.obj (p₂.obj W)) =
          v'₁.app (lift₁.functor.obj (p₁.obj W)) ≫ c') ∧
      (∀ W : B.1,
        c₁.app (p₁.obj W) ≫ ω W =
          W.obj.hom ≫ c₂.app (p₂.obj W)) ∧
      (∀ {W W' : B.1} (r : W ⟶ W'),
        (lift₁.functor.map (p₁.map r)).hom.φ ≫ ω W' =
          ω W ≫ (lift₂.functor.map (p₂.map r)).hom.φ) ∧
      (∀ W : B.1,
        AlgSpace.ofScheme.map (w W) ≫
            (lift₂.functor.obj (p₂.obj W)).chart.inv ≫
            v'₂.app (lift₂.functor.obj (p₂.obj W)) =
          (lift₁.functor.obj (p₁.obj W)).chart.inv ≫
            v'₁.app (lift₁.functor.obj (p₁.obj W)) ≫ c') ∧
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
      (∀ {W W' : B.1} (r : W ⟶ W'),
        AlgSpace.ofScheme.preimage
            ((lift₁.functor.obj (p₁.obj W)).chart.inv ≫
              (lift₁.functor.map (p₁.map r)).hom.φ ≫
              (lift₁.functor.obj (p₁.obj W')).chart.hom) ≫ w W' =
          w W ≫ AlgSpace.ofScheme.preimage
              ((lift₂.functor.obj (p₂.obj W)).chart.inv ≫
                (lift₂.functor.map (p₂.map r)).hom.φ ≫
                (lift₂.functor.obj (p₂.obj W')).chart.hom)) := by
  intro hj₁ inv₁ lift₁ v'₁ c₁ hj₂ inv₂ lift₂ v'₂ c₂ B p₁ p₂
  let U₁ : (Charts X₁) ⥤ AlgSpace.{u} :=
    { obj := fun A => A.object.V
      map := fun f => EtaleSiteHom.φ f.hom
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let U₂ : (Charts X₂) ⥤ AlgSpace.{u} :=
    { obj := fun A => A.object.V
      map := fun f => EtaleSiteHom.φ f.hom
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let U₁' : (Charts X₁') ⥤ AlgSpace.{u} :=
    { obj := fun A => A.object.V
      map := fun f => EtaleSiteHom.φ f.hom
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let U₂' : (Charts X₂') ⥤ AlgSpace.{u} :=
    { obj := fun A => A.object.V
      map := fun f => EtaleSiteHom.φ f.hom
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let P₀ : B.1 ⥤ AlgSpace.{u} := p₁ ⋙ U₁
  let P : B.1 ⥤ AlgSpace.{u} := (p₁ ⋙ lift₁.functor) ⋙ U₁'
  let Q : B.1 ⥤ AlgSpace.{u} := (p₂ ⋙ lift₂.functor) ⋙ U₂'
  let ctr : P₀ ⟶ P :=
    { app := fun W => c₁.app (p₁.obj W)
      naturality := fun W W' r => c₁.naturality (p₁.map r) }
  let dtr : P₀ ⟶ Q :=
    { app := fun W => W.obj.hom ≫ c₂.app (p₂.obj W)
      naturality := fun W W' r => by
        have hr : P₀.map r ≫ W'.obj.hom =
            W.obj.hom ≫ U₂.map (p₂.map r) := r.hom.w
        have hnat : U₂.map (p₂.map r) ≫ c₂.app (p₂.obj W') =
            c₂.app (p₂.obj W) ≫ U₂'.map (lift₂.functor.map (p₂.map r)) :=
          c₂.naturality (p₂.map r)
        have hfinal : W.obj.hom ≫
              (c₂.app (p₂.obj W) ≫ U₂'.map (lift₂.functor.map (p₂.map r))) =
            (W.obj.hom ≫ c₂.app (p₂.obj W)) ≫ Q.map r := by
          have hQ : Q.map r = U₂'.map (lift₂.functor.map (p₂.map r)) := rfl
          rw [hQ]
          exact (Category.assoc (W.obj.hom) (c₂.app (p₂.obj W))
            (U₂'.map (lift₂.functor.map (p₂.map r)))).symm
        exact ((Category.assoc (P₀.map r) W'.obj.hom
            (c₂.app (p₂.obj W'))).symm).trans
          ((congrArg (fun m => m ≫ c₂.app (p₂.obj W')) hr).trans
            ((Category.assoc (W.obj.hom) (U₂.map (p₂.map r))
                (c₂.app (p₂.obj W'))).trans
              ((congrArg (fun m => W.obj.hom ≫ m) hnat).trans hfinal))) }
  have hv₂app : ∀ W : B.1,
      v'₂.app (lift₂.functor.obj (p₂.obj W)) =
        (⟨homOfStrongTrans (lift₂.functor.obj (p₂.obj W)).object.v⟩ :
          (lift₂.functor.obj (p₂.obj W)).object.V ⟶ X₂') := fun W =>
    ObjectProperty.hom_ext _ (inv₂.choose_spec.choose_spec.choose_spec.choose_spec.2.1 _)
  have hv₁app : ∀ W : B.1,
      v'₁.app (lift₁.functor.obj (p₁.obj W)) =
        (⟨homOfStrongTrans (lift₁.functor.obj (p₁.obj W)).object.v⟩ :
          (lift₁.functor.obj (p₁.obj W)).object.V ⟶ X₁') := fun W =>
    ObjectProperty.hom_ext _ (inv₁.choose_spec.choose_spec.choose_spec.choose_spec.2.1 _)
  let vtr : ∀ W : B.1, Q.obj W ⟶ X₂' := fun W =>
    v'₂.app (lift₂.functor.obj (p₂.obj W))
  have hvtr_et : ∀ W : B.1, IsEtaleSpaceHom (vtr W) := by
    intro W
    dsimp only [vtr, Q, p₂]
    rw [hv₂app W]
    exact HodgeAtoms.thickeningEtaleSpaceHom_v (lift₂.functor.obj (B.2.2.obj W)).object
  have hvtr_nat : ∀ {W W' : B.1} (r : W ⟶ W'),
      Q.map r ≫ vtr W' = vtr W := by
    intro W W' r
    change U₂'.map (lift₂.functor.map (p₂.map r)) ≫
        v'₂.app (lift₂.functor.obj (p₂.obj W')) =
      v'₂.app (lift₂.functor.obj (p₂.obj W))
    exact v'₂.naturality (lift₂.functor.map (p₂.map r))
  let xtr : ∀ W : B.1, P.obj W ⟶ X₂' := fun W =>
    v'₁.app (lift₁.functor.obj (p₁.obj W)) ≫ c'
  have hxtr_nat : ∀ {W W' : B.1} (r : W ⟶ W'),
      P.map r ≫ xtr W' = xtr W := by
    intro W W' r
    change U₁'.map (lift₁.functor.map (p₁.map r)) ≫
        (v'₁.app (lift₁.functor.obj (p₁.obj W')) ≫ c') =
      v'₁.app (lift₁.functor.obj (p₁.obj W)) ≫ c'
    rw [← Category.assoc, v'₁.naturality (lift₁.functor.map (p₁.map r)),
      Functor.const_obj_map]
    exact congrArg (fun m => m ≫ c')
      (Category.comp_id (v'₁.app (lift₁.functor.obj (p₁.obj W))))
  have hWsq : ∀ W : B.1,
      W.obj.hom ≫ (⟨homOfStrongTrans (p₂.obj W).object.v⟩ :
          (p₂.obj W).object.V ⟶ X₂) =
        (⟨homOfStrongTrans (p₁.obj W).object.v⟩ :
          (p₁.obj W).object.V ⟶ X₁) ≫ c := by
    intro W
    apply ObjectProperty.hom_ext _
    ext T x
    change (ConcreteCategory.hom ((homOfStrongTrans (p₂.obj W).object.v).app T))
        ((ConcreteCategory.hom (W.obj.hom.hom.app T)) x) =
      (ConcreteCategory.hom (c.hom.app T))
        ((ConcreteCategory.hom ((homOfStrongTrans (p₁.obj W).object.v).app T)) x)
    dsimp only [HodgeAtoms.Stack.homOfStrongTrans]
    exact W.property T x
  have hsrc₁ : ∀ W : B.1,
      (inv₁.choose_spec.choose).app (p₁.obj W) =
        (⟨homOfStrongTrans (p₁.obj W).object.v⟩ :
          (p₁.obj W).object.V ⟶ X₁) := fun W =>
    ObjectProperty.hom_ext _ (inv₁.choose_spec.choose_spec.choose_spec.choose_spec.1 (p₁.obj W))
  have hsrc₂ : ∀ W : B.1,
      (inv₂.choose_spec.choose).app (p₂.obj W) =
        (⟨homOfStrongTrans (p₂.obj W).object.v⟩ :
          (p₂.obj W).object.V ⟶ X₂) := fun W =>
    ObjectProperty.hom_ext _ (inv₂.choose_spec.choose_spec.choose_spec.choose_spec.1 (p₂.obj W))
  have hsq₁ : ∀ W : B.1,
      c₁.app (p₁.obj W) ≫ v'₁.app (lift₁.functor.obj (p₁.obj W)) =
        (⟨homOfStrongTrans (p₁.obj W).object.v⟩ :
          (p₁.obj W).object.V ⟶ X₁) ≫ j₁ := by
    intro W
    have h := (inv₁.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
      (p₁.obj W)).w
    rw [hsrc₁ W] at h
    exact h
  have hsq₂ : ∀ W : B.1,
      c₂.app (p₂.obj W) ≫ v'₂.app (lift₂.functor.obj (p₂.obj W)) =
        (⟨homOfStrongTrans (p₂.obj W).object.v⟩ :
          (p₂.obj W).object.V ⟶ X₂) ≫ j₂ := by
    intro W
    have h := (inv₂.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
      (p₂.obj W)).w
    rw [hsrc₂ W] at h
    exact h
  have h : ∀ W : B.1, dtr.app W ≫ vtr W = ctr.app W ≫ xtr W := by
    intro W
    dsimp only [dtr, ctr, xtr, vtr]
    let p2 : (p₂.obj W).object.V ⟶ X₂ :=
      (⟨homOfStrongTrans (p₂.obj W).object.v⟩ :
        (p₂.obj W).object.V ⟶ X₂)
    let p1 : (p₁.obj W).object.V ⟶ X₁ :=
      (⟨homOfStrongTrans (p₁.obj W).object.v⟩ :
        (p₁.obj W).object.V ⟶ X₁)
    have h1 := Category.assoc (W.obj.hom) (c₂.app (p₂.obj W))
      (v'₂.app (lift₂.functor.obj (p₂.obj W)))
    have h2 : c₂.app (p₂.obj W) ≫
        v'₂.app (lift₂.functor.obj (p₂.obj W)) = p2 ≫ j₂ := by
      simpa only [p2] using hsq₂ W
    have h3 := Category.assoc (W.obj.hom) p2 j₂
    have h4 : W.obj.hom ≫ p2 = p1 ≫ c := by
      simpa only [p1, p2] using hWsq W
    have h5 := Category.assoc p1 c j₂
    have h6 := congrArg (fun m => p1 ≫ m) hc.symm
    have h7 := Category.assoc p1 j₁ c'
    have h8 : p1 ≫ j₁ = c₁.app (p₁.obj W) ≫
        v'₁.app (lift₁.functor.obj (p₁.obj W)) := by
      simpa only [p1] using (hsq₁ W).symm
    have h9 := Category.assoc (c₁.app (p₁.obj W))
      (v'₁.app (lift₁.functor.obj (p₁.obj W))) c'
    exact h1.trans
      ((congrArg (fun m => W.obj.hom ≫ m) h2).trans
        (h3.symm.trans
          ((congrArg (fun m => m ≫ j₂) h4).trans
            (h5.trans
              (h6.trans
                (h7.symm.trans
                  ((congrArg (fun m => m ≫ c') h8).trans h9)))))))
  have hthick : ∀ W : B.1,
      IsSquareZeroThickening
        (AlgSpace.ofScheme.preimage
          ((p₁.obj W).chart.inv ≫ c₁.app (p₁.obj W) ≫
            (lift₁.functor.obj (p₁.obj W)).chart.hom)) := by
    intro W
    have hc := localLift_chartCompatibility i₁ hi₁ b₁ q j₁ π₁ π₁' sq₁ f₁ hf₁ (p₁.obj W)
    exact hc.2.1
  obtain ⟨ω, hω₁, hω₂, hω₃⟩ :=
    exists_natural_map_of_thickening P₀ P Q ctr dtr vtr hvtr_et hvtr_nat xtr hxtr_nat
      h (fun W => (p₁.obj W).U) (fun W => (lift₁.functor.obj (p₁.obj W)).U)
      (fun W => (p₁.obj W).chart)
      (fun W => (lift₁.functor.obj (p₁.obj W)).chart)
      (fun W => AlgSpace.ofScheme.preimage
        ((p₁.obj W).chart.inv ≫ c₁.app (p₁.obj W) ≫
          (lift₁.functor.obj (p₁.obj W)).chart.hom))
      (fun W => Functor.map_preimage _ _) hthick
  let w : ∀ W : B.1, (lift₁.functor.obj (p₁.obj W)).U ⟶
      (lift₂.functor.obj (p₂.obj W)).U := fun W =>
    AlgSpace.ofScheme.preimage
      ((lift₁.functor.obj (p₁.obj W)).chart.inv ≫ ω W ≫
        (lift₂.functor.obj (p₂.obj W)).chart.hom)
  have hwmap : ∀ W : B.1,
      AlgSpace.ofScheme.map (w W) =
        (lift₁.functor.obj (p₁.obj W)).chart.inv ≫ ω W ≫
          (lift₂.functor.obj (p₂.obj W)).chart.hom := fun W =>
    Functor.map_preimage _ _
  have hover : ∀ W : B.1,
      AlgSpace.ofScheme.map (w W) ≫
          (lift₂.functor.obj (p₂.obj W)).chart.inv ≫
          v'₂.app (lift₂.functor.obj (p₂.obj W)) =
        (lift₁.functor.obj (p₁.obj W)).chart.inv ≫
          v'₁.app (lift₁.functor.obj (p₁.obj W)) ≫ c' := by
    intro W
    rw [hwmap W]
    simp only [Category.assoc]
    rw [← Category.assoc ((lift₂.functor.obj (p₂.obj W)).chart.hom)
      ((lift₂.functor.obj (p₂.obj W)).chart.inv)]
    rw [(lift₂.functor.obj (p₂.obj W)).chart.hom_inv_id]
    rw [Category.id_comp]
    exact congrArg (fun m => (lift₁.functor.obj (p₁.obj W)).chart.inv ≫ m) (hω₁ W)
  have hrest : ∀ W : B.1,
      AlgSpace.ofScheme.preimage
          ((p₁.obj W).chart.inv ≫ c₁.app (p₁.obj W) ≫
            (lift₁.functor.obj (p₁.obj W)).chart.hom) ≫ w W =
        AlgSpace.ofScheme.preimage
            ((p₁.obj W).chart.inv ≫ W.obj.hom ≫ (p₂.obj W).chart.hom) ≫
          AlgSpace.ofScheme.preimage
            ((p₂.obj W).chart.inv ≫ c₂.app (p₂.obj W) ≫
              (lift₂.functor.obj (p₂.obj W)).chart.hom) := by
    intro W
    apply AlgSpace.ofScheme.map_injective
    rw [Functor.map_comp, Functor.map_comp]
    rw [hwmap W, Functor.map_preimage, Functor.map_preimage, Functor.map_preimage]
    let f := (p₁.obj W).chart.inv
    let g := c₁.app (p₁.obj W)
    let h := (lift₁.functor.obj (p₁.obj W)).chart.hom
    let u := (lift₁.functor.obj (p₁.obj W)).chart.inv
    let o := ω W
    let k := (lift₂.functor.obj (p₂.obj W)).chart.hom
    let fW := W.obj.hom
    let c2 := (p₂.obj W).chart.hom
    let c2i := (p₂.obj W).chart.inv
    let j := c₂.app (p₂.obj W)
    have hL1 := Category.assoc f (g ≫ h) (u ≫ o ≫ k)
    have hL2 := congrArg (fun x => f ≫ x)
      (Category.assoc g h (u ≫ o ≫ k))
    have hL3 := congrArg (fun x => f ≫ (g ≫ x))
      (Iso.hom_inv_id_assoc (lift₁.functor.obj (p₁.obj W)).chart (o ≫ k))
    have hL4 := congrArg (fun x => f ≫ x) (Category.assoc g o k).symm
    have hR1 := Category.assoc f (fW ≫ c2) (c2i ≫ j ≫ k)
    have hR2 := congrArg (fun x => f ≫ x)
      (Category.assoc fW c2 (c2i ≫ j ≫ k))
    have hR3 := congrArg (fun x => f ≫ (fW ≫ x))
      (Iso.hom_inv_id_assoc (p₂.obj W).chart (j ≫ k))
    have hR4 := congrArg (fun x => f ≫ x) (Category.assoc fW j k).symm
    have hω := congrArg (fun m => f ≫ (m ≫ k)) (hω₂ W)
    exact hL1.trans (hL2.trans (hL3.trans (hL4.trans
      (hω.trans (hR4.symm.trans (hR3.symm.trans (hR2.symm.trans hR1.symm)))))))
  have hbase : ∀ W : B.1,
      w W ≫ schemeChartToBase (lift₂.functor.obj (p₂.obj W))
          (HodgeAtoms.Stack.ofPresheafHom π₂'.hom) =
        schemeChartToBase (lift₁.functor.obj (p₁.obj W))
            (HodgeAtoms.Stack.ofPresheafHom π₁'.hom) ≫ a' := by
    intro W
    refine schemeChartToBase_square (lift₂.functor.obj (p₂.obj W))
      (lift₁.functor.obj (p₁.obj W)) c' π₂' π₁' a' hcπ' (w W) ?_
    rw [← hv₂app W, ← hv₁app W]
    exact hover W
  have hnatScheme : ∀ {W W' : B.1} (r : W ⟶ W'),
      AlgSpace.ofScheme.preimage
          ((lift₁.functor.obj (p₁.obj W)).chart.inv ≫
            (lift₁.functor.map (p₁.map r)).hom.φ ≫
            (lift₁.functor.obj (p₁.obj W')).chart.hom) ≫ w W' =
        w W ≫ AlgSpace.ofScheme.preimage
            ((lift₂.functor.obj (p₂.obj W)).chart.inv ≫
              (lift₂.functor.map (p₂.map r)).hom.φ ≫
              (lift₂.functor.obj (p₂.obj W')).chart.hom) := by
    intro W W' r
    apply AlgSpace.ofScheme.map_injective
    rw [Functor.map_comp, Functor.map_comp]
    rw [hwmap W', hwmap W, Functor.map_preimage, Functor.map_preimage]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have hω := hω₃ r
    change (lift₁.functor.map (p₁.map r)).hom.φ ≫ ω W' =
      ω W ≫ (lift₂.functor.map (p₂.map r)).hom.φ at hω
    exact congrArg (fun m => (lift₁.functor.obj (p₁.obj W)).chart.inv ≫ m ≫
      (lift₂.functor.obj (p₂.obj W')).chart.hom) hω
  refine ⟨ω, w, hwmap, hω₁, hω₂, hω₃, hover, hrest, hbase, hnatScheme⟩

end HodgeAtoms.Stack
