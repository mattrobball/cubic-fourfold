module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

section

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]


variable {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
  (φ : A ⟶ B) (φ' : A' ⟶ B') (g : Sheaf.RingedToposMorphism B B')
  (a : (Sheaf.ringedInverseImage g.geometric).obj A ⟶ A')

set_option quotPrecheck false

local notation "aug(" B "," P ")" =>
  (PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).obj
    (PresheafCotangent.augmentedModule P)

/-- The generator construction of ringedToposCotangentDegreeMap_exists
applies to arbitrary augmented algebras. It needs only the section map,
its two restriction laws, and the augmentation and coefficient equations. -/
theorem bigJFixed_augmented_degree
    (P : Over (Under.mk φ.hom)) (P' : Over (Under.mk φ'.hom)) :
    let Y (V : C) : Sheaf J (Type w) := (presheafToSheaf J (Type w)).obj (yoneda.obj V)
    ∀ (stageMap : ∀ {V : C} {U : D}, (g.geometric.L.obj (Y V)).obj.obj (op U) →
      P.left.right.obj (op V) →+* P'.left.right.obj (op U))
    (_h_stageMap_nat : ∀ {V : C} {U U' : D} (v : U' ⟶ U)
      (p : (g.geometric.L.obj (Y V)).obj.obj (op U)) (x : P.left.right.obj (op V)),
      stageMap ((g.geometric.L.obj (Y V)).obj.map v.op p) x =
        P'.left.right.map v.op (stageMap p x))
    (_h_stageMap_map : ∀ {V V' : C} (u : V' ⟶ V) {U : D}
      (p' : (g.geometric.L.obj (Y V')).obj.obj (op U)) (x : P.left.right.obj (op V)),
      stageMap p' (P.left.right.map u.op x) =
        stageMap ((g.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map u))).hom.app (op U) p') x)
    (_h_stageMap_aug : ∀ {V : C} {U : D}
      (p : (g.geometric.L.obj (Y V)).obj.obj (op U)) (x : P.left.right.obj (op V)),
      P'.hom.right.app (op U) (stageMap p x) =
        cotangentPulledBackRingSections g.geometric g.structureMap p (P.hom.right.app (op V) x))
    (_h_stageMap_alg : ∀ {V : C} {U : D}
      (p : (g.geometric.L.obj (Y V)).obj.obj (op U)) (r : A.obj.obj (op V)),
      stageMap p (P.left.hom.app (op V) r) =
        P'.left.hom.app (op U) (cotangentPulledBackRingSections g.geometric a p r)),
    ∃ k : aug(B,P) ⟶ (Sheaf.moduleDirectImage g).obj aug(B',P'),
      ∀ (V : C) (U : D)
        (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
        (x : P.left.right.obj (op V)),
        let F := SheafOfModules.toSheaf (ringCatSheaf B') ⋙
          sheafCompose K (forget AddCommGrpCat.{w})
        let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).unit
        let η' := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B').obj)).unit
        evaluateDirectImageSection (F := F.obj aug(B',P')) g.geometric p
          (k.val.app (op V) ((η.app (PresheafCotangent.augmentedModule P)).app (op V)
            (PresheafCotangent.generator P (op V) x))) =
          (η'.app (PresheafCotangent.augmentedModule P')).app (op U)
            (PresheafCotangent.generator P' (op U) (stageMap p x)) := by
  intro Y stageMap h_stageMap_nat h_stageMap_map h_stageMap_aug h_stageMap_alg
  let M' := aug(B',P')
  let F := SheafOfModules.toSheaf (ringCatSheaf B') ⋙
    sheafCompose K (forget AddCommGrpCat.{w})
  let F' : Sheaf K (Type w) := F.obj M'
  let GM' := (Sheaf.moduleDirectImage g).obj M'
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).unit
  let η' := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B').obj)).unit
  let evF {V : C} {U : D} (p : (g.geometric.L.obj (Y V)).obj.obj (op U))
      (s : GM'.val.obj (op V)) : M'.val.obj (op U) :=
    evaluateDirectImageSection (F := F') g.geometric p s
  let toHom {V : C} {X' : Sheaf K (Type w)} (s : (g.geometric.R.obj X').obj.obj (op V)) :
      g.geometric.L.obj (Y V) ⟶ X' :=
    (g.geometric.adj.homEquiv _ _).symm
      (((sheafificationAdjunction J (Type w)).homEquiv _ _).symm (yonedaEquiv.symm s))
  let ofHom {V : C} {X' : Sheaf K (Type w)} (h : g.geometric.L.obj (Y V) ⟶ X') :
      (g.geometric.R.obj X').obj.obj (op V) :=
    yonedaEquiv (((sheafificationAdjunction J (Type w)).homEquiv _ _)
      ((g.geometric.adj.homEquiv _ _) h))
  have h_eval_ofHom : ∀ {V : C} {U : D} {X' : Sheaf K (Type w)}
      (h : g.geometric.L.obj (Y V) ⟶ X') (p : (g.geometric.L.obj (Y V)).obj.obj (op U)),
      evaluateDirectImageSection (F := X') g.geometric p (ofHom h) = h.hom.app (op U) p := by
    intro V U X' h p
    simp [evaluateDirectImageSection, ofHom]
  have h_ext : ∀ {V : C} {X' : Sheaf K (Type w)}
      {s₁ s₂ : (g.geometric.R.obj X').obj.obj (op V)},
      (∀ (U : D) (p : (g.geometric.L.obj (Y V)).obj.obj (op U)),
        evaluateDirectImageSection (F := X') g.geometric p s₁ =
          evaluateDirectImageSection (F := X') g.geometric p s₂) →
      s₁ = s₂ := by
    intro V X' s₁ s₂ h
    apply yonedaEquiv.symm.injective
    apply ((sheafificationAdjunction J (Type w)).homEquiv _ _).symm.injective
    apply (g.geometric.adj.homEquiv _ _).symm.injective
    apply InducedCategory.hom_ext
    apply NatTrans.ext
    funext U
    induction U with | op U =>
    ext p
    exact h U p
  let : MonoidalCategory (Sheaf J (Type w)) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let : MonoidalCategory (Sheaf K (Type w)) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : Limits.PreservesLimitsOfSize.{0, 0} g.geometric.R :=
    g.geometric.adj.rightAdjoint_preservesLimits
  let : Limits.PreservesFiniteProducts g.geometric.R := inferInstance
  let : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
  have h_eval_bin : ∀ {X₁ X₂ X₃ : Sheaf K (Type w)} {V : C} {U : D}
      (p : (g.geometric.L.obj (Y V)).obj.obj (op U))
      (m : MonoidalCategory.tensorObj X₁ X₂ ⟶ X₃)
      (a₁ : (g.geometric.R.obj X₁).obj.obj (op V))
      (a₂ : (g.geometric.R.obj X₂).obj.obj (op V)),
      evaluateDirectImageSection (F := X₃) g.geometric p
        ((Functor.LaxMonoidal.μ g.geometric.R X₁ X₂ ≫ g.geometric.R.map m).hom.app (op V) (a₁, a₂)) =
        m.hom.app (op U)
          (evaluateDirectImageSection (F := X₁) g.geometric p a₁,
           evaluateDirectImageSection (F := X₂) g.geometric p a₂) := by
    intro X₁ X₂ X₃ V U p m a₁ a₂
    let lv : ∀ {X : Sheaf J (Type w)}, X.obj.obj (op V) → (Y V ⟶ X) := fun z =>
      ((sheafificationAdjunction J (Type w)).homEquiv _ _).symm (yonedaEquiv.symm z)
    have N : ∀ {X X' : Sheaf J (Type w)} (f : X ⟶ X') (z : X.obj.obj (op V)),
        lv (f.hom.app (op V) z) = lv z ≫ f := by
      intro X X' f z
      simp only [lv]
      rw [← yonedaEquiv_symm_naturality_right]
      exact (sheafificationAdjunction J _).homEquiv_naturality_right_symm _ _
    have NP : ∀ {X X' : Sheaf J (Type w)} (b₁ : X.obj.obj (op V)) (b₂ : X'.obj.obj (op V)),
        lv (X := MonoidalCategory.tensorObj X X')
          ((b₁, b₂) : X.obj.obj (op V) × X'.obj.obj (op V)) =
          CartesianMonoidalCategory.lift (lv b₁) (lv b₂) := by
      intro X X' b₁ b₂
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.lift_fst]; exact (N (CartesianMonoidalCategory.fst X X') _).symm
      · rw [CartesianMonoidalCategory.lift_snd]; exact (N (CartesianMonoidalCategory.snd X X') _).symm
    let ev : ∀ {X' : Sheaf K (Type w)}, (Y V ⟶ g.geometric.R.obj X') → (g.geometric.L.obj (Y V) ⟶ X') :=
      fun f => (g.geometric.adj.homEquiv _ _).symm f
    have E2 : ∀ (f1 : Y V ⟶ g.geometric.R.obj X₁) (f2 : Y V ⟶ g.geometric.R.obj X₂),
        ev (CartesianMonoidalCategory.lift f1 f2 ≫ Functor.LaxMonoidal.μ g.geometric.R X₁ X₂ ≫
            g.geometric.R.map m) =
          CartesianMonoidalCategory.lift (ev f1) (ev f2) ≫ m := by
      intro f1 f2
      simp only [ev]
      rw [← Category.assoc, Adjunction.homEquiv_naturality_right_symm]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.lift_fst, Adjunction.homEquiv_counit,
          Adjunction.homEquiv_counit, Category.assoc]
        erw [← g.geometric.adj.counit_naturality (CartesianMonoidalCategory.fst X₁ X₂)]
        rw [← Category.assoc, ← Functor.map_comp, Category.assoc]
        erw [Functor.Monoidal.μ_fst]
        rw [CartesianMonoidalCategory.lift_fst]
      · rw [CartesianMonoidalCategory.lift_snd, Adjunction.homEquiv_counit,
          Adjunction.homEquiv_counit, Category.assoc]
        erw [← g.geometric.adj.counit_naturality (CartesianMonoidalCategory.snd X₁ X₂)]
        rw [← Category.assoc, ← Functor.map_comp, Category.assoc]
        erw [Functor.Monoidal.μ_snd]
        rw [CartesianMonoidalCategory.lift_snd]
    change (ev (lv _)).hom.app (op U) p = _
    erw [N (Functor.LaxMonoidal.μ g.geometric.R X₁ X₂ ≫ g.geometric.R.map m) ((a₁, a₂) : _ × _), NP, E2]
    rfl
  have h_eval_add : ∀ {V : C} {U : D}
      (p : (g.geometric.L.obj (Y V)).obj.obj (op U))
      (x y : GM'.val.obj (op V)),
      evF p (x + y) = evF p x + evF p y := by
    intro V U p x y
    let : AddGrpObj F' := Sheaf.moduleSheafAdditiveObject B' M'
    exact h_eval_bin p (AddMonObj.add (X := F')) x y
  have h_eval_smul : ∀ {V : C} {U : D}
      (p : (g.geometric.L.obj (Y V)).obj.obj (op U))
      (r : B.obj.obj (op V)) (x : GM'.val.obj (op V)),
      evF p (r • x) =
        (cotangentPulledBackRingSections g.geometric g.structureMap p r) • evF p x := by
    intro V U p r x
    let SR := (sheafCompose K (forget CommRingCat.{w})).obj B'
    let t_g : B ⟶ (Sheaf.ringedDirectImage g.geometric).obj B' :=
      (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv B B' g.structureMap
    have hsmul : (r • x : GM'.val.obj (op V)) =
        (Functor.LaxMonoidal.μ g.geometric.R SR F' ≫
          g.geometric.R.map (Sheaf.moduleSheafScalarAction B' M')).hom.app (op V)
          (t_g.hom.app (op V) r, x) := by
      let aR := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map t_g
      let fR := RingCat.Hom.hom (aR.hom.app (op V))
      let x0 : (ModuleCat.restrictScalars fR).obj
          ((Sheaf.moduleDirectImageOverDirectImageRing g M').val.obj (op V)) := x
      erw [ModuleCat.restrictScalars.smul_def fR r x0]
      rfl
    have hr := (cotangentPulledBackRingSections_exists g.geometric g.structureMap p).choose_spec r
    change cotangentPulledBackRingSections g.geometric g.structureMap p r =
      evaluateDirectImageSection (F := SR) g.geometric p (t_g.hom.app (op V) r) at hr
    rw [hr]
    change evaluateDirectImageSection (F := F') g.geometric p (r • x) = _
    rw [hsmul]
    exact h_eval_bin p (Sheaf.moduleSheafScalarAction B' M') (t_g.hom.app (op V) r) x
  have h_eval_map : ∀ {V V' : C} (u : V' ⟶ V) {U : D} {X' : Sheaf K (Type w)}
      (p' : (g.geometric.L.obj (Y V')).obj.obj (op U))
      (s : (g.geometric.R.obj X').obj.obj (op V)),
      evaluateDirectImageSection (F := X') g.geometric p' ((g.geometric.R.obj X').obj.map u.op s) =
        evaluateDirectImageSection (F := X') g.geometric
          ((g.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map u))).hom.app (op U) p') s := by
    intro V V' u U X' p' s
    unfold evaluateDirectImageSection
    have h1 : yonedaEquiv.symm ((g.geometric.R.obj X').obj.map u.op s) =
        yoneda.map u ≫ yonedaEquiv.symm s := by
      exact (yonedaEquiv_symm_naturality_left u _ s).symm
    rw [h1, (sheafificationAdjunction J (Type w)).homEquiv_naturality_left_symm,
      g.geometric.adj.homEquiv_naturality_left_symm]
    rfl
  let ψ (V : C) (x : P.left.right.obj (op V)) : g.geometric.L.obj (Y V) ⟶ F' :=
    { hom :=
        { app := fun U => ↾(fun p =>
            (η'.app (PresheafCotangent.augmentedModule P')).app U
              (PresheafCotangent.generator P' U (stageMap p x)))
          naturality := fun U U' v => by
            induction U with | op U =>
            induction U' with | op U' =>
            ext p
            change (η'.app (PresheafCotangent.augmentedModule P')).app (op U')
                (PresheafCotangent.generator P' (op U') (stageMap ((g.geometric.L.obj (Y V)).obj.map v p) x)) =
              M'.val.map v ((η'.app (PresheafCotangent.augmentedModule P')).app (op U)
                (PresheafCotangent.generator P' (op U) (stageMap p x)))
            rw [show v = v.unop.op from rfl, h_stageMap_nat v.unop p x,
              PresheafCotangent.generator_map]
            exact PresheafOfModules.naturality_apply
              (η'.app (PresheafCotangent.augmentedModule P')) v.unop.op _ } }
  let D : PresheafOfModulesOfCommRing.Derivation'
      ((PresheafOfModules.pushforward.{w} (F := 𝟭 C)
        (R := B.obj ⋙ forget₂ CommRingCat RingCat.{w})
        (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat.{w}))).obj GM'.val)
      P.left.hom :=
    { d := fun {V} => AddMonoidHom.mk' (fun x => ofHom (ψ V.unop x)) (by
        intro x y
        induction V with | op V =>
        apply h_ext
        intro U p
        let s₁ : GM'.val.obj (op V) := ofHom (ψ V x)
        let s₂ : GM'.val.obj (op V) := ofHom (ψ V y)
        change evF p (ofHom (ψ V (x + y))) = evF p (s₁ + s₂)
        rw [h_eval_add]
        have hx : evF p s₁ = (ψ V x).hom.app (op U) p := h_eval_ofHom (ψ V x) p
        have hy : evF p s₂ = (ψ V y).hom.app (op U) p := h_eval_ofHom (ψ V y) p
        have hxy : evF p (ofHom (ψ V (x + y))) = (ψ V (x + y)).hom.app (op U) p :=
          h_eval_ofHom (ψ V (x + y)) p
        rw [hxy, hx, hy]
        change (η'.app (PresheafCotangent.augmentedModule P')).app (op U)
            (PresheafCotangent.generator P' (op U) (stageMap p (x + y))) = _
        rw [map_add]
        have hgen : PresheafCotangent.generator P' (op U) (stageMap p x + stageMap p y) =
            PresheafCotangent.generator P' (op U) (stageMap p x) +
            PresheafCotangent.generator P' (op U) (stageMap p y) := by
          unfold PresheafCotangent.generator
          rw [map_add, map_add]
          rfl
        rw [hgen, map_add]
        rfl)
      d_mul := fun {V} x y => by
        induction V with | op V =>
        apply h_ext
        intro U p
        let sx : GM'.val.obj (op V) := ofHom (ψ V x)
        let sy : GM'.val.obj (op V) := ofHom (ψ V y)
        change evF p (ofHom (ψ V (x * y))) =
          evF p ((P.hom.right.app (op V) x) • sy + (P.hom.right.app (op V) y) • sx)
        rw [h_eval_add, h_eval_smul, h_eval_smul]
        have hxy : evF p (ofHom (ψ V (x * y))) = (ψ V (x * y)).hom.app (op U) p :=
          h_eval_ofHom (ψ V (x * y)) p
        have hx' : evF p sx = (ψ V x).hom.app (op U) p := h_eval_ofHom (ψ V x) p
        have hy' : evF p sy = (ψ V y).hom.app (op U) p := h_eval_ofHom (ψ V y) p
        rw [hxy, hx', hy']
        change (η'.app (PresheafCotangent.augmentedModule P')).app (op U)
            (PresheafCotangent.generator P' (op U) (stageMap p (x * y))) = _
        rw [map_mul]
        have hgen : PresheafCotangent.generator P' (op U) (stageMap p x * stageMap p y) =
            (P'.hom.right.app (op U) (stageMap p x)) • PresheafCotangent.generator P' (op U) (stageMap p y) +
            (P'.hom.right.app (op U) (stageMap p y)) • PresheafCotangent.generator P' (op U) (stageMap p x) := by
          unfold PresheafCotangent.generator
          rw [PresheafOfModulesOfCommRing.Derivation.d_mul, map_add, map_smul, map_smul]
          rfl
        rw [hgen, map_add, map_smul, map_smul, h_stageMap_aug p x, h_stageMap_aug p y]
        rfl
      d_app := fun {V} r => by
        induction V with | op V =>
        apply h_ext
        intro U p
        let p₀ : (g.geometric.L.obj (Y V)).obj.obj (op U) := p
        change evF p₀ (ofHom (ψ V (P.left.hom.app (op V) r))) = evF p₀ (0 : GM'.val.obj (op V))
        have hzero : evF p₀ (0 : GM'.val.obj (op V)) = 0 := by
          have h0 := h_eval_add p₀ (0 : GM'.val.obj (op V)) (0 : GM'.val.obj (op V))
          rw [add_zero] at h0
          have h1 := congrArg (· - evF p₀ (0 : GM'.val.obj (op V))) h0
          simpa using h1.symm
        rw [hzero]
        have hval : evF p₀ (ofHom (ψ V (P.left.hom.app (op V) r))) =
            (ψ V (P.left.hom.app (op V) r)).hom.app (op U) p₀ :=
          h_eval_ofHom (ψ V (P.left.hom.app (op V) r)) p₀
        rw [hval]
        change (η'.app (PresheafCotangent.augmentedModule P')).app (op U)
            (PresheafCotangent.generator P' (op U) (stageMap p₀ (P.left.hom.app (op V) r))) = 0
        rw [h_stageMap_alg p₀ r]
        have hgen : PresheafCotangent.generator P' (op U)
            (P'.left.hom.app (op U) (cotangentPulledBackRingSections g.geometric a p₀ r)) = 0 := by
          unfold PresheafCotangent.generator
          rw [PresheafOfModulesOfCommRing.Derivation'.d_app, map_zero]
          rfl
        rw [hgen, map_zero]
      d_map := fun {V V'} u x => by
        induction V with | op V =>
        induction V' with | op V' =>
        apply h_ext
        intro U p'
        let p₀' : (g.geometric.L.obj (Y V')).obj.obj (op U) := p'
        change evaluateDirectImageSection (F := F') g.geometric p₀'
            (ofHom (ψ V' (P.left.right.map u x))) =
          evaluateDirectImageSection (F := F') g.geometric p₀'
            (GM'.val.map u (ofHom (ψ V x)))
        rw [h_eval_ofHom]
        have hm := h_eval_map u.unop p₀' (ofHom (ψ V x))
        change evaluateDirectImageSection (F := F') g.geometric p₀' (GM'.val.map u (ofHom (ψ V x))) = _ at hm
        rw [hm, h_eval_ofHom]
        change (η'.app (PresheafCotangent.augmentedModule P')).app (op U)
            (PresheafCotangent.generator P' (op U) (stageMap p₀' (P.left.right.map u.unop.op x))) = _
        rw [h_stageMap_map u.unop p₀' x]
        rfl }
  let k_pre : PresheafCotangent.augmentedModule P ⟶ GM'.val :=
    ((PresheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C)
      (R := B.obj ⋙ forget₂ CommRingCat RingCat.{w})
      (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{w})
      (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat.{w}))).homEquiv _ _).symm
      ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' P.left.hom).desc D)
  let k : aug(B,P) ⟶ GM' :=
    ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).homEquiv _ _).symm k_pre
  refine ⟨k, fun V U p x => ?_⟩
  have hk_val : k.val.app (op V) ((η.app (PresheafCotangent.augmentedModule P)).app (op V)
      (PresheafCotangent.generator P (op V) x)) = k_pre.app (op V) (PresheafCotangent.generator P (op V) x) := by
    have h1 := ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).homEquiv
      (PresheafCotangent.augmentedModule P) GM').apply_symm_apply k_pre
    change (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).homEquiv _ _ k = k_pre at h1
    rw [Adjunction.homEquiv_unit] at h1
    exact congrArg (fun m => m.app (op V) (PresheafCotangent.generator P (op V) x)) h1
  have hk_pre : k_pre.app (op V) (PresheafCotangent.generator P (op V) x) = ofHom (ψ V x) := by
    have h1 := ((PresheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C)
      (R := B.obj ⋙ forget₂ CommRingCat RingCat.{w})
      (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{w})
      (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat.{w}))).homEquiv _ _).apply_symm_apply
      ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' P.left.hom).desc D)
    change (PresheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C)
      (R := B.obj ⋙ forget₂ CommRingCat RingCat.{w})
      (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{w})
      (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat.{w}))).homEquiv _ _ k_pre = _ at h1
    rw [Adjunction.homEquiv_unit] at h1
    have h2 := congrArg (fun f => f.app (op V)
      ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' P.left.hom).d x)) h1
    have h3 := PresheafOfModulesOfCommRing.Derivation.congr_d
      ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' P.left.hom).fac D) x
    exact h2.trans h3
  dsimp only
  rw [hk_val, hk_pre, h_eval_ofHom]
  rfl

end

end HodgeAtoms.Stack
