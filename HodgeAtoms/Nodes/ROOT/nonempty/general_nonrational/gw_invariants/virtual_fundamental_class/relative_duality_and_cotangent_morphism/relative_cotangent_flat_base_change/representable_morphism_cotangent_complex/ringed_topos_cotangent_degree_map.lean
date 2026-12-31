module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex

@[expose] public noncomputable section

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

local notation "Simp" φ:arg => cotangentSimplicialModuleOfSheafMap φ
local notation "Poly" φ:arg n:arg =>
  Functor.obj (presheafCotangentAugmentedStages (Sheaf.homEquiv φ)) (op (SimplexCategory.mk n))

/-- In each degree there is a map from the sheafified cotangent module of `φ` to the
direct image of that of `φ'` sending, after evaluation, the differential of a polynomial
section to the differential of its image under the varying-base polynomial map. -/
@[blueprint "ringed_topos_cotangent_degree_map"]
theorem ringedToposCotangentDegreeMap_exists
    (comm : (Sheaf.ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ') (n : ℕ) :
    ∃ (k : (Simp φ).obj (op (SimplexCategory.mk n)) ⟶
        (Sheaf.moduleDirectImage g).obj ((Simp φ').obj (op (SimplexCategory.mk n)))),
      ∀ (V : C) (U : D)
        (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
        (x : (Poly φ n).left.right.obj (op V)),
        let F := SheafOfModules.toSheaf (ringCatSheaf B') ⋙
          sheafCompose K (forget AddCommGrpCat.{w})
        let α := cotangentPulledBackRingSections g.geometric a p
        let β := cotangentPulledBackRingSections g.geometric g.structureMap p
        let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).unit
        let η' := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B').obj)).unit
        evaluateDirectImageSection (F := F.obj ((Simp φ').obj (op (SimplexCategory.mk n)))) g.geometric p
          (k.val.app (op V) ((η.app (PresheafCotangent.augmentedModule (Poly φ n))).app (op V)
            (PresheafCotangent.generator (Poly φ n) (op V) x))) =
          (η'.app (PresheafCotangent.augmentedModule (Poly φ' n))).app (op U)
            (PresheafCotangent.generator (Poly φ' n) (op U)
              ((PresheafPolynomial.stageEquiv φ'.hom (op U) (n + 1)).symm
                (TauCeti.PolynomialResolution.map α β (n + 1)
                  (PresheafPolynomial.stageEquiv φ.hom (op V) (n + 1) x)))) := by
  let M' := (Simp φ').obj (op (SimplexCategory.mk n))
  let F := SheafOfModules.toSheaf (ringCatSheaf B') ⋙
    sheafCompose K (forget AddCommGrpCat.{w})
  let F' : Sheaf K (Type w) := F.obj M'
  let GM' := (Sheaf.moduleDirectImage g).obj M'
  let P := Poly φ n
  let P' := Poly φ' n
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).unit
  let η' := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B').obj)).unit
  let Y (V : C) : Sheaf J (Type w) := (presheafToSheaf J (Type w)).obj (yoneda.obj V)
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
  have h_pulledBack_nat : ∀ {R : Sheaf J CommRingCat.{w}} {R' : Sheaf K CommRingCat.{w}}
      (c : (Sheaf.ringedInverseImage g.geometric).obj R ⟶ R')
      {V : C} {U U' : D} (v : U' ⟶ U)
      (p : (g.geometric.L.obj (Y V)).obj.obj (op U)) (r : R.obj.obj (op V)),
      cotangentPulledBackRingSections g.geometric c ((g.geometric.L.obj (Y V)).obj.map v.op p) r =
        R'.obj.map v.op (cotangentPulledBackRingSections g.geometric c p r) := by
    intro R R' c V U U' v p r
    have h1 := (cotangentPulledBackRingSections_exists g.geometric c
      ((g.geometric.L.obj (Y V)).obj.map v.op p)).choose_spec r
    have h2 := (cotangentPulledBackRingSections_exists g.geometric c p).choose_spec r
    change cotangentPulledBackRingSections g.geometric c _ r = _ at h1
    change cotangentPulledBackRingSections g.geometric c p r = _ at h2
    rw [h1, h2]
    unfold evaluateDirectImageSection
    let f := (g.geometric.adj.homEquiv _ _).symm
      (((sheafificationAdjunction J (Type w)).homEquiv _ _).symm
        (yonedaEquiv.symm (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv _ _ c).hom.app (op V) r)))
    exact ConcreteCategory.congr_hom (CC := fun X => X) (f.hom.naturality v.op) p
  have h_pulledBack_map : ∀ {R : Sheaf J CommRingCat.{w}} {R' : Sheaf K CommRingCat.{w}}
      (c : (Sheaf.ringedInverseImage g.geometric).obj R ⟶ R')
      {V V' : C} (u : V' ⟶ V) {U : D}
      (p' : (g.geometric.L.obj (Y V')).obj.obj (op U)) (r : R.obj.obj (op V)),
      cotangentPulledBackRingSections g.geometric c p' (R.obj.map u.op r) =
        cotangentPulledBackRingSections g.geometric c
          ((g.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map u))).hom.app (op U) p') r := by
    intro R R' c V V' u U p' r
    let t := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv R R' c
    have h1 := (cotangentPulledBackRingSections_exists g.geometric c p').choose_spec (R.obj.map u.op r)
    have h2 := (cotangentPulledBackRingSections_exists g.geometric c
      ((g.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map u))).hom.app (op U) p')).choose_spec r
    change cotangentPulledBackRingSections g.geometric c p' (R.obj.map u.op r) = _ at h1
    change cotangentPulledBackRingSections g.geometric c _ r = _ at h2
    rw [h1, h2]
    have hnat := congrArg (fun m : R.obj.obj (op V) ⟶ ((Sheaf.ringedDirectImage g.geometric).obj R').obj.obj (op V') => m r)
      (t.hom.naturality u.op)
    change t.hom.app (op V') (R.obj.map u.op r) =
      ((Sheaf.ringedDirectImage g.geometric).obj R').obj.map u.op (t.hom.app (op V) r) at hnat
    rw [hnat]
    exact h_eval_map u p' (t.hom.app (op V) r)
  have h_pulledBack_comm : ∀ {V : C} {U : D}
      (p : (g.geometric.L.obj (Y V)).obj.obj (op U)),
      (cotangentPulledBackRingSections g.geometric g.structureMap p).comp (φ.hom.app (op V)).hom =
        (φ'.hom.app (op U)).hom.comp (cotangentPulledBackRingSections g.geometric a p) := by
    intro V U p
    apply RingHom.ext
    intro r
    let adj := Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric
    let t_a := adj.homEquiv A A' a
    let t_g := adj.homEquiv B B' g.structureMap
    have hcomm_adj : φ ≫ t_g = t_a ≫ (Sheaf.ringedDirectImage g.geometric).map φ' := by
      have h1 := congrArg (adj.homEquiv A B') comm
      rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right] at h1
      exact h1
    have hval := congrArg (fun m : A ⟶ (Sheaf.ringedDirectImage g.geometric).obj B' =>
      m.hom.app (op V) r) hcomm_adj
    change t_g.hom.app (op V) (φ.hom.app (op V) r) =
      ((Sheaf.ringedDirectImage g.geometric).map φ').hom.app (op V) (t_a.hom.app (op V) r) at hval
    have hb := (cotangentPulledBackRingSections_exists g.geometric g.structureMap p).choose_spec
      (φ.hom.app (op V) r)
    have ha := (cotangentPulledBackRingSections_exists g.geometric a p).choose_spec r
    change cotangentPulledBackRingSections g.geometric g.structureMap p (φ.hom.app (op V) r) = _ at hb
    change cotangentPulledBackRingSections g.geometric a p r = _ at ha
    change cotangentPulledBackRingSections g.geometric g.structureMap p (φ.hom.app (op V) r) =
      φ'.hom.app (op U) (cotangentPulledBackRingSections g.geometric a p r)
    rw [hb, ha, hval]
    let f' : (sheafCompose K (forget CommRingCat.{w})).obj A' ⟶
        (sheafCompose K (forget CommRingCat.{w})).obj B' :=
      (sheafCompose K (forget CommRingCat.{w})).map φ'
    let y : (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj A')).obj.obj (op V) :=
      t_a.hom.app (op V) r
    change evaluateDirectImageSection (F := (sheafCompose K (forget CommRingCat.{w})).obj B')
        g.geometric p ((g.geometric.R.map f').hom.app (op V) y) =
      f'.hom.app (op U)
        (evaluateDirectImageSection (F := (sheafCompose K (forget CommRingCat.{w})).obj A')
          g.geometric p y)
    unfold evaluateDirectImageSection
    rw [← yonedaEquiv_symm_naturality_right]
    erw [(sheafificationAdjunction J (Type w)).homEquiv_naturality_right_symm]
    rw [g.geometric.adj.homEquiv_naturality_right_symm]
    rfl
  have h_stageEquiv_map : ∀ {E : Type w} [SmallCategory E]
      {R S : Eᵒᵖ ⥤ CommRingCat.{w}} (ψ : R ⟶ S) {W₁ W₂ : Eᵒᵖ} (f : W₁ ⟶ W₂) (m : ℕ),
      (PresheafPolynomial.stageEquiv ψ W₂ m).toRingHom.comp
        ((match m with
          | 0 => ((PresheafPolynomial.resolution R).obj (Under.mk ψ)).right
          | k + 1 => ((PresheafPolynomial.resolution R).obj (Under.mk ψ)).left.obj
              (op (SimplexCategory.mk k))).right.map f).hom =
        (TauCeti.PolynomialResolution.map (R.map f).hom (S.map f).hom m).comp
          (PresheafPolynomial.stageEquiv ψ W₁ m).toRingHom := by
    intro E _ R S ψ W₁ W₂ f m
    induction m with
    | zero =>
      ext x
      simp only [RingHom.comp_apply, TauCeti.PolynomialResolution.map_stage_zero]
      rfl
    | succ k ih =>
      cases k with
      | zero =>
        let B₁ : CommAlgCat.{w} (R.obj W₁) :=
          @CommAlgCat.of (R.obj W₁) _ (S.obj W₁) _ (ψ.app W₁).hom.toAlgebra
        let B₂ : CommAlgCat.{w} (R.obj W₂) :=
          @CommAlgCat.of (R.obj W₂) _ (S.obj W₂) _ (ψ.app W₂).hom.toAlgebra
        apply MvPolynomial.ringHom_ext
        · intro r
          change (MvPolynomial.renameEquiv (R.obj W₂) (RingEquiv.refl (S.obj W₂)).toEquiv)
              (MvPolynomial.map (R.map f).hom (MvPolynomial.rename (S.map f) (MvPolynomial.C r))) =
            TauCeti.PolynomialResolution.map (B := B₁) (C := B₂) (R.map f).hom (S.map f).hom 1
              ((MvPolynomial.renameEquiv (R.obj W₁) (RingEquiv.refl (S.obj W₁)).toEquiv) (MvPolynomial.C r))
          rw [TauCeti.PolynomialResolution.map_stage_succ, TauCeti.PolynomialResolution.map_stage_zero]
          simp
        · intro v
          change (MvPolynomial.renameEquiv (R.obj W₂) (RingEquiv.refl (S.obj W₂)).toEquiv)
              (MvPolynomial.map (R.map f).hom (MvPolynomial.rename (S.map f) (MvPolynomial.X v))) =
            TauCeti.PolynomialResolution.map (B := B₁) (C := B₂) (R.map f).hom (S.map f).hom 1
              ((MvPolynomial.renameEquiv (R.obj W₁) (RingEquiv.refl (S.obj W₁)).toEquiv) (MvPolynomial.X v))
          rw [TauCeti.PolynomialResolution.map_stage_succ, TauCeti.PolynomialResolution.map_stage_zero]
          simp
      | succ k =>
        let prevObj := ((PresheafPolynomial.resolution R).obj (Under.mk ψ)).left.obj
          (op (SimplexCategory.mk k))
        apply MvPolynomial.ringHom_ext
        · intro r
          change (MvPolynomial.renameEquiv (R.obj W₂) (PresheafPolynomial.stageEquiv ψ W₂ (k + 1)).toEquiv)
              (MvPolynomial.map (R.map f).hom (MvPolynomial.rename (prevObj.right.map f) (MvPolynomial.C r))) =
            TauCeti.PolynomialResolution.map (R.map f).hom (S.map f).hom (k + 2)
              ((MvPolynomial.renameEquiv (R.obj W₁) (PresheafPolynomial.stageEquiv ψ W₁ (k + 1)).toEquiv)
                (MvPolynomial.C r))
          rw [TauCeti.PolynomialResolution.map_stage_succ]
          simp
        · intro v
          let v' : prevObj.right.obj W₁ := v
          change (MvPolynomial.renameEquiv (R.obj W₂) (PresheafPolynomial.stageEquiv ψ W₂ (k + 1)).toEquiv)
              (MvPolynomial.map (R.map f).hom (MvPolynomial.rename (prevObj.right.map f) (MvPolynomial.X v'))) =
            TauCeti.PolynomialResolution.map (R.map f).hom (S.map f).hom (k + 2)
              ((MvPolynomial.renameEquiv (R.obj W₁) (PresheafPolynomial.stageEquiv ψ W₁ (k + 1)).toEquiv)
                (MvPolynomial.X v'))
          rw [TauCeti.PolynomialResolution.map_stage_succ]
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.renameEquiv_apply, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
            MvPolynomial.rename_X, MvPolynomial.map_X]
          exact congrArg (MvPolynomial.X (R := R.obj W₂)) (DFunLike.congr_fun ih v')
  have h_stageEquiv_alg : ∀ {E : Type w} [SmallCategory E]
      {R S : Eᵒᵖ ⥤ CommRingCat.{w}} (ψ : R ⟶ S) (W : Eᵒᵖ) (m : ℕ) (r : R.obj W),
      PresheafPolynomial.stageEquiv ψ W m
        ((match m with
          | 0 => ((PresheafPolynomial.resolution R).obj (Under.mk ψ)).right
          | k + 1 => ((PresheafPolynomial.resolution R).obj (Under.mk ψ)).left.obj
              (op (SimplexCategory.mk k))).hom.app W r) =
        @algebraMap (R.obj W)
          (TauCeti.PolynomialResolution.stage (R.obj W)
            (@CommAlgCat.of (R.obj W) _ (S.obj W) _ (ψ.app W).hom.toAlgebra) m)
          _ _ _ r := by
    intro E _ R S ψ W m r
    cases m with
    | zero => rfl
    | succ k =>
      cases k with
      | zero =>
        change (MvPolynomial.renameEquiv (R.obj W) (RingEquiv.refl _).toEquiv) (MvPolynomial.C r) =
          MvPolynomial.C r
        simp
      | succ k =>
        change (MvPolynomial.renameEquiv (R.obj W) (PresheafPolynomial.stageEquiv ψ W (k + 1)).toEquiv)
            (MvPolynomial.C r) = MvPolynomial.C r
        simp
  let tauCounit {R₀ : Type w} [CommRing R₀] (B₀ : CommAlgCat.{w} R₀) :
      (m : ℕ) → TauCeti.PolynomialResolution.stage R₀ B₀ m →+* B₀ :=
    fun m => Nat.rec (motive := fun m => TauCeti.PolynomialResolution.stage R₀ B₀ m →+* B₀)
      (RingHom.id _)
      (fun k ih => ih.comp (TauCeti.PolynomialResolution.face B₀ k 0).hom.toRingHom) m
  have h_tauCounit_map : ∀ {R₀ S₀ : Type w} [CommRing R₀] [CommRing S₀]
      {B₀ : CommAlgCat.{w} R₀} {C₀ : CommAlgCat.{w} S₀}
      (f : R₀ →+* S₀) (h_g : B₀ →+* C₀)
      (hcomm : h_g.comp (algebraMap R₀ B₀) = (algebraMap S₀ C₀).comp f)
      (m : ℕ) (z : TauCeti.PolynomialResolution.stage R₀ B₀ m),
      h_g (tauCounit B₀ m z) =
        tauCounit C₀ m (TauCeti.PolynomialResolution.map f h_g m z) := by
    intro R₀ S₀ _ _ B₀ C₀ f h_g hcomm m
    induction m with
    | zero =>
      intro z
      rw [TauCeti.PolynomialResolution.map_stage_zero]
      rfl
    | succ k ih =>
      intro z
      change h_g (tauCounit B₀ k ((TauCeti.PolynomialResolution.face B₀ k 0).hom z)) =
        tauCounit C₀ k ((TauCeti.PolynomialResolution.face C₀ k 0).hom
          (TauCeti.PolynomialResolution.map f h_g (k + 1) z))
      rw [ih]
      have hf := DFunLike.congr_fun
        (TauCeti.PolynomialResolution.map_face f h_g hcomm k 0) z
      exact congrArg (tauCounit C₀ k) hf
  have h_stageEquiv_counit : ∀ {E : Type w} [SmallCategory E]
      {R S : Eᵒᵖ ⥤ CommRingCat.{w}} (ψ : R ⟶ S) (W : Eᵒᵖ) (m : ℕ),
      (match m with
        | 0 => RingHom.id (S.obj W)
        | k + 1 => ((((PresheafPolynomial.resolution R).obj (Under.mk ψ)).hom.app
            (op (SimplexCategory.mk k))).right.app W).hom) =
        (tauCounit (@CommAlgCat.of (R.obj W) _ (S.obj W) _ (ψ.app W).hom.toAlgebra) m).comp
          (PresheafPolynomial.stageEquiv ψ W m).toRingHom := by
    intro E _ R S ψ W m
    let G := (Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv R)
      (PresheafPolynomial.homEquiv_natural R)).toComonad
    let B₀ : CommAlgCat.{w} (R.obj W) :=
      @CommAlgCat.of (R.obj W) _ (S.obj W) _ (ψ.app W).hom.toAlgebra
    induction m with
    | zero =>
      ext x
      rfl
    | succ k ih =>
      cases k with
      | zero =>
        have h0 : ((PresheafPolynomial.resolution R).obj (Under.mk ψ)).hom.app
            (op (SimplexCategory.mk 0)) = G.ε.app (Under.mk ψ) := by
          unfold PresheafPolynomial.resolution
          rw [CategoryTheory.Comonad.augmentedSimplicialResolution_obj_hom,
            CategoryTheory.Comonad.simplicialResolutionAugmentation_app_zero]
        have h0_ring : ((((PresheafPolynomial.resolution R).obj (Under.mk ψ)).hom.app
            (op (SimplexCategory.mk 0))).right.app W).hom =
            ((G.ε.app (Under.mk ψ)).right.app W).hom :=
          congrArg (fun m => (m.right.app W).hom) h0
        refine h0_ring.trans ?_
        apply MvPolynomial.ringHom_ext
        · intro r
          change MvPolynomial.eval₂Hom (ψ.app W).hom id (MvPolynomial.C r) =
            (TauCeti.PolynomialResolution.face B₀ 0 0).hom
              ((MvPolynomial.renameEquiv (R.obj W) (RingEquiv.refl (S.obj W)).toEquiv) (MvPolynomial.C r))
          rw [TauCeti.PolynomialResolution.face_zero_hom]
          simp
          rfl
        · intro v
          let v' : S.obj W := v
          change MvPolynomial.eval₂Hom (ψ.app W).hom id (MvPolynomial.X v') =
            (TauCeti.PolynomialResolution.face B₀ 0 0).hom
              ((MvPolynomial.renameEquiv (R.obj W) (RingEquiv.refl (S.obj W)).toEquiv) (MvPolynomial.X v'))
          rw [TauCeti.PolynomialResolution.face_zero_hom]
          simp
      | succ k =>
        let S' := ((PresheafPolynomial.resolution R).obj (Under.mk ψ)).left.obj
          (op (SimplexCategory.mk k))
        have hcomp_hom : ((PresheafPolynomial.resolution R).obj (Under.mk ψ)).hom.app
            (op (SimplexCategory.mk (k + 1))) =
            G.ε.app ((G.resolutionStage (k + 1)).obj (Under.mk ψ)) ≫
              ((PresheafPolynomial.resolution R).obj (Under.mk ψ)).hom.app
                (op (SimplexCategory.mk k)) := by
          unfold PresheafPolynomial.resolution
          rw [CategoryTheory.Comonad.augmentedSimplicialResolution_obj_hom,
            CategoryTheory.Comonad.simplicialResolutionAugmentation_app,
            CategoryTheory.Comonad.simplicialResolutionAugmentation_app,
            CategoryTheory.Comonad.resolutionCounit_succ_app]
          rfl
        have hε : (PresheafPolynomial.stageEquiv ψ W (k + 1)).toRingHom.comp
              ((G.ε.app ((G.resolutionStage (k + 1)).obj (Under.mk ψ))).right.app W).hom =
            (TauCeti.PolynomialResolution.face B₀ (k + 1) 0).hom.toRingHom.comp
              (PresheafPolynomial.stageEquiv ψ W (k + 2)).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro r
            have halg := h_stageEquiv_alg ψ W (k + 1) r
            change PresheafPolynomial.stageEquiv ψ W (k + 1)
                (MvPolynomial.eval₂Hom (S'.hom.app W).hom id (MvPolynomial.C r)) =
              (TauCeti.PolynomialResolution.face B₀ (k + 1) 0).hom
                ((MvPolynomial.renameEquiv (R.obj W) (PresheafPolynomial.stageEquiv ψ W (k + 1)).toEquiv)
                  (MvPolynomial.C r))
            rw [TauCeti.PolynomialResolution.face_zero_hom, MvPolynomial.eval₂Hom_C,
              MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C, MvPolynomial.aeval_C]
            exact halg
          · intro v
            let v' : S'.right.obj W := v
            change PresheafPolynomial.stageEquiv ψ W (k + 1)
                (MvPolynomial.eval₂Hom (S'.hom.app W).hom id (MvPolynomial.X v')) =
              (TauCeti.PolynomialResolution.face B₀ (k + 1) 0).hom
                ((MvPolynomial.renameEquiv (R.obj W) (PresheafPolynomial.stageEquiv ψ W (k + 1)).toEquiv)
                  (MvPolynomial.X v'))
            rw [TauCeti.PolynomialResolution.face_zero_hom]
            simp
        ext x
        have hx := congrArg (fun m : ((PresheafPolynomial.resolution R).obj (Under.mk ψ)).left.obj
            (op (SimplexCategory.mk (k + 1))) ⟶ Under.mk ψ => m.right.app W x) hcomp_hom
        have h1 := DFunLike.congr_fun ih
          ((G.ε.app ((G.resolutionStage (k + 1)).obj (Under.mk ψ))).right.app W x)
        have h2 := DFunLike.congr_fun hε x
        exact hx.trans (h1.trans (congrArg (tauCounit B₀ (k + 1)) h2))
  let stageMap {V : C} {U : D}
      (p : (g.geometric.L.obj (Y V)).obj.obj (op U)) :
      P.left.right.obj (op V) →+* P'.left.right.obj (op U) :=
    ((PresheafPolynomial.stageEquiv φ'.hom (op U) (n + 1)).symm.toRingHom.comp
      (TauCeti.PolynomialResolution.map
        (cotangentPulledBackRingSections g.geometric a p)
        (cotangentPulledBackRingSections g.geometric g.structureMap p) (n + 1))).comp
      (PresheafPolynomial.stageEquiv φ.hom (op V) (n + 1)).toRingHom
  have h_stageMap_apply : ∀ {V : C} {U : D}
      (p : (g.geometric.L.obj (Y V)).obj.obj (op U)) (x : P.left.right.obj (op V)),
      PresheafPolynomial.stageEquiv φ'.hom (op U) (n + 1) (stageMap p x) =
        TauCeti.PolynomialResolution.map
          (cotangentPulledBackRingSections g.geometric a p)
          (cotangentPulledBackRingSections g.geometric g.structureMap p) (n + 1)
          (PresheafPolynomial.stageEquiv φ.hom (op V) (n + 1) x) := fun {_ U} p x =>
    (PresheafPolynomial.stageEquiv φ'.hom (op U) (n + 1)).apply_symm_apply _
  have h_stageMap_nat : ∀ {V : C} {U U' : D} (v : U' ⟶ U)
      (p : (g.geometric.L.obj (Y V)).obj.obj (op U)) (x : P.left.right.obj (op V)),
      stageMap ((g.geometric.L.obj (Y V)).obj.map v.op p) x =
        P'.left.right.map v.op (stageMap p x) := by
    intro V U U' v p x
    apply (PresheafPolynomial.stageEquiv φ'.hom (op U') (n + 1)).injective
    have hm := DFunLike.congr_fun (h_stageEquiv_map φ'.hom v.op (n + 1)) (stageMap p x)
    change PresheafPolynomial.stageEquiv φ'.hom (op U') (n + 1) (P'.left.right.map v.op (stageMap p x)) =
      TauCeti.PolynomialResolution.map (A'.obj.map v.op).hom (B'.obj.map v.op).hom (n + 1)
        (PresheafPolynomial.stageEquiv φ'.hom (op U) (n + 1) (stageMap p x)) at hm
    rw [hm, h_stageMap_apply, h_stageMap_apply]
    have hα : cotangentPulledBackRingSections g.geometric a ((g.geometric.L.obj (Y V)).obj.map v.op p) =
        (A'.obj.map v.op).hom.comp (cotangentPulledBackRingSections g.geometric a p) := by
      apply RingHom.ext; intro r; exact h_pulledBack_nat a v p r
    have hβ : cotangentPulledBackRingSections g.geometric g.structureMap ((g.geometric.L.obj (Y V)).obj.map v.op p) =
        (B'.obj.map v.op).hom.comp (cotangentPulledBackRingSections g.geometric g.structureMap p) := by
      apply RingHom.ext; intro r; exact h_pulledBack_nat g.structureMap v p r
    rw [hα, hβ]
    exact DFunLike.congr_fun
      (TauCeti.PolynomialResolution.map_comp
        (B := @CommAlgCat.of _ _ _ _ (φ.hom.app (op V)).hom.toAlgebra)
        (C := @CommAlgCat.of _ _ _ _ (φ'.hom.app (op U)).hom.toAlgebra)
        (D := @CommAlgCat.of _ _ _ _ (φ'.hom.app (op U')).hom.toAlgebra)
        (cotangentPulledBackRingSections g.geometric a p)
        (cotangentPulledBackRingSections g.geometric g.structureMap p)
        (A'.obj.map v.op).hom (B'.obj.map v.op).hom (n + 1)) _
  have h_stageMap_map : ∀ {V V' : C} (u : V' ⟶ V) {U : D}
      (p' : (g.geometric.L.obj (Y V')).obj.obj (op U)) (x : P.left.right.obj (op V)),
      stageMap p' (P.left.right.map u.op x) =
        stageMap ((g.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map u))).hom.app (op U) p') x := by
    intro V V' u U p' x
    apply (PresheafPolynomial.stageEquiv φ'.hom (op U) (n + 1)).injective
    rw [h_stageMap_apply, h_stageMap_apply]
    have hm := DFunLike.congr_fun (h_stageEquiv_map φ.hom u.op (n + 1)) x
    change PresheafPolynomial.stageEquiv φ.hom (op V') (n + 1) (P.left.right.map u.op x) =
      TauCeti.PolynomialResolution.map (A.obj.map u.op).hom (B.obj.map u.op).hom (n + 1)
        (PresheafPolynomial.stageEquiv φ.hom (op V) (n + 1) x) at hm
    rw [hm]
    have hα : (cotangentPulledBackRingSections g.geometric a p').comp (A.obj.map u.op).hom =
        cotangentPulledBackRingSections g.geometric a
          ((g.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map u))).hom.app (op U) p') := by
      apply RingHom.ext; intro r; exact h_pulledBack_map a u p' r
    have hβ : (cotangentPulledBackRingSections g.geometric g.structureMap p').comp (B.obj.map u.op).hom =
        cotangentPulledBackRingSections g.geometric g.structureMap
          ((g.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map u))).hom.app (op U) p') := by
      apply RingHom.ext; intro r; exact h_pulledBack_map g.structureMap u p' r
    rw [← hα, ← hβ]
    exact (DFunLike.congr_fun
      (TauCeti.PolynomialResolution.map_comp
        (B := @CommAlgCat.of _ _ _ _ (φ.hom.app (op V)).hom.toAlgebra)
        (C := @CommAlgCat.of _ _ _ _ (φ.hom.app (op V')).hom.toAlgebra)
        (D := @CommAlgCat.of _ _ _ _ (φ'.hom.app (op U)).hom.toAlgebra)
        (A.obj.map u.op).hom (B.obj.map u.op).hom
        (cotangentPulledBackRingSections g.geometric a p')
        (cotangentPulledBackRingSections g.geometric g.structureMap p') (n + 1)) _).symm
  have h_stageMap_aug : ∀ {V : C} {U : D}
      (p : (g.geometric.L.obj (Y V)).obj.obj (op U)) (x : P.left.right.obj (op V)),
      P'.hom.right.app (op U) (stageMap p x) =
        cotangentPulledBackRingSections g.geometric g.structureMap p (P.hom.right.app (op V) x) := by
    intro V U p x
    have h1 := DFunLike.congr_fun (h_stageEquiv_counit φ'.hom (op U) (n + 1)) (stageMap p x)
    have h2 := DFunLike.congr_fun (h_stageEquiv_counit φ.hom (op V) (n + 1)) x
    change P'.hom.right.app (op U) (stageMap p x) = _ at h1
    change P.hom.right.app (op V) x = _ at h2
    rw [h1, h2]
    change tauCounit (@CommAlgCat.of _ _ _ _ (φ'.hom.app (op U)).hom.toAlgebra) (n + 1)
        (PresheafPolynomial.stageEquiv φ'.hom (op U) (n + 1) (stageMap p x)) = _
    rw [h_stageMap_apply]
    exact (h_tauCounit_map
      (B₀ := @CommAlgCat.of _ _ _ _ (φ.hom.app (op V)).hom.toAlgebra)
      (C₀ := @CommAlgCat.of _ _ _ _ (φ'.hom.app (op U)).hom.toAlgebra)
      (cotangentPulledBackRingSections g.geometric a p)
      (cotangentPulledBackRingSections g.geometric g.structureMap p)
      (h_pulledBack_comm p) (n + 1)
      (PresheafPolynomial.stageEquiv φ.hom (op V) (n + 1) x)).symm
  have h_stageMap_alg : ∀ {V : C} {U : D}
      (p : (g.geometric.L.obj (Y V)).obj.obj (op U)) (r : A.obj.obj (op V)),
      stageMap p (P.left.hom.app (op V) r) =
        P'.left.hom.app (op U) (cotangentPulledBackRingSections g.geometric a p r) := by
    intro V U p r
    apply (PresheafPolynomial.stageEquiv φ'.hom (op U) (n + 1)).injective
    rw [h_stageMap_apply]
    have h1 := h_stageEquiv_alg φ.hom (op V) (n + 1) r
    have h2 := h_stageEquiv_alg φ'.hom (op U) (n + 1) (cotangentPulledBackRingSections g.geometric a p r)
    change PresheafPolynomial.stageEquiv φ.hom (op V) (n + 1) (P.left.hom.app (op V) r) = _ at h1
    change PresheafPolynomial.stageEquiv φ'.hom (op U) (n + 1)
      (P'.left.hom.app (op U) (cotangentPulledBackRingSections g.geometric a p r)) = _ at h2
    rw [h1, h2]
    exact TauCeti.PolynomialResolution.map_algebraMap
      (B := @CommAlgCat.of _ _ _ _ (φ.hom.app (op V)).hom.toAlgebra)
      (C := @CommAlgCat.of _ _ _ _ (φ'.hom.app (op U)).hom.toAlgebra)
      (cotangentPulledBackRingSections g.geometric a p)
      (cotangentPulledBackRingSections g.geometric g.structureMap p)
      (h_pulledBack_comm p) (n + 1) r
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
  let k : (Simp φ).obj (op (SimplexCategory.mk n)) ⟶ GM' :=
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
