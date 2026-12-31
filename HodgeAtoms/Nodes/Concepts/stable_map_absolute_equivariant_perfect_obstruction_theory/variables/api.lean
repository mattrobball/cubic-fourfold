module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_variable_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_variable_transport
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.augmentation.api
import all HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_comparison
import all HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.first.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coeff.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.factor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.ringedToposCotangentSimplicialMap_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences
import StacksFrontier.CategoryTheory.Adjunction.UniversalArrowTransport
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.kappa.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.cotangent_comparison_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api

public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf J CommRingCat.{w}} {R : Sheaf K CommRingCat.{w}}
set_option backward.isDefEq.respectTransparency false
open PresheafCotangent PresheafPolynomial

local notation "St" A:arg s:arg n:arg =>
  Under.right (Functor.obj (Comonad.resolutionStage (PolyG A) n) (Under.mk s))

/-- After an isomorphism on the first resolved algebra, its augmented
differentials still represent arbitrary assignments on polynomial variables. -/
theorem towerFirstVariableDifferentials {A' B' : Sheaf K CommRingCat.{w}}
    (a : A' ⟶ B') (b : B' ⟶ R) (n : ℕ)
    (Q : Over (Under.mk (a.hom ≫ b.hom)))
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let P := (presheafCotangentAugmentedStages a.hom).obj (op (SimplexCategory.mk n))
    let V := St A'.obj a.hom n
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)
    ∀ (k : P.left.right ⟶ Q.left.right), IsIso k →
      k ≫ Q.hom.right = P.hom.right ≫ b.hom → P.left.hom ≫ k = Q.left.hom →
      ∃ e : ((PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf R).obj)).obj (augmentedModule Q) ⟶ M) ≃
          (V ⋙ forget CommRingCat.{w} ⟶ M.val.presheaf ⋙ forget AddCommGrpCat.{w}),
        ∀ f U x, (e f).app (op U) x = f.val.app (op U)
          ((adj.unit.app (augmentedModule Q)).app (op U)
            (generator Q (op U) (k.app (op U) (MvPolynomial.X x)))) := by
  intro P V adj k hk he hc
  let N := (SheafOfModules.restrictScalars.{w}
    ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map b)).obj M
  let M₀ := (PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).obj M.val
  let adj' := PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B').obj)
  obtain ⟨e, h⟩ := augmentedModule_changeAugmentationEquiv a.hom b.hom P Q k he hc M₀
  obtain ⟨d, hd⟩ := cotangentVariableDifferentials a n N
  let c := adj'.homEquiv (augmentedModule P) N
  let u := adj.homEquiv (augmentedModule Q) M
  refine ⟨((u.trans e).trans c.symm).trans d, ?_⟩
  intro f U x
  let g := c.symm (e (u f))
  have hg : c g = e (u f) := c.apply_symm_apply _
  refine (hd g U x).trans ?_
  rw [cotangentSheafGenerator_eq]
  change (c g).app (op U) (generator P (op U) (MvPolynomial.X x)) = _
  rw [hg]
  exact h (u f) (op U) (MvPolynomial.X x)

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The ordinary resolution of the inverse image maps to the first tower
term by the first projection comparison, after changing augmentation. -/
theorem towerFirstSimplicialMapIso (t : A ⟶ B) (g : RingedToposMorphism B R) :
    let a := (ringedInverseImage g.geometric).map t
    let b := g.structureMap
    let Y := towerStages a.hom b.hom
    let S := presheafCotangentAugmentedStages a.hom
    let L := SheafOfModules.restrictScalars.{w}
      ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map b)
    ∃ (ℓ : ∀ n, (S.obj n).left.right ⟶ (Y.obj n).left.left.right)
      (e : cotangentSimplicialModuleOfSheafMap a ⟶ towerFirstSimplicial t g ⋙ L),
      (∀ n, IsIso (ℓ n)) ∧
      (∀ {n m} (θ : n ⟶ m), (S.map θ).left.right ≫ ℓ m = ℓ n ≫ (Y.map θ).left.left.right) ∧
      (∀ n, (S.obj n).left.hom ≫ ℓ n = (Y.obj n).left.left.hom) ∧
      (∀ n, ℓ n ≫ (Y.obj n).hom.left.right = (S.obj n).hom.right) ∧
      ∀ (n : ℕ) (U : D) (y : (S.obj (op (SimplexCategory.mk n))).left.right.obj (op U)),
        let Q := (towerLeftAug a.hom b.hom).obj (Y.obj (op (SimplexCategory.mk n)))
        (e.app (op (SimplexCategory.mk n))).val.app (op U) (cotangentSheafGenerator a n U y) =
          ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
            (augmentedModule Q)).app (op U)
            (generator Q (op U) ((ℓ (op (SimplexCategory.mk n))).app (op U) y)) := by
  intro a b Y S L
  let Z := Y ⋙ towerLeftAug a.hom b.hom
  obtain ⟨r, ir, hr⟩ := towerLeftComparisonIso a.hom b.hom
  let ℓ : ∀ n, (S.obj n).left.right ⟶ (Y.obj n).left.left.right := fun n => (r.app n).right
  have hn {n m} (θ : n ⟶ m) :
      (S.map θ).left.right ≫ ℓ m = ℓ n ≫ (Y.map θ).left.left.right :=
    congrArg (fun k : (S.obj n).left ⟶ (Y.obj m).left.left => k.right) (r.naturality θ)
  have hc (n) : (S.obj n).left.hom ≫ ℓ n = (Y.obj n).left.left.hom := Under.w (r.app n)
  have he (n) : ℓ n ≫ (Y.obj n).hom.left.right = (S.obj n).hom.right := by
    have h : (S.obj n).hom = r.app n ≫ (Y.obj n).hom.left := eq_of_heq (hr n)
    exact congrArg (fun k : (S.obj n).left ⟶ Under.mk a.hom => k.right) h.symm
  have hZ (n) : ℓ n ≫ (Z.obj n).hom.right = (S.obj n).hom.right ≫ b.hom := by
    change ℓ n ≫ (Y.obj n).hom.left.right ≫ b.hom = _
    rw [← Category.assoc, he]
  obtain ⟨f, hf⟩ := augmentedDifferentials_changeAugmentation a.hom b.hom S Z ℓ hn hZ hc
  obtain ⟨e, h⟩ := sheafifyRestrictScalarsMap
    ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map b)
    (S ⋙ augmentedDifferentials a.hom) (Z ⋙ augmentedDifferentials (a.hom ≫ b.hom)) f
  have hi (n) : IsIso (ℓ n) := by
    change IsIso ((Under.forget _).map (r.app n))
    infer_instance
  refine ⟨ℓ, e, hi, hn, hc, he, ?_⟩
  intro n U y Q
  rw [cotangentSheafGenerator_eq]
  let i := op (SimplexCategory.mk n)
  refine (h i (op U) (generator (S.obj i) (op U) y)).trans ?_
  exact congrArg (fun z : (augmentedModule Q).obj (op U) =>
    ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
      (augmentedModule Q)).app (op U) z) (hf i (op U) y)

/-- For a degreewise invertible algebra comparison, the transpose on
simplicial modules is invertible by evaluation on polynomial variables. -/
theorem towerFirstAdjoint_isIso (t : A ⟶ B) (g : RingedToposMorphism B R)
    (κ : CotangentTowerPullbackMap t g) :
  let a := (ringedInverseImage g.geometric).map t
  let b := g.structureMap
  let Y := towerStages a.hom b.hom
  let S := presheafCotangentAugmentedStages a.hom
  ∀ (ℓ : ∀ n, (S.obj n).left.right ⟶ (Y.obj n).left.left.right),
    (∀ n, IsIso (ℓ n)) →
    (∀ n, (S.obj n).left.hom ≫ ℓ n = (Y.obj n).left.left.hom) →
    (∀ n, ℓ n ≫ (Y.obj n).hom.left.right = (S.obj n).hom.right) →
    (∀ (n : ℕ) (V : C) (U : D)
      (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
      (x : ((presheafCotangentAugmentedStages (Sheaf.homEquiv t)).obj
        (op (SimplexCategory.mk n))).left.right.obj (op V)),
      let G := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})
      let α := cotangentPulledBackRingSections g.geometric
        (𝟙 ((ringedInverseImage g.geometric).obj A)) p
      let β := cotangentPulledBackRingSections g.geometric
        (𝟙 ((ringedInverseImage g.geometric).obj B)) p
      let y := (PresheafPolynomial.stageEquiv a.hom (op U) (n + 1)).symm
        (TauCeti.PolynomialResolution.map α β (n + 1)
          (PresheafPolynomial.stageEquiv t.hom (op V) (n + 1) x))
      let Q := (towerLeftAug a.hom b.hom).obj (Y.obj (op (SimplexCategory.mk n)))
      evaluateDirectImageSection
          (F := G.obj ((towerFirstSimplicial t g).obj (op (SimplexCategory.mk n)))) g.geometric p
          ((κ.app (op (SimplexCategory.mk n))).val.app (op V) (cotangentSheafGenerator t n V x)) =
        ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
          (PresheafCotangent.augmentedModule Q)).app (op U)
          (PresheafCotangent.generator Q (op U)
            ((ℓ (op (SimplexCategory.mk n))).app (op U) y))) →
    IsIso (((modulePullbackDirectImageAdjunction B R g).whiskerRight _).homEquiv
      (cotangentSimplicialModuleOfSheafMap t) (towerFirstSimplicial t g) |>.symm κ) := by
  intro a b Y S ℓ hi hc he hv
  let adj := modulePullbackDirectImageAdjunction B R g
  let P := cotangentSimplicialModuleOfSheafMap t
  let Q := towerFirstSimplicial t g
  let l := (adj.whiskerRight _).homEquiv P Q |>.symm κ
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ l ?_
  intro Δ
  obtain ⟨⟨n⟩⟩ := Δ
  let i := op (SimplexCategory.mk n)
  let G := moduleDirectImage g
  let u : P.obj i ⟶ G.obj (Q.obj i) := κ.app i
  change IsIso ((adj.homEquiv (P.obj i) (Q.obj i)).symm u)
  apply Stacks.CategoryTheory.Adjunction.isIso_homEquiv_symm_of_bijective adj u
  intro M
  let H := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
  obtain ⟨v, e, ev, hx⟩ := cotangentVariableTransport g.geometric t a (𝟙 _) (𝟙 _) n (H.obj M)
  obtain ⟨c, hcv⟩ := cotangentVariableDifferentials t n (G.obj M)
  let Z := (towerLeftAug a.hom b.hom).obj (Y.obj i)
  have hZ : ℓ i ≫ Z.hom.right = (S.obj i).hom.right ≫ b.hom := by
    change ℓ i ≫ (Y.obj i).hom.left.right ≫ b.hom = _
    rw [← Category.assoc, he]
  obtain ⟨d, hd⟩ := towerFirstVariableDifferentials a b n Z M (ℓ i) (hi i) hZ (hc i)
  let E : (Q.obj i ⟶ M) ≃ (P.obj i ⟶ G.obj M) := (d.trans e).trans c.symm
  have hu : (fun f : Q.obj i ⟶ M => u ≫ G.map f) = E := by
    funext f
    apply c.injective
    refine Eq.trans ?_ (c.apply_symm_apply (e (d f))).symm
    apply NatTrans.ext
    funext W
    obtain ⟨V⟩ := W
    apply ConcreteCategory.hom_ext
    intro x
    refine (hcv (u ≫ G.map f) V x).trans ?_
    apply evaluateDirectImageSection_ext g.geometric (F := H.obj M) (V := V)
    intro U p
    let z := cotangentSheafGenerator t n V (MvPolynomial.X x)
    refine (moduleDirectImage_evaluate_map g f p (u.val.app (op V) z)).trans ?_
    refine Eq.trans ?_ (ev (d f) V U p x).symm
    refine Eq.trans ?_ (hd f U (v V U p x)).symm
    have hk := hv n V U p (MvPolynomial.X x)
    dsimp only at hk
    rw [hx V U p x] at hk
    exact congrArg (fun y => f.val.app (op U) y) hk
  rw [hu]
  exact E.bijective

variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]

/-- The derived comparison is invertible when its simplicial transpose is. -/
theorem cotangentTowerPullbackDerivedMap_isIso_of_simplicial (t : A ⟶ B)
    (g : RingedToposMorphism B R) (κ : CotangentTowerPullbackMap t g)
    (hl : IsIso (((modulePullbackDirectImageAdjunction B R g).whiskerRight _).homEquiv
      (cotangentSimplicialModuleOfSheafMap t) (towerFirstSimplicial t g) |>.symm κ)) :
    IsIso (cotangentTowerPullbackDerivedMap t g κ) := by
  let F := modulePullback B R g
  let adj : F ⊣ moduleDirectImage g := modulePullbackDirectImageAdjunction B R g
  let H := modulePullback_preserves_kflat_and_quasi_iso B R g
  let hAdd : F.Additive := H.choose
  let s := cotangentSimplicialModuleOfSheafMap t
  let l : s ⋙ F ⟶ towerFirstSimplicial t g :=
    (adj.whiskerRight _).homEquiv s (towerFirstSimplicial t g) |>.symm κ
  let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
  let L := (AlgebraicTopology.alternatingFaceMapComplex _).obj s
  let m := (E.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map l
  let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
    (ComplexShape.embeddingDownNat.extendFunctor _).map m
  have hcomp := isIso_pullbackCochainComparison_cotangent t g
  have hl' : IsIso l := hl
  have hn : IsIso n := by
    dsimp only [n, m]
    infer_instance
  change IsIso ((ringedToposPullbackCochainComparison B R g).app
      (cotangentCochainComplexOfSheafMap.{w} t) ≫ DerivedCategory.Q.map n)
  infer_instance

/-- There exists an invertible derived comparison with the first tower term. -/
theorem exists_cotangentTowerPullbackDerivedIso (t : A ⟶ B) (g : RingedToposMorphism B R) :
    ∃ ζ, IsCotangentTowerPullbackDerivedMap t g ζ ∧ IsIso ζ := by
  let P := (ringedInverseImage g.geometric).obj B
  let g₀ : RingedToposMorphism B P := ⟨g.geometric, 𝟙 _⟩
  let a := (ringedInverseImage g.geometric).map t
  let Y := towerFirstSimplicial t g
  obtain ⟨ℓ, e, hi, hn, hc, he, hv⟩ := towerFirstSimplicialMapIso t g
  obtain ⟨k, hk, _⟩ := ringedToposCotangentSimplicialMap_exists t a g₀ (𝟙 _)
    ((Category.comp_id a).trans (Category.id_comp a).symm)
  obtain ⟨d, hd⟩ := moduleDirectImageFactor_map g (cotangentSimplicialModuleOfSheafMap a) Y e
  let κ := k ≫ d
  let b := g.structureMap
  let Y' := towerStages a.hom b.hom
  have hvv : ∀ (n : ℕ) (V : C) (U : D)
      (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
      (x : ((presheafCotangentAugmentedStages (Sheaf.homEquiv t)).obj
        (op (SimplexCategory.mk n))).left.right.obj (op V)),
      let G := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})
      let α := cotangentPulledBackRingSections g.geometric
        (𝟙 ((ringedInverseImage g.geometric).obj A)) p
      let β := cotangentPulledBackRingSections g.geometric
        (𝟙 ((ringedInverseImage g.geometric).obj B)) p
      let y := (PresheafPolynomial.stageEquiv a.hom (op U) (n + 1)).symm
        (TauCeti.PolynomialResolution.map α β (n + 1)
          (PresheafPolynomial.stageEquiv t.hom (op V) (n + 1) x))
      let Q := (towerLeftAug a.hom b.hom).obj (Y'.obj (op (SimplexCategory.mk n)))
      evaluateDirectImageSection
          (F := G.obj ((towerFirstSimplicial t g).obj (op (SimplexCategory.mk n)))) g.geometric p
          ((κ.app (op (SimplexCategory.mk n))).val.app (op V) (cotangentSheafGenerator t n V x)) =
        ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
          (PresheafCotangent.augmentedModule Q)).app (op U)
          (PresheafCotangent.generator Q (op U)
            ((ℓ (op (SimplexCategory.mk n))).app (op U) y)) := by
    intro n V U p x G α β y Q
    let i := op (SimplexCategory.mk n)
    let s := (k.app i).val.app (op V) (cotangentSheafGenerator t n V x)
    have hv' := hv n U y
    have hk' := hk n V U p x
    refine (hd i V U p s).trans (Eq.trans ?_ hv')
    exact congrArg (fun z => (e.app i).val.app (op U) z) hk'
  exact ⟨cotangentTowerPullbackDerivedMap t g κ, ⟨κ, ⟨ℓ, hn, hc, he, hvv⟩, rfl⟩,
    cotangentTowerPullbackDerivedMap_isIso_of_simplicial t g κ
      (towerFirstAdjoint_isIso t g κ ℓ hi hc he hvv)⟩

end HodgeAtoms.Stack
