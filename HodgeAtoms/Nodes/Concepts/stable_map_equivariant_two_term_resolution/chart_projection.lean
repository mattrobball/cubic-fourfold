module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.chart_tensor
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.direct_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.module_inverse_image_tensor_pairing_rhs_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear.api.app_tmul

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.MonoidalCategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Sending a pure tensor to the sheaf tensor and applying a morphism on the
second factor yields the pure tensor paired with the image of that factor. -/
theorem projectionPureTensorEvaluation
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    (R : Sheaf J CommRingCat.{1}) (A M N : SheafOfModules.{1} (ringCatSheaf R))
    (f : M ⟶ N) (V : Cᵒᵖ) (a : A.val.obj V) (x : M.val.obj V) :
    (A ◁ f).val.app V ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R))
      A M).app V (a ⊗ₜ[↑(R.obj.obj V)] x)) =
      (moduleTensorBilinearSheafMap R A N).hom.app V (a, f.val.app V x) := by
  have h := congrArg (fun k => k.hom.app V (a,x)) (bilinearSheafMap_naturality R (𝟙 A) f)
  rw [id_tensorHom] at h
  rw [TauCeti.SheafOfModules.forget_μ, TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app]
  exact h

/-- Point evaluation identifies direct image sections and computes the
counit and the canonical projection on pure tensors at any point where direct
image evaluation is bijective on sheaves of sets. -/
theorem projectionPointEquivalences
    {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    {R : Sheaf J CommRingCat.{1}} {S : Sheaf K CommRingCat.{1}}
    (φ : RingedToposMorphism R S) (M : SheafOfModules.{1} (ringCatSheaf R)) {W : C} {U : D}
    (p : (φ.geometric.L.obj
      ((presheafToSheaf J (Type 1)).obj (yoneda.obj W))).obj.obj (op U))
    (hb : ∀ H : Sheaf K (Type 1), Function.Bijective (evaluateDirectImageSection (F := H) φ.geometric p)) :
    let F := moduleDirectImage φ
    letI := moduleDirectImageLaxMonoidal R S φ
    let B := (modulePullback R S φ).obj M
    let adj := modulePullbackDirectImageAdjunction R S φ
    let L := 𝟙_ (SheafOfModules.{1} (ringCatSheaf S))
    let A := F.obj L
    let m := (A ◁ adj.unit.app M) ≫ Functor.LaxMonoidal.μ F L B ≫ F.map (λ_ B).hom
    let u := Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) A M ≫ m.val
    ∃ (e : A.val.obj (op W) ≃+ L.val.obj (op U))
      (v : (F.obj B).val.obj (op W) ≃+ B.val.obj (op U)),
      (∀ x, e x = (adj.counit.app L).val.app (op U) (modulePullbackPointValue φ A p x)) ∧
      ∀ a x, v ((u.app (op W)) (a ⊗ₜ[↑(R.obj.obj (op W))] x)) =
        (show (ringCatSheaf S).obj.obj (op U) from e a) • modulePullbackPointValue φ M p x := by
  intro F B adj L A m u
  let _ := moduleDirectImageLaxMonoidal R S φ
  let ev := fun (N : SheafOfModules.{1} (ringCatSheaf S)) (x : (F.obj N).val.obj (op W)) =>
    show N.val.obj (op U) from evaluateDirectImageSection
      (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{1})).obj N)
      φ.geometric p x
  let e (N : SheafOfModules.{1} (ringCatSheaf S)) : (F.obj N).val.obj (op W) ≃+ N.val.obj (op U) :=
    AddEquiv.ofBijective (AddMonoidHom.mk' (ev N) (evaluateDirectImageSection_linear φ N p).1) (hb _)
  have h (D' : SheafOfModules.{1} (ringCatSheaf R)) (N : SheafOfModules.{1} (ringCatSheaf S))
      (k : (modulePullback R S φ).obj D' ⟶ N) (x : D'.val.obj (op W)) :
      ev N ((adj.homEquiv D' N k).val.app (op W) x) =
        k.val.app (op U) (modulePullbackPointValue φ D' p x) :=
    ((modulePullbackPointValue_app φ D' N k p x).trans
      (congrArg (ev N) (modulePullbackMateOnTypes_homEquiv_section φ D' N k W x))).symm
  refine ⟨e L,e B,?_,?_⟩
  · intro x
    have hh := h A L ((adj.homEquiv A L).symm (𝟙 A)) x
    rw [Equiv.apply_symm_apply, adj.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp] at hh
    exact hh
  · intro a x
    have hu := h M B (𝟙 B) x
    rw [adj.homEquiv_id] at hu
    let g := Functor.LaxMonoidal.μ F L B ≫ F.map (λ_ B).hom
    have ht := projectionPureTensorEvaluation R A M (F.obj B) (adj.unit.app M) (op W) a x
    refine (congrArg (fun z => ev B (g.val.app (op W) z)) ht).trans ?_
    refine (directImageTensorEvaluation φ B p a ((adj.unit.app M).val.app (op W) x)).trans ?_
    exact congrArg (fun z : B.val.obj (op U) =>
       (show (ringCatSheaf S).obj.obj (op U) from ev L a) • z) hu

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))
local notation "R(" X ")" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- On an affine cartesian pair of étale charts the canonical projection
morphism is an isomorphism on the sectionwise tensor before sheafification. -/
theorem projectionTensorChartIso {X Y : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf p V hX hY).obj (op W))
    (hc : ∀ T : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      Function.Bijective (fun a : T ⟶ W => (sectionPairPresheaf p V hX hY).map a.op s))
    (hV : IsAffineEtaleObject V) (hW : IsAffineEtaleObject W)
    (M : SheafOfModules.{1} (O(X))) (hM : M.IsQuasicoherent) :
    let φ := inducedEtaleRingedToposMorphism p hX hY
    let F := moduleDirectImage φ
    letI := moduleDirectImageLaxMonoidal _ _ φ
    let B := (modulePullback _ _ φ).obj M
    let adj := modulePullbackDirectImageAdjunction _ _ φ
    let L := 𝟙_ (SheafOfModules.{1} (O(Y)))
    let A := F.obj L
    let m := (A ◁ adj.unit.app M) ≫ Functor.LaxMonoidal.μ F L B ≫ F.map (λ_ B).hom
    IsIso (((PresheafOfModules.toPresheaf (O(X)).obj).map
      (Functor.LaxMonoidal.μ (SheafOfModules.forget (O(X))) A M ≫ m.val)).app (op V)) := by
  intro φ F B adj L A m
  let _ := moduleDirectImageLaxMonoidal _ _ φ
  let pt := (sectionPairsToEtaleInverseImage hX hY p V).hom.app (op W) s
  obtain ⟨e,v,he,hv⟩ := projectionPointEquivalences φ M pt
    (evaluateDirectImageSection_sectionPair_bijective p hX hY V W s hc)
  let u := Functor.LaxMonoidal.μ (SheafOfModules.forget (O(X))) A M ≫ m.val
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine chartTensorBijectiveOfPure p hX hY V W s hV hW M hM
    (A := A.val.obj (op V)) e ?_ v (u.app (op V)) (map_add (u.app (op V)).hom) ?_
  · intro a x
    have h := he (chartRingSection X V a • x)
    have hs := etaleSectionPullbackPub_smul p hX hY A V W s a x
    rw [etaleSectionPullbackPub_eq_pointValue, etaleSectionPullbackPub_eq_pointValue] at hs
    refine h.trans ?_
    rw [hs]
    exact (map_smul ((adj.counit.app L).val.app (op W)).hom
      (chartRingSection Y W (globalFunctionsMap s.1.hom a)) _).trans
      (congrArg (fun z => chartRingSection Y W (globalFunctionsMap s.1.hom a) • z)
        (he x).symm)
  · intro a x
    rw [etaleSectionPullbackPub_eq_pointValue]
    exact hv a x

end HodgeAtoms
