module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_iso
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.transfer_generator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_coherence_public.ringedToposTotalLeftPullback_coherence
import StacksFrontier.CategoryTheory.Adjunction.LeftAdjointCompIsoHomEquiv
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
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]

open AlgebraicTopology
/-- Under an adjunction whose right adjoint is isomorphic to the identity, the transpose factors through the induced left adjoint identity isomorphism. -/
@[blueprint "HodgeAtoms.Stack.towerIdentityMate"]
theorem towerIdentityMate {V : Type*} [Category V]
    {F G : V ⥤ V} (adj : F ⊣ G) (E : G ≅ 𝟭 V) (H : F ≅ 𝟭 V) (h : H = adj.leftAdjointIdIso E) {X Y : V} (k : X ⟶ G.obj Y) :
    (adj.homEquiv X Y).symm k =
      H.hom.app X ≫ k ≫ E.hom.app Y := by
  subst H
  apply (adj.homEquiv X Y).injective
  rw [Equiv.apply_symm_apply, adj.homEquiv_naturality_right]
  erw [Stacks.CategoryTheory.Adjunction.homEquiv_leftAdjointIdIso_hom_app adj E X]
  refine Eq.trans ?_ (E.inv.naturality (k ≫ E.hom.app Y))
  change k = (k ≫ E.hom.app Y) ≫ E.inv.app Y
  rw [Category.assoc, E.hom_inv_id_app, Category.comp_id]

/-- The derived cochain comparison along the identity followed by the ordinary pullback identity gives the total pullback identity. -/
@[blueprint "HodgeAtoms.Stack.towerIdentityCounit"]
theorem towerIdentityCounit (R : Sheaf K CommRingCat.{w})
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    (K₁ : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    let e := RingedToposMorphism.id R
    let hI := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := R) e
    letI := hI.choose
    letI := hI.choose_spec
    let G := modulePullbackIdIso R
    let q := (NatIso.mapHomologicalComplex G (ComplexShape.up ℤ)).hom.app K₁ ≫
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).hom.app K₁
    (ringedToposPullbackCochainComparison R R e).app K₁ ≫ DerivedCategory.Q.map q =
      (totalPullbackIdentityComparison.{w} R).hom.app (DerivedCategory.Q.obj K₁) := by
  intro e hI G q
  letI := hI.choose
  letI := hI.choose_spec
  let F := modulePullback R R e
  rw [ringedToposPullbackCochainComparison_app]
  have hQh : DerivedCategory.Qh.map
        ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K₁) =
      𝟙 (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁))) :=
    (congrArg DerivedCategory.Qh.map
      (show (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K₁ = 𝟙 _ from rfl)).trans
      (DerivedCategory.Qh.map_id _)
  erw [hQh]
  let W := SheafOfModules.{w} (ringCatSheaf R)
  let i := DerivedCategory.quotientCompQhIso W
  let T := ringedToposTotalLeftPullback R R e
  let u := (totalPullbackIdentityComparison.{w} R).hom
  have hn : T.map (i.inv.app K₁) ≫ u.app _ ≫ i.hom.app K₁ = u.app _ := by
    erw [← Category.assoc, u.naturality (i.inv.app K₁)]
    change (u.app _ ≫ i.inv.app K₁) ≫ i.hom.app K₁ = _
    erw [Category.assoc, i.inv_hom_id_app, Category.comp_id]
  erw [Category.id_comp, Category.assoc, Category.assoc,
    ← DerivedCategory.quotientCompQhIso_hom_naturality q]
  erw [← Category.assoc _ _ (i.hom.app K₁), totalPullbackIdentityComparison_counit R K₁]
  exact hn

/-- In the identity-site cotangent transfer the cochain map is the ordinary pullback comparison followed by the realization of the underlying simplicial map. -/
@[blueprint "HodgeAtoms.Stack.towerIdentityCochain"]
theorem towerIdentityCochain {P A' : Sheaf K CommRingCat.{w}}
    (r : P ⟶ R) (s : A' ⟶ R) :
    let e := RingedToposMorphism.id R
    let hI := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := R) e
    letI := hI.choose
    letI := hI.choose_spec
    ∀ (d : (ringedInverseImage e.geometric).obj P ⟶ A')
      (hd : (ringedInverseImage e.geometric).map r ≫ e.structureMap = d ≫ s),
    let j := (ringedToposCotangentSimplicialMap_exists r s e d hd).choose ≫
      Functor.whiskerLeft (cotangentSimplicialModuleOfSheafMap s) (moduleDirectImageIdIso R).hom
    let K₁ := cotangentCochainComplexOfSheafMap.{w} r
    let G := modulePullbackIdIso R
    let q := (NatIso.mapHomologicalComplex G (ComplexShape.up ℤ)).hom.app K₁ ≫
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).hom.app K₁
    cotangentTransferComplexMap r s e d hd = q ≫
      (ComplexShape.embeddingDownNat.extendFunctor _).map
        ((alternatingFaceMapComplex _).map j) := by
  intro e hI d hd j K₁ G q
  letI := hI.choose
  letI := hI.choose_spec
  let F := modulePullback R R e
  let adj := modulePullbackDirectImageAdjunction R R e
  let E := moduleDirectImageIdIso R
  let X := cotangentSimplicialModuleOfSheafMap r
  let Y := cotangentSimplicialModuleOfSheafMap s
  let k := (ringedToposCotangentSimplicialMap_exists r s e d hd).choose
  let m := (ComplexShape.embeddingDownNat.extendFunctor _).map
    ((alternatingFaceMapComplex _).map j)
  have hv {M N : SheafOfModules.{w} (ringCatSheaf R)} (u : M ⟶ (moduleDirectImage e).obj N) :
      (adj.homEquiv M N).symm u = G.hom.app M ≫ u ≫ E.hom.app N := by
    exact towerIdentityMate (V := SheafOfModules.{w} (ringCatSheaf R))
      (F := F) (G := moduleDirectImage e) adj E G (modulePullbackIdIso_def R) (X := M) (Y := N) u
  apply HomologicalComplex.Hom.ext
  funext n
  by_cases hn : ∃ i, ComplexShape.embeddingDownNat.f i = n
  · obtain ⟨i, rfl⟩ := hn
    rw [ComplexShape.embeddingDownNat_f, cotangentTransferComplexMap_degree]
    let L := (alternatingFaceMapComplex _).obj X
    let L' := (alternatingFaceMapComplex _).obj Y
    let u := L.extendXIso ComplexShape.embeddingDownNat (ComplexShape.embeddingDownNat_f i)
    let v := L'.extendXIso ComplexShape.embeddingDownNat (ComplexShape.embeddingDownNat_f i)
    change F.map u.hom ≫ (adj.homEquiv _ _).symm (k.app (op (SimplexCategory.mk i))) ≫ v.inv =
      (G.hom.app _ ≫ 𝟙 _) ≫ m.f (-(i : ℤ))
    have hmf : m.f (-(i : ℤ)) = u.hom ≫ j.app (op (SimplexCategory.mk i)) ≫ v.inv := by
      exact HomologicalComplex.extendMap_f ((alternatingFaceMapComplex _).map j)
        ComplexShape.embeddingDownNat (ComplexShape.embeddingDownNat_f i)
    have hk : (adj.homEquiv _ _).symm (k.app (op (SimplexCategory.mk i))) =
        G.hom.app _ ≫ j.app (op (SimplexCategory.mk i)) :=
      hv (M := X.obj _) (N := Y.obj _) _
    erw [hk, hmf, Category.comp_id, Category.assoc, ← Category.assoc (F.map u.hom),
      G.hom.naturality u.hom, Category.assoc]
    all_goals rfl
  · exact (HomologicalComplex.isZero_extend_X ((alternatingFaceMapComplex _).obj Y)
      ComplexShape.embeddingDownNat n (not_exists.mp hn)).eq_of_tgt _ _

/-- The cotangent map over the identity site, transported by the total pullback identity comparison, is the realization of the simplicial map followed by the direct image identity. -/
@[blueprint "HodgeAtoms.Stack.towerIdentityTransfer"]
theorem towerIdentityTransfer {P A' : Sheaf K CommRingCat.{w}}
    (r : P ⟶ R) (s : A' ⟶ R) :
    let e := RingedToposMorphism.id R
    let hI := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := R) e
    letI := hI.choose
    letI := hI.choose_spec
    ∀ (d : (ringedInverseImage e.geometric).obj P ⟶ A')
      (hd : (ringedInverseImage e.geometric).map r ≫ e.structureMap = d ≫ s),
    let j := (ringedToposCotangentSimplicialMap_exists r s e d hd).choose ≫
      Functor.whiskerLeft (cotangentSimplicialModuleOfSheafMap s) (moduleDirectImageIdIso R).hom
    (totalPullbackIdentityComparison.{w} R).inv.app _ ≫ ringedToposCotangentMap r s e d hd =
      DerivedCategory.Q.map ((ComplexShape.embeddingDownNat.extendFunctor _).map
        ((alternatingFaceMapComplex _).map j)) := by
  intro e hI d hd j
  letI := hI.choose
  letI := hI.choose_spec
  let F := modulePullback R R e
  let adj := modulePullbackDirectImageAdjunction R R e
  let E := moduleDirectImageIdIso R
  let G := modulePullbackIdIso R
  let X := cotangentSimplicialModuleOfSheafMap r
  let Y := cotangentSimplicialModuleOfSheafMap s
  let K₁ := cotangentCochainComplexOfSheafMap.{w} r
  let k := (ringedToposCotangentSimplicialMap_exists r s e d hd).choose
  let m := (ComplexShape.embeddingDownNat.extendFunctor _).map
    ((alternatingFaceMapComplex _).map j)
  let q := (NatIso.mapHomologicalComplex G (ComplexShape.up ℤ)).hom.app K₁ ≫
    (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).hom.app K₁
  have hm : cotangentTransferComplexMap r s e d hd = q ≫ m :=
    towerIdentityCochain r s d hd
  have hu := towerIdentityCounit R K₁
  rw [ringedToposCotangentMap_eq_transferMap, hm, Functor.map_comp, ← Category.assoc
    ((ringedToposPullbackCochainComparison R R e).app _), hu]
  rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

end HodgeAtoms.Stack
