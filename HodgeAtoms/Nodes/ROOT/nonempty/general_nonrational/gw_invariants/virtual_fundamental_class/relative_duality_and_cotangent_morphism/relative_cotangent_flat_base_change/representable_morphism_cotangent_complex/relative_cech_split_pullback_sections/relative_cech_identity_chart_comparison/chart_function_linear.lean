module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.sectionPairRingEvaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.etale_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import StacksFrontier.AlgebraicGeometry.Spaces.Pushouts.ThickeningPushoutModuleCharts
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

set_option autoImplicit false

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Evaluating the unit of module pullback at a generalized point gives the
point value of the pulled back section. -/
theorem genEval_unit_eq_pointValue
    {C D₁ : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D₁]
    {J₁ : GrothendieckTopology C} {K₁ : GrothendieckTopology D₁}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify K₁ AddCommGrpCat.{u + 1}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R : Sheaf J₁ CommRingCat.{u + 1}} {S : Sheaf K₁ CommRingCat.{u + 1}}
    (φ : Sheaf.RingedToposMorphism R S)
    (Z : SheafOfModules.{u + 1} (ringCatSheaf R)) (V : C) (Q : D₁)
    (s : (φ.geometric.L.obj ((presheafToSheaf J₁ (Type (u + 1))).obj
      (yoneda.obj V))).obj.obj (op Q)) (x : ↥(Z.val.obj (op V))) :
    genEval φ ((Sheaf.modulePullbackDirectImageAdjunction.{u + 1} R S φ).unit.app Z) V Q s x =
      modulePullbackPointValue φ Z s x := by
  rw [modulePullbackPointValue_eq, genEval_apply, modulePullbackUnitOnTypes_apply]
  have heq : eqToHom (Functor.congr_obj (Sheaf.moduleDirectImage_comp_underlying φ)
        ((Sheaf.modulePullback R S φ).obj Z)) =
      (eqToIso (Sheaf.moduleDirectImage_comp_underlying φ)).hom.app
        ((Sheaf.modulePullback R S φ).obj Z) := by
    rw [eqToIso.hom, eqToHom_app]
  rw [heq]
  generalize (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J₁ (forget AddCommGrpCat.{u + 1})).map
      ((Sheaf.modulePullbackDirectImageAdjunction.{u + 1} R S φ).unit.app Z) ≫
    (eqToIso (Sheaf.moduleDirectImage_comp_underlying φ)).hom.app
      ((Sheaf.modulePullback R S φ).obj Z) = m
  have h := evaluateDirectImageSection_transpose φ.geometric
    ((φ.geometric.adj.homEquiv _ _).symm m) s x
  rw [Equiv.apply_symm_apply] at h
  refine Eq.trans ?_ h.symm
  change ((φ.geometric.adj.homEquiv _ _).symm
    (((sheafificationAdjunction J₁ (Type (u + 1))).homEquiv _ _).symm
      (yonedaEquiv.symm (m.hom.app (op V) x)))).hom.app (op Q) s = _
  have e : yonedaEquiv.symm (m.hom.app (op V) x) =
      yonedaEquiv.symm x ≫ (sheafToPresheaf J₁ _).map m :=
    (yonedaEquiv_symm_naturality_right V ((sheafToPresheaf J₁ _).map m) x).symm
  rw [e, Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_naturality_left_symm]

/-- A section pair of a map of algebraic spaces gives a commuting square of space maps. -/
theorem slicePair_square {A B : Spaces.AlgSpace.{u}} (q : A ⟶ B)
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor)
    (T : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor)
    (t : (sectionPairPresheaf (X := ofAlgSpace B) (X' := ofAlgSpace A) (Pseudofunctor.ofPresheafMap q.hom) V
      (algebraicSpace_isDeligneMumford B) (algebraicSpace_isDeligneMumford A)).obj (op T)) :
    t.1 ≫ sliceMap V = sliceMap T ≫ q := by
  apply InducedCategory.hom_ext
  ext Q x
  exact hom_eq B.obj (T := Q.unop)
    ((t.2.hom.as.app ⟨Q⟩).toNatTrans.app (ULift.up (Discrete.mk x)))

/-- The class of a global function of an étale chart in the structure sheaf. -/
noncomputable def chartRingSection (X : StackInGroupoids.{u})
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (g : globalFunctions V.V.obj) :
    (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op V) :=
  (toSheafify (etaleTopology X.toSchPseudofunctor)
    (structurePresheaf X.toSchPseudofunctor)).app (op V) g

theorem chartRingSection_eq (X : StackInGroupoids.{u})
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (g : globalFunctions V.V.obj) :
    chartRingSection X V g = (toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor)).app (op V) g := by
  rw [chartRingSection]

variable {X X' : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X' X)
  (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
  (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))

/-- The pullback of a section along a section pair is its value at the corresponding
point of the inverse image. -/
theorem etaleSectionPullbackPub_eq_pointValue
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (s : (sectionPairPresheaf φ V hX hX').obj (op W)) (x : ↥(M.val.obj (op V))) :
    etaleSectionPullbackPub φ hX hX' M V W s x =
      modulePullbackPointValue (inducedEtaleRingedToposMorphism φ hX hX') M
        ((sectionPairsToEtaleInverseImage hX hX' φ V).hom.app (op W) s) x := by
  rw [etaleSectionPullback_apply, ← genEval_at_sectionPair, genEval_unit_eq_pointValue]

/-- Pullback of sections along a section pair is additive. -/
theorem etaleSectionPullbackPub_add
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (s : (sectionPairPresheaf φ V hX hX').obj (op W)) (x y : ↥(M.val.obj (op V))) :
    etaleSectionPullbackPub φ hX hX' M V W s (x + y) =
      etaleSectionPullbackPub φ hX hX' M V W s x + etaleSectionPullbackPub φ hX hX' M V W s y := by
  rw [etaleSectionPullbackPub_eq_pointValue, etaleSectionPullbackPub_eq_pointValue,
    etaleSectionPullbackPub_eq_pointValue]
  exact (modulePullbackPointValue_linear _ M _).1 x y

/-- Pullback of sections along a section pair is linear along pullback of functions. -/
theorem etaleSectionPullbackPub_smul
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (s : (sectionPairPresheaf φ V hX hX').obj (op W)) (g : globalFunctions V.V.obj)
    (x : ↥(M.val.obj (op V))) :
    etaleSectionPullbackPub φ hX hX' M V W s (chartRingSection X V g • x) =
      chartRingSection X' W (globalFunctionsMap s.1.hom g) •
        etaleSectionPullbackPub φ hX hX' M V W s x := by
  rw [etaleSectionPullbackPub_eq_pointValue, etaleSectionPullbackPub_eq_pointValue]
  refine ((modulePullbackPointValue_linear _ M _).2 _ x).trans ?_
  refine congrArg (· • _) ?_
  rw [chartRingSection_eq, chartRingSection_eq]
  exact (sectionPairRingEvaluation φ hX hX').2 V W s g

/-- A global function of an algebraic space as a section of the structure sheaf over the
identity chart. -/
noncomputable def chartFunction (A : Spaces.AlgSpace.{u}) (g : globalFunctions A.obj) :
    (ringCatSheaf (spRing A)).obj.obj (op (identityChart A)) :=
  chartRingSection (ofAlgSpace A) (identityChart A)
    (globalFunctionsMap (sliceMap (identityChart A)).hom g)

theorem chartFunction_eq (A : Spaces.AlgSpace.{u}) (g : globalFunctions A.obj) :
    chartFunction A g = chartRingSection (ofAlgSpace A) (identityChart A)
      (globalFunctionsMap (sliceMap (identityChart A)).hom g) := by
  rw [chartFunction]

/-- Pullback of functions along two sides of a commuting square of space maps. -/
private theorem globalFunctionsMap_square {A B C E : Spaces.AlgSpace.{u}} {a : A ⟶ B} {b : B ⟶ E}
    {c : A ⟶ C} {d : C ⟶ E} (h : a ≫ b = c ≫ d) (g : globalFunctions E.obj) :
    globalFunctionsMap a.hom (globalFunctionsMap b.hom g) =
      globalFunctionsMap c.hom (globalFunctionsMap d.hom g) := by
  rw [globalFunctionsMap_comp_apply, globalFunctionsMap_comp_apply]
  exact congrArg (fun k => globalFunctionsMap k g) (congrArg InducedCategory.Hom.hom h)

theorem spSectionPullback_add {A B : Spaces.AlgSpace.{u}} (q : A ⟶ B)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))) (z w : chartSections N) :
    spSectionPullback q (z + w) = spSectionPullback q z + spSectionPullback q w := by
  rw [spSectionPullback_eq_etaleSectionPullback, spSectionPullback_eq_etaleSectionPullback,
    spSectionPullback_eq_etaleSectionPullback]
  exact etaleSectionPullbackPub_add (X := ofAlgSpace B) (X' := ofAlgSpace A)
    (Pseudofunctor.ofPresheafMap q.hom) (algebraicSpace_isDeligneMumford B)
    (algebraicSpace_isDeligneMumford A) N (identityChart B) (identityChart A)
    (spSectionPair q) z w

/-- Chart pullback is linear along pullback of functions. -/
theorem spSectionPullback_smul {A B : Spaces.AlgSpace.{u}} (q : A ⟶ B)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))) (g : globalFunctions B.obj)
    (z : chartSections N) :
    spSectionPullback q (chartFunction B g • z) =
      chartFunction A (globalFunctionsMap q.hom g) • spSectionPullback q z := by
  have h := etaleSectionPullbackPub_smul (X := ofAlgSpace B) (X' := ofAlgSpace A)
    (Pseudofunctor.ofPresheafMap q.hom) (algebraicSpace_isDeligneMumford B)
    (algebraicSpace_isDeligneMumford A) N (identityChart B) (identityChart A)
    (spSectionPair q) (globalFunctionsMap (sliceMap (identityChart B)).hom g) z
  rw [globalFunctionsMap_square (slicePair_square q (identityChart B) (identityChart A)
    (spSectionPair q)) g] at h
  rw [spSectionPullback_eq_etaleSectionPullback, spSectionPullback_eq_etaleSectionPullback,
    chartFunction_eq, chartFunction_eq]
  exact h

theorem spPull_add {W A B : Spaces.AlgSpace.{u}}
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (q : A ⟶ B) {r : B ⟶ W} {qr : A ⟶ W} (h : q ≫ r = qr)
    (z w : chartSections ((spModPb r).obj N)) :
    spPull N q h (z + w) = spPull N q h z + spPull N q h w := by
  rw [spPull_eq, spPull_eq, spPull_eq, spSectionPullback_add, map_add, map_add]

/-- Pullback of chart sections along a map of spaces is linear along pullback of functions. -/
theorem spPull_smul {W A B : Spaces.AlgSpace.{u}}
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (q : A ⟶ B) {r : B ⟶ W} {qr : A ⟶ W} (h : q ≫ r = qr) (g : globalFunctions B.obj)
    (z : chartSections ((spModPb r).obj N)) :
    spPull N q h (chartFunction B g • z) =
      chartFunction A (globalFunctionsMap q.hom g) • spPull N q h z := by
  rw [spPull_eq, spPull_eq, spSectionPullback_smul]
  exact (congrArg _ ((((spCompIso q r).inv.app N).val.app (op (identityChart A))).hom.map_smul
    _ _)).trans ((((spCongr h).hom.app N).val.app (op (identityChart A))).hom.map_smul _ _)

theorem spPull_sum {W A B : Spaces.AlgSpace.{u}}
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (q : A ⟶ B) {r : B ⟶ W} {qr : A ⟶ W} (h : q ≫ r = qr) {ι : Type*} (s : Finset ι)
    (z : ι → chartSections ((spModPb r).obj N)) :
    spPull N q h (∑ i ∈ s, z i) = ∑ i ∈ s, spPull N q h (z i) :=
  map_sum (AddMonoidHom.mk' (fun w => spPull N q h w) (spPull_add N q h)) z s

end HodgeAtoms.Stack
