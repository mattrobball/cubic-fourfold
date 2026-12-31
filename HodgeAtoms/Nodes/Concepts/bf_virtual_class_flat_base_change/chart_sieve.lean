module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame


public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_frame_splitting
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.site_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etaleSchemeChartPullbackSliceIsoGeneral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}


open DerivedCategory (Q)

/-- On a chart trivializing the terms, a derived map from their termwise
pullback to a single module admits a cochain representative locally. -/
theorem exists_chartChainMapSieve (hX : IsDeligneMumford X)
    {M N : Mod(X.toSchPseudofunctor)} (d : M ⟶ N) (c : RelativeConeEmbeddingChart p)
    (hfree : Stacks.SheafOfModules.IsFiniteFree
      ((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over (normalSheafChartEtaleObject c).object)
      (M.over (normalSheafChartEtaleObject c).object) ∧
    Stacks.SheafOfModules.IsFiniteFree
      ((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over (normalSheafChartEtaleObject c).object)
      (N.over (normalSheafChartEtaleObject c).object))
    (B : Mod((schemeStack c.U).toSchPseudofunctor)) :
    let Z := (normalSheafChartEtaleObject c).object
    let R := structureSheafCommRing X.toSchPseudofunctor
    let RU := structureSheafCommRing (schemeStack c.U).toSchPseudofunctor
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
    let η := inducedEtaleRingedToposMorphism c.toSource hX hU
    let F := Sheaf.modulePullback R RU η
    letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
    let P := (F.mapHomologicalComplex (.up ℤ)).obj
      (double (i₀ := -1) (i₁ := 0) d (by decide))
    let T := (CochainComplex.singleFunctor _ (-1)).obj B
    ∀ χ : Q.obj P ⟶ Q.obj T,
    ∃ W : Sieve Z, W ∈ etaleTopology X.toSchPseudofunctor Z ∧
      ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : V ⟶ Z), W f →
      ∀ {D : Type 2} [Category.{1} D] [Abelian D] [HasDerivedCategory.{1} D]
        (G : Mod((schemeStack c.U).toSchPseudofunctor) ⥤ D) [G.Additive]
        {LG : DerivedCategory Mod((schemeStack c.U).toSchPseudofunctor) ⥤ DerivedCategory D}
        (b : Q ⋙ LG ⟶ G.mapHomologicalComplex (.up ℤ) ⋙ Q)
        (H : SheafOfModules.{1} ((ringCatSheaf R).over V) ⥤ D) [H.IsEquivalence],
        ((normalChartSliceModules hX Z ⋙ G) ≅ (SheafOfModules.overMap (ringCatSheaf R) f ⋙ H)) →
        ∃ v : (G.mapHomologicalComplex (.up ℤ)).obj P ⟶ (G.mapHomologicalComplex (.up ℤ)).obj T,
          LG.map χ ≫ b.app T = b.app P ≫ Q.map v := by
  intro Z R RU hU η F P T χ
  let : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  let E : SheafOfModules.{1} ((ringCatSheaf R).over Z) ⥤ Mod((schemeStack c.U).toSchPseudofunctor) := normalChartSliceModules hX Z
  let : E.IsEquivalence := normalChartSliceModules_isEquivalence X hX Z
  let : E.Additive := E.additive_of_preserves_binary_products
  obtain ⟨e⟩ := etaleSchemeChartPullbackSliceIsoGeneral hX c.toSource c.etale
  let K := double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)
  let res := SheafOfModules.overFunctor (ringCatSheaf R) Z
  let : res.Additive := ⟨by intros; rfl⟩
  change F ≅ res ⋙ E at e
  let i := (NatIso.mapHomologicalComplex e.symm (.up ℤ)).app K
  let L := (CochainComplex.singleFunctor _ (-1)).obj (E.objPreimage B)
  let j : (E.mapHomologicalComplex (.up ℤ)).obj L ≅ T :=
    (singleMapHomologicalComplex E (ComplexShape.up ℤ) (-1)).app _ ≪≫
      (CochainComplex.singleFunctor _ (-1)).mapIso (E.objObjPreimageIso B)
  let : HasDerivedCategory (SheafOfModules.{1} ((ringCatSheaf R).over Z)) :=
    HasDerivedCategory.standard _
  obtain ⟨W, hw, h⟩ := exists_localChainMapAfterPullback (R := R) Z E
    (strictlyPerfect_of_finiteFree_double d Z hfree.1 hfree.2) i j χ
  refine ⟨W, hw, ?_⟩
  intro V f hf D _ _ _ G _ LG b H _ a
  let : H.Additive := H.additive_of_preserves_binary_products
  exact h f hf G b H a

end HodgeAtoms.Stack
