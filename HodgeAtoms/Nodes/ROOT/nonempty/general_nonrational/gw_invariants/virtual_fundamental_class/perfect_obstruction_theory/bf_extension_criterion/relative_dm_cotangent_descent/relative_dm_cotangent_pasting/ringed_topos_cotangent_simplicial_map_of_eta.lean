module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.ringedToposCotangentSimplicialMap_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageMapOfEta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageMapOfEta.api
import StacksFrontier.CategoryTheory.Adjunction.TransposeConjugate

/-! # The cotangent simplicial map along a map of inverse images

Step 1c of assessment #1042 for `homotopy_projection_counit_base_change`: for a
ring-compatible map `η` of inverse images from `π` to `σ`, the simplicial
cotangent map at `π` is the simplicial cotangent map at `σ` followed by the
module-direct-image map induced by `η`, provided the pulled-back ring sections
at points transported along `η` agree. The key evaluation lemma is the
non-invertible form of evaluation across a geometric-morphism isomorphism. -/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Evaluation at a point of a section transported by the conjugate of a map
`η` of inverse images equals evaluation at the transported point. -/
theorem evaluateDirectImageSection_conjugate
    {g g' : GeometricMorphism J K} (η : g.L ⟶ g'.L)
    {F : Sheaf K (Type w)} {V : C} {U : D}
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (s : (g'.R.obj F).obj.obj (op V)) :
    evaluateDirectImageSection g p
        (((conjugateEquiv g'.adj g.adj η).app F).hom.app (op V) s) =
      evaluateDirectImageSection g'
        ((η.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).hom.app
          (op U) p) s := by
  have hmate : η.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V)) ≫
        (g'.adj.homEquiv _ _).symm
          (((CategoryTheory.sheafificationAdjunction J (Type w)).homEquiv _ _).symm
            (yonedaEquiv.symm s)) =
      (g.adj.homEquiv _ _).symm
        ((((CategoryTheory.sheafificationAdjunction J (Type w)).homEquiv _ _).symm
            (yonedaEquiv.symm s)) ≫ (conjugateEquiv g'.adj g.adj η).app F) := by
    apply ((g.adj.homEquiv _ _).injective)
    rw [Equiv.apply_symm_apply, ← Stacks.CategoryTheory.homEquiv_comp_conjugateEquiv,
      Equiv.apply_symm_apply]
  have hnat : ((CategoryTheory.sheafificationAdjunction J (Type w)).homEquiv _ _).symm
        (yonedaEquiv.symm (((conjugateEquiv g'.adj g.adj η).app F).hom.app (op V) s)) =
      (((CategoryTheory.sheafificationAdjunction J (Type w)).homEquiv _ _).symm
          (yonedaEquiv.symm s)) ≫ (conjugateEquiv g'.adj g.adj η).app F := by
    rw [← yonedaEquiv_symm_naturality_right]
    exact (CategoryTheory.sheafificationAdjunction J (Type w)).homEquiv_naturality_right_symm
      (yonedaEquiv.symm s) ((conjugateEquiv g'.adj g.adj η).app F)
  show ((g.adj.homEquiv _ _).symm
        (((CategoryTheory.sheafificationAdjunction J (Type w)).homEquiv _ _).symm
          (yonedaEquiv.symm (((conjugateEquiv g'.adj g.adj η).app F).hom.app
            (op V) s)))).hom.app (op U) p =
      ((g'.adj.homEquiv _ _).symm
        (((CategoryTheory.sheafificationAdjunction J (Type w)).homEquiv _ _).symm
          (yonedaEquiv.symm s))).hom.app (op U)
        ((η.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).hom.app
          (op U) p)
  rw [hnat, ← hmate]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]

variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Evaluation of a section of a module direct image transported by the map
induced by `η` equals evaluation of the original section at the point
transported along `η`. -/
theorem evaluateDirectImageSection_moduleDirectImageMapOfEta
    {f f' : RingedToposMorphism R S} (η : f.geometric.L ⟶ f'.geometric.L)
    (hη : (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f'.geometric).homEquiv R S
          f'.structureMap) ≫
      (conjugateEquiv f'.geometric.adj f.geometric.adj η).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
          f.structureMap))
    (M : SheafOfModules.{w} (ringCatSheaf S)) {V : C} {U : D}
    (p : (f.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj
      (op U))
    (s : ((moduleDirectImage f').obj M).val.obj (op V)) :
    evaluateDirectImageSection f.geometric p
        (((moduleDirectImageMapOfEta η hη).app M).val.app (op V) s) =
      evaluateDirectImageSection f'.geometric
        ((η.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).hom.app
          (op U) p) s := by
  have hsec : (((moduleDirectImageMapOfEta η hη).app M).val.app (op V) s) =
      ((conjugateEquiv f'.geometric.adj f.geometric.adj η).app
        ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).obj M)).hom.app (op V) s :=
    ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app
        (congrArg InducedCategory.Hom.hom
          (moduleDirectImageMapOfEta_app_underlying η hη M)) (op V)) s
  rw [hsec]
  exact evaluateDirectImageSection_conjugate η p s

variable {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}

/-- The cotangent simplicial map at `π` is the cotangent simplicial map at `σ`
followed by the module-direct-image map induced by a ring-compatible map `η`
of inverse images from `π` to `σ`, when the pulled-back ring sections at
points transported along `η` agree with those at the original points, for both
the coefficient map and the structure map. -/
theorem cotangentSimplicialMap_comp_moduleDirectImageMapOfEta
    {φ : A ⟶ B} {φ' : A' ⟶ B'} {π σ : RingedToposMorphism B B'}
    (η : π.geometric.L ⟶ σ.geometric.L)
    (hη : (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction σ.geometric).homEquiv B B'
          σ.structureMap) ≫
      (conjugateEquiv σ.geometric.adj π.geometric.adj η).app
        ((sheafCompose K (forget CommRingCat.{w})).obj B') =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction π.geometric).homEquiv B B'
          π.structureMap))
    (aπ : (Sheaf.ringedInverseImage π.geometric).obj A ⟶ A')
    (aσ : (Sheaf.ringedInverseImage σ.geometric).obj A ⟶ A')
    (commπ : (Sheaf.ringedInverseImage π.geometric).map φ ≫ π.structureMap =
      aπ ≫ φ')
    (commσ : (Sheaf.ringedInverseImage σ.geometric).map φ ≫ σ.structureMap =
      aσ ≫ φ')
    (hα : ∀ {V : C} {U : D}
      (p : (π.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj
        (op U)),
      cotangentPulledBackRingSections σ.geometric aσ
          ((η.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).hom.app
            (op U) p) =
        cotangentPulledBackRingSections π.geometric aπ p)
    (hβ : ∀ {V : C} {U : D}
      (p : (π.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj
        (op U)),
      cotangentPulledBackRingSections σ.geometric σ.structureMap
          ((η.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).hom.app
            (op U) p) =
        cotangentPulledBackRingSections π.geometric π.structureMap p) :
    (ringedToposCotangentSimplicialMap_exists φ φ' π aπ commπ).choose =
      (ringedToposCotangentSimplicialMap_exists φ φ' σ aσ commσ).choose ≫
        Functor.whiskerLeft (cotangentSimplicialModuleOfSheafMap φ')
          (moduleDirectImageMapOfEta η hη) := by
  have hkπ := (ringedToposCotangentSimplicialMap_exists φ φ' π aπ commπ).choose_spec.1
  have hkσ := (ringedToposCotangentSimplicialMap_exists φ φ' σ aσ commσ).choose_spec.1
  refine (ringedToposCotangentSimplicialMap_exists φ φ' π aπ commπ).unique hkπ ?_
  intro n V U p x
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  trans evaluateDirectImageSection σ.geometric
      ((η.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).hom.app (op U) p)
      ((((ringedToposCotangentSimplicialMap_exists φ φ' σ aσ commσ).choose).app
        (op (SimplexCategory.mk n))).val.app (op V) (cotangentSheafGenerator φ n V x))
  · refine Eq.trans ?_ (evaluateDirectImageSection_moduleDirectImageMapOfEta η hη _ p _)
    rfl
  · refine Eq.trans (hkσ n V U
      ((η.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).hom.app (op U) p) x) ?_
    rw [hα p, hβ p]

end HodgeAtoms.Stack
