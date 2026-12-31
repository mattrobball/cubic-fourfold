module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.CohomologyOfModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_etale_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.TruncationTowerConvergence
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.GlobalSectionsTerminalObject
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.ExtFromUnit
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.ModuleCohomologyAbelianComparison
import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegreeExt
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

/-- The identity étale chart `T → h_T` is a terminal object in the small étale site of
`schemeStack T`. -/
def schemeStackIdIsTerminal (T : Scheme.{u}) :
    Limits.IsTerminal (schemeEtaleObj T (𝟙 T)) := by
  have hgen : ∀ (W : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor)
      (hV : W.V = AlgSpace.ofScheme.obj T),
      HEq W.v (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor) →
      Limits.IsTerminal W := by
    rintro ⟨V, v, his⟩ hV hv
    dsimp at hV hv
    subst hV
    have hv' : v = Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor :=
      eq_of_heq hv
    subst hv'
    let top : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj T, Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor, his⟩
    let toTop : ∀ U : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor,
        EtaleSiteHom U top := fun U =>
      let φ : U.V ⟶ AlgSpace.ofScheme.obj T := ObjectProperty.homMk (homOfStrongTrans U.v)
      have hφeq : Pseudofunctor.ofPresheafMap φ.hom = U.v := by
        apply strongTrans_eq_of_pt
        intro B x
        rfl
      { φ := φ
        iso := @eqToIso ((ofAlgSpace U.V).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
            _ U.v (Pseudofunctor.ofPresheafMap φ.hom) hφeq.symm ≪≫
          (Pseudofunctor.StrongTrans.rightUnitor (Pseudofunctor.ofPresheafMap φ.hom)).symm }
    refine Limits.IsTerminal.ofUniqueHom toTop fun U f => ?_
    generalize toTop U = g
    have hiso : @Iso ((ofAlgSpace U.V).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) _
        (Pseudofunctor.ofPresheafMap f.φ.hom) (Pseudofunctor.ofPresheafMap g.φ.hom) :=
      (Pseudofunctor.StrongTrans.rightUnitor _).symm ≪≫ f.iso.symm ≪≫ g.iso ≪≫
        Pseudofunctor.StrongTrans.rightUnitor _
    have hφhom : f.φ.hom = g.φ.hom :=
      Pseudofunctor.eq_of_ofPresheafMap_modification hiso.hom.as
    rcases f with ⟨⟨φ₁⟩, iso₁⟩
    rcases g with ⟨⟨φ₂⟩, iso₂⟩
    dsimp at hφhom
    subst hφhom
    congr 1
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro B
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _
  exact hgen (schemeEtaleObj T (𝟙 T))
    (schemeEtaleComparisonFunctor_obj_V T (Scheme.Etale.mk (𝟙 T)))
    (heq_of_eq (schemeEtaleComparisonFunctor_id_obj_v T))

/-- Higher global module cohomology of a quasi-coherent module on the small étale site of the
scheme stack of an affine scheme vanishes. -/
theorem isZero_cohomologyFunctor_schemeStack_of_isAffine (T : Scheme.{u}) [IsAffine T]
    (F : DifferentialStackModules (schemeStack T))
    (hF : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) F)
    (p : ℕ) (hp : 0 < p) :
    Limits.IsZero ((Stacks.Cohomology.SiteModules.cohomologyFunctor
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) p).obj F) := by
  let R := ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
  let top := schemeEtaleObj T (𝟙 T)
  have hAff : IsAffineEtaleObject top :=
    (isAffineEtaleObject_iff top).mpr
      ⟨T, inferInstance, ⟨eqToIso (schemeEtaleComparisonFunctor_obj_V T (Scheme.Etale.mk (𝟙 T)))⟩⟩
  have hVan : Limits.IsZero (Stacks.Cohomology.moduleCohomology R top p F) :=
    etale_vanishing (schemeStack_isDeligneMumford T) top hAff p hp F hF
  let E : SheafOfModules.{u + 1} R ⥤ ModuleCat.{u + 1} (R.obj.obj (op top)) :=
    SheafOfModules.evaluation R (op top)
  let G : ModuleCat.{u + 1} (R.obj.obj (op top)) ⥤
      ModuleCat.{u + 1} (RingCat.sectionsSubring R.obj) :=
    ModuleCat.restrictScalars (Stacks.Cohomology.SiteModules.globalSectionEval R (op top)) ⋙
      ModuleCat.uliftFunctor.{u + 1} (RingCat.sectionsSubring R.obj)
  have hEadd : E.Additive := by
    dsimp [E, SheafOfModules.evaluation]
    infer_instance
  let eGlobal : Stacks.Cohomology.SiteModules.globalSectionsFunctor R ≅ E ⋙ G :=
    Stacks.Cohomology.SiteModules.globalSectionsIsoEvaluation R (schemeStackIdIsTerminal T)
  let e1 : ((Stacks.Cohomology.SiteModules.globalSectionsFunctor R).rightDerived p).obj F ≅
      ((E ⋙ G).rightDerived p).obj F :=
    (Stacks.Cohomology.rightDerivedIsoOfFunctorIso eGlobal p).app F
  let e2 : G.obj ((E.rightDerived p).obj F) ≅ ((E ⋙ G).rightDerived p).obj F :=
    Stacks.Cohomology.rightDerivedExactPostcompositionIso E G F p
  exact (G.map_isZero hVan).of_iso (e1 ≪≫ e2.symm)

/-- Higher global sheaf cohomology of the underlying abelian sheaf of a quasi-coherent module on
the small étale site of the scheme stack of an affine scheme vanishes. -/
theorem subsingleton_sheafH_schemeStack_of_isAffine (T : Scheme.{u}) [IsAffine T]
    (F : DifferentialStackModules (schemeStack T))
    (hF : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) F)
    (p : ℕ) (hp : 0 < p) :
    letI : HasExt.{u + 1} (Sheaf (etaleTopology (schemeStack T).toSchPseudofunctor)
        AddCommGrpCat.{u + 1}) :=
      Stacks.Cohomology.SiteModules.site_hasExt_addCommGrp.{u + 1, u + 1, u + 1}
        (J := etaleTopology (schemeStack T).toSchPseudofunctor)
    Subsingleton (CategoryTheory.Sheaf.H.{u + 1}
      ((SheafOfModules.toSheaf
        (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))).obj F) p) := by
  let J := etaleTopology (schemeStack T).toSchPseudofunctor
  let R := ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
  let _ : HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1}) :=
    Stacks.Cohomology.SiteModules.site_hasExt_addCommGrp.{u + 1, u + 1, u + 1} (J := J)
  have hzero := isZero_cohomologyFunctor_schemeStack_of_isAffine T F hF p hp
  have hsubMod : Subsingleton ((Stacks.Cohomology.SiteModules.cohomologyFunctor R p).obj F) :=
    ModuleCat.subsingleton_of_isZero hzero
  have hsubExtStd :
      @Subsingleton (@Abelian.Ext _ _ _ (HasExt.standard (SheafOfModules.{u + 1} R))
        (SheafOfModules.unit R) F p) :=
    (Stacks.Cohomology.SiteModules.extEquivCohomology R F p).toEquiv.subsingleton
  let eComp :=
    (Stacks.Cohomology.ModuleAbelianComparison.moduleFunctorHIsoOfIsTerminal.{u + 1, u + 1, u + 1}
      J R (schemeStackIdIsTerminal T) p).app F
  have hsubExtSmall :
      Subsingleton ((Stacks.Cohomology.BiggerSiteModules.moduleFunctorH.{u + 1, u + 1, u + 1}
        J R p).obj F) :=
    (@Ext.chgUniv _ _ _ (HasExt.standard (SheafOfModules.{u + 1} R)) _
      (SheafOfModules.unit R) F p).symm.subsingleton
  exact (eComp.addCommGroupIsoToAddEquiv).toEquiv.symm.subsingleton

/-- On the scheme stack of an affine scheme, every morphism in the derived category of modules
on the small étale site from the derived tensor unit to a quasi-coherent module placed in
strictly negative cohomological degree `-i` (`0 < i`) is zero. -/
theorem affine_schemeStack_derivedHom_single_eq_zero (T : Scheme.{u}) [IsAffine T]
    (F : DifferentialStackModules (schemeStack T))
    (hF : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) F)
    (i : ℤ) (hi : 0 < i) :
    letI := derived_monoidal_structure (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
    ∀ z : 𝟙_ (DerivedCategory (DifferentialStackModules (schemeStack T))) ⟶
        (DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack T)) (-i)).obj F,
      z = 0 := by
  let _ := HasExt.standard (DifferentialStackModules (schemeStack T))
  let _ := derived_monoidal_structure (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
  let R := ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
  have hzero := isZero_cohomologyFunctor_schemeStack_of_isAffine T F hF i.toNat (by omega)
  have hsubMod :
      Subsingleton ((Stacks.Cohomology.SiteModules.cohomologyFunctor R i.toNat).obj F) :=
    ModuleCat.subsingleton_of_isZero hzero
  have hsubExt : Subsingleton (Abelian.Ext (SheafOfModules.unit R) F i.toNat) :=
    (Stacks.Cohomology.SiteModules.extEquivCohomology R F i.toNat).toEquiv.subsingleton
  have hsubSingle :
      Subsingleton ((DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack T)) 0).obj
          (SheafOfModules.unit R) ⟶
        (DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack T)) (-i)).obj F) :=
    (Stacks.DerivedCategory.singleHomEquivExt (SheafOfModules.unit R) F 0 (-i) i.toNat
      (by omega)).subsingleton
  have hsubHom :
      Subsingleton (𝟙_ (DerivedCategory (DifferentialStackModules (schemeStack T))) ⟶
        (DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack T)) (-i)).obj F) :=
    (Iso.homCongr (etaleDerivedTensorUnitIso (schemeStack T)) (Iso.refl _)).subsingleton
  intro z
  exact Subsingleton.elim z 0

end HodgeAtoms.Stack
