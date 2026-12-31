module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalBasis
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_chart_object.over_lift
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.scheme_chart_cover_dense
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_local_cover_lifting.points_surjective_comp_atlas
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
import StacksFrontier.CategoryTheory.Sites.Modules.LocallyBijectiveCovering

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The generator of a module over a scheme chart's structure-ring sheaf coming from a
local trivialization stays a generator after restriction along any map in the chart site:
for `g : Z ⟶ t.X i`, sending a section `r` of the chart structure-ring sheaf at `Z` to
`r` times the restriction of the generator along `g` is bijective, where `t` is the local
trivialization atlas of an invertible module. -/
private theorem generator_bijective_of_chart_localTrivialization
    {X : StackInGroupoids.{u}}
    (c : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (Φ : SheafOfModules.{u + 1}
      ((⟨_, chartRealizationStructureRingPresheaf_isSheaf c.object.V⟩ :
        Sheaf (schemeObjectSite (ofAlgSpace c.object.V).toSchPseudofunctor) RingCat.{u + 1})))
    [TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1} Φ] :
    let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible Φ
    ∀ (i : t.I)
      (Z : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace c.object.V).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace c.object.V).toSchPseudofunctor => A.object))
      (g : Z ⟶ t.X i),
      Function.Bijective (fun r : (((⟨_, chartRealizationStructureRingPresheaf_isSheaf c.object.V⟩ :
          Sheaf (schemeObjectSite (ofAlgSpace c.object.V).toSchPseudofunctor) RingCat.{u + 1}).obj.obj (op Z))) =>
        r • Φ.val.map g.op
          (SheafOfModules.overSectionsEquiv Φ (t.X i)
            (((Φ.over (t.X i)).unitHomEquiv
              ((TauCeti.SheafOfModules.freePUnitIsoUnit _).symm.trans (t.iso i)).hom)))) := by
  intro t i Z g
  let αu := (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm.trans (t.iso i)
  let sΦ : Φ.val.obj (op (t.X i)) :=
    SheafOfModules.overSectionsEquiv Φ (t.X i) ((Φ.over (t.X i)).unitHomEquiv αu.hom)
  show Function.Bijective (fun r : (((⟨_, chartRealizationStructureRingPresheaf_isSheaf c.object.V⟩ :
        Sheaf (schemeObjectSite (ofAlgSpace c.object.V).toSchPseudofunctor) RingCat.{u + 1}).obj.obj (op Z))) =>
      r • Φ.val.map g.op sΦ)
  have hsec : (SheafOfModules.overSectionsEquiv Φ (t.X i)).symm sΦ =
      ((Φ).over (t.X i)).unitHomEquiv αu.hom :=
    Equiv.symm_apply_apply _ _
  have hαu : αu.hom = ((Φ).over (t.X i)).unitHomEquiv.symm
      ((SheafOfModules.overSectionsEquiv Φ (t.X i)).symm sΦ) := by
    rw [hsec]
    exact (Equiv.symm_apply_apply _ _).symm
  let υ := ((SheafOfModules.overMapUnitIso (R := _) g).symm.trans
    ((SheafOfModules.overMap _ g).mapIso αu)).trans
    ((SheafOfModules.overFunctorMap _ g).app Φ)
  have hcomp : ∀ r : (((⟨_, chartRealizationStructureRingPresheaf_isSheaf c.object.V⟩ :
        Sheaf (schemeObjectSite (ofAlgSpace c.object.V).toSchPseudofunctor) RingCat.{u+1}).obj.obj (op Z))),
        υ.hom.val.app (op (Over.mk (𝟙 Z))) r =
        r • Φ.val.map g.op sΦ := by
    intro r
    have step1 : υ.hom.val.app (op (Over.mk (𝟙 Z))) r =
        αu.hom.val.app (op ((Over.map g).obj (Over.mk (𝟙 Z)))) r := rfl
    rw [step1, hαu,
      TauCeti.SheafOfModules.unitHomEquiv_symm_overSectionsEquiv_symm_val_app]
    have hmorph : ((Over.map g).obj (Over.mk (𝟙 Z))).hom = g := by
      simp [Over.map]
    rw [hmorph]
  have hbij : Function.Bijective (fun r : (((⟨_, chartRealizationStructureRingPresheaf_isSheaf c.object.V⟩ :
        Sheaf (schemeObjectSite (ofAlgSpace c.object.V).toSchPseudofunctor) RingCat.{u+1}).obj.obj (op Z))) =>
        υ.hom.val.app (op (Over.mk (𝟙 Z))) r) := by
    haveI : IsIso (υ.hom.val.app (op (Over.mk (𝟙 Z)))) := by
      refine ⟨⟨υ.inv.val.app (op (Over.mk (𝟙 Z))), ?_, ?_⟩⟩
      · have h := congrArg (fun φ => φ.val.app (op (Over.mk (𝟙 Z)))) υ.hom_inv_id
        simp only [SheafOfModules.comp_val, SheafOfModules.id_val,
          NatTrans.comp_app, NatTrans.id_app] at h
        exact h
      · have h := congrArg (fun φ => φ.val.app (op (Over.mk (𝟙 Z)))) υ.inv_hom_id
        simp only [SheafOfModules.comp_val, SheafOfModules.id_val,
          NatTrans.comp_app, NatTrans.id_app] at h
        exact h
    exact (ConcreteCategory.isIso_iff_bijective (υ.hom.val.app (op (Over.mk (𝟙 Z))))).mp inferInstance
  exact (funext hcomp) ▸ hbij

/-- The generator of a chart restriction, transported to a section of the stack module over
the image of a chart trivialization object, stays a generator over the stack site: scalars
are transported along the sheafification isomorphism of the structure presheaf. -/
private theorem bijective_smul_stack_of_chart_localTrivialization
    {X : StackInGroupoids.{u}} (c : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (M : DifferentialStackModules X)
    [TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      ((relativeChartRestriction c.object).obj M)] :
    let Φ := (relativeChartRestriction c.object).obj M
    let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible Φ
    ∀ (i : t.I)
      (Z : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace c.object.V).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace c.object.V).toSchPseudofunctor => A.object))
      (g : Z ⟶ t.X i),
      Function.Bijective (fun r : ((TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.toSchPseudofunctor)).obj.obj
          (op ((relativeChartSiteFunctor c.object).obj Z))) =>
        r • M.val.map ((relativeChartSiteFunctor c.object).map g).op
          ((SheafOfModules.overSectionsEquiv Φ (t.X i)
            (((Φ.over (t.X i)).unitHomEquiv
              (((TauCeti.SheafOfModules.freePUnitIsoUnit _).symm.trans (t.iso i)).hom))) :
            M.val.obj (op ((relativeChartSiteFunctor c.object).obj (t.X i)))))) := by
  intro Φ t i Z g
  have hb := generator_bijective_of_chart_localTrivialization c Φ i Z g
  have hComm : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor) := by
    have h2 : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat ⋙
          forget RingCat) :=
      (Presheaf.isSheaf_iff_isSheaf_forget
        (J := etaleTopology X.toSchPseudofunctor)
        (P' := structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
        (s := forget RingCat)).mp (structurePresheaf_isSheaf X)
    exact (Presheaf.isSheaf_iff_isSheaf_forget
      (J := etaleTopology X.toSchPseudofunctor)
      (P' := structurePresheaf X.toSchPseudofunctor)
      (s := forget CommRingCat)).mpr h2
  haveI : IsIso (toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor)) :=
    CategoryTheory.isIso_toSheafify _ hComm
  have hηbij : Function.Bijective
      (((toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app
        (op ((relativeChartSiteFunctor c.object).obj Z))).hom) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  constructor
  · intro a b hab
    obtain ⟨ra, hra⟩ := hηbij.2 a
    obtain ⟨rb, hrb⟩ := hηbij.2 b
    rw [← hra, ← hrb] at hab
    have hrr : ra = rb := hb.1 hab
    rw [← hra, ← hrb]
    exact congrArg _ hrr
  · intro y
    obtain ⟨r, hr⟩ := hb.2 y
    exact ⟨((toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor)).app
      (op ((relativeChartSiteFunctor c.object).obj Z))).hom r, hr⟩

/-- The generator section of a chart restriction trivializes the stack module over the image
of a chart trivialization object, by the specific isomorphism whose forward morphism is
multiplication by the transported generator section. Proof commentary (not part of the
statement): every étale object over `X` mapping to that image is covered by images of chart
objects mapping to `t.X i`, obtained from an étale atlas of its underlying algebraic space,
and over those images bijectivity is the transport of chart bijectivity; those chart-image
objects of the slice site generate covering sieves. -/
private theorem isIso_unit_of_chart_localTrivialization
    {X : StackInGroupoids.{u}} (c : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (M : DifferentialStackModules X)
    [TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      ((relativeChartRestriction c.object).obj M)] :
    let Φ := (relativeChartRestriction c.object).obj M
    let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible Φ
    ∀ (i : t.I),
      let W := (relativeChartSiteFunctor c.object).obj (t.X i)
      let sM : M.val.obj (op W) :=
        ((SheafOfModules.overSectionsEquiv Φ (t.X i)
          (((Φ.over (t.X i)).unitHomEquiv
            (((TauCeti.SheafOfModules.freePUnitIsoUnit _).symm.trans (t.iso i)).hom))) :
          M.val.obj (op W)))
      ∃ e : SheafOfModules.unit
          ((TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.toSchPseudofunctor)).over W) ≅ M.over W,
        e.hom = (M.over W).unitHomEquiv.symm
          ((SheafOfModules.overSectionsEquiv M W).symm sM) := by
  intro Φ t i
  let F := relativeChartSiteFunctor c.object
  let W := F.obj (t.X i)
  let sM : M.val.obj (op W) :=
    ((SheafOfModules.overSectionsEquiv Φ (t.X i)
      (((Φ.over (t.X i)).unitHomEquiv
        (((TauCeti.SheafOfModules.freePUnitIsoUnit _).symm.trans (t.iso i)).hom))) :
      M.val.obj (op W)))
  have hlift : ∀ (Y : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (p : Y ⟶ W),
      ∃ (B : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace c.object.V).toSchPseudofunctor)
          (fun A : SchemeChartEtaleObjectData (ofAlgSpace c.object.V).toSchPseudofunctor =>
            A.object))
        (q : B ⟶ t.X i) (s : F.obj B ⟶ Y),
        IsEtaleSpaceHom (EtaleSiteHom.φ s) ∧
          (∀ x : Points Y.V.obj, ∃ y : Points (F.obj B).V.obj,
            Points.map (EtaleSiteHom.φ s).hom y = x) ∧
          s ≫ p = F.map q := by
    intro Y p
    obtain ⟨U, aa, haa⟩ := Y.V.property.exists_etaleAtlas
    let s0 : AlgSpace.ofScheme.obj U ⟶ Y.V := ObjectProperty.homMk aa
    have hs0Et : IsEtaleSpaceHom s0 := isEtaleSpaceHom_of_etaleAtlas s0 haa
    have hs0Surj : ∀ x : Points Y.V.obj,
        ∃ y : Points (AlgSpace.ofScheme.obj U).obj, Points.map s0.hom y = x := by
      intro x
      obtain ⟨y, hy⟩ := points_map_comp_etaleAtlas_surjective (𝟙 (yoneda.obj U)) (by
        refine ⟨⟨U, 𝟙 _, EtaleAtlas.of_isIso (𝟙 _)⟩, ?_⟩
        simpa using (inferInstance : AlgebraicGeometry.Surjective (𝟙 U))) aa haa x
      exact ⟨y, hy⟩
    have hpEt : IsEtaleSpaceHom (EtaleSiteHom.φ p) :=
      isEtaleSpaceHom_of_stackMaps_repEtale _ _ _ (EtaleSiteHom.iso p) Y.isEtale W.isEtale
    let b : AlgSpace.ofScheme.obj U ⟶ (t.X i).object.V := s0 ≫ EtaleSiteHom.φ p
    let C : AlgebraicSpaceEtaleObject (ofAlgSpace c.object.V).toSchPseudofunctor :=
      { V := AlgSpace.ofScheme.obj U
        v := (HodgeAtoms.Stack.ofPresheafHom b.hom).vcomp (t.X i).object.v
        isEtale := compositionRepresentableEtale _ _
          ((isEtaleSpaceHom_iff b).1 (isEtaleSpaceHom_comp _ _ hs0Et hpEt))
          (t.X i).object.isEtale }
    let B : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace c.object.V).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace c.object.V).toSchPseudofunctor =>
          A.object) :=
      (⟨C, U, Iso.refl _⟩ :
        SchemeChartEtaleObjectData (ofAlgSpace c.object.V).toSchPseudofunctor)
    let q : B ⟶ t.X i :=
      InducedCategory.homMk (⟨b, Iso.refl _⟩ : EtaleSiteHom C (t.X i).object)
    obtain ⟨s, hsφ, hsp⟩ := etaleSite_overLift (F.map q) p s0 rfl
    refine ⟨B, q, s, ?_, ?_, hsp⟩
    · rw [hsφ]; exact hs0Et
    · intro x
      obtain ⟨y, hy⟩ := hs0Surj x
      exact ⟨y, by rw [hsφ]; exact hy⟩
  haveI : IsIso ((M.over W).unitHomEquiv.symm
      ((SheafOfModules.overSectionsEquiv M W).symm sM)) := by
    refine Stacks.SheafOfModules.isIso_of_bijective_val_app_on _
      (fun Zslice => ∃ (B : InducedCategory
          (AlgebraicSpaceEtaleObject (ofAlgSpace c.object.V).toSchPseudofunctor)
          (fun A : SchemeChartEtaleObjectData (ofAlgSpace c.object.V).toSchPseudofunctor =>
            A.object)) (q : B ⟶ t.X i), Zslice = Over.mk (F.map q)) ?_ ?_
    · rintro ⟨Y, _, p⟩
      obtain ⟨B, q, s, hsEt, hsSurj, hsp⟩ := hlift Y p
      have hpre : Presieve.ofArrows (fun _ : PUnit.{u + 1} => F.obj B) (fun _ => s) ∈
          etalePrecoverage X.toSchPseudofunctor Y := by
        rw [etalePrecoverage_mem_iff]
        refine ⟨?_, ?_⟩
        · intro Y' f hf
          obtain ⟨i⟩ := hf
          exact hsEt
        · intro x
          obtain ⟨y, hy⟩ := hsSurj x
          exact ⟨F.obj B, s, Presieve.ofArrows.mk PUnit.unit, y, hy⟩
      have hS : Sieve.ofArrows (fun _ : PUnit.{u + 1} => F.obj B) (fun _ => s) ∈
          etaleTopology X.toSchPseudofunctor Y :=
        Precoverage.generate_mem_toGrothendieck hpre
      refine ((etaleTopology X.toSchPseudofunctor).over W).superset_covering ?_
        (((etaleTopology X.toSchPseudofunctor).overEquiv_symm_mem_over (Over.mk p) _ hS))
      intro Zslice f hf
      rw [Sieve.overEquiv_symm_iff] at hf
      obtain ⟨⟨⟩, a, ha⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hf
      have hfZ : Zslice.hom = a ≫ F.map q := by
        rw [← f.w, ha, Category.assoc, hsp]
      have hfeq : f = (Over.homMk a (by exact hfZ.symm) : Zslice ⟶ Over.mk (F.map q)) ≫
          (Over.homMk s (by exact hsp) : Over.mk (F.map q) ⟶ Over.mk p) := by
        ext <;> simp [ha]
      rw [hfeq]
      exact (Sieve.generate _).downward_closed
        (Sieve.le_generate _ _ _ ⟨B, q, rfl⟩) _
    · rintro Zslice ⟨B, q, rfl⟩
      have hcomp : ∀ r : ((TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op (F.obj B))),
          ConcreteCategory.hom (((M.over W).unitHomEquiv.symm
            ((SheafOfModules.overSectionsEquiv M W).symm sM)).val.app
            (op (Over.mk (F.map q)))) r =
          r • M.val.map (F.map q).op sM :=
        fun r => TauCeti.SheafOfModules.unitHomEquiv_symm_overSectionsEquiv_symm_val_app
          sM (Over.mk (F.map q)) r
      show Function.Bijective (fun r => ConcreteCategory.hom
        (((M.over W).unitHomEquiv.symm
          ((SheafOfModules.overSectionsEquiv M W).symm sM)).val.app
          (op (Over.mk (F.map q)))) r)
      rw [funext hcomp]
      exact bijective_smul_stack_of_chart_localTrivialization c M i B q
  exact ⟨asIso ((M.over W).unitHomEquiv.symm
    ((SheafOfModules.overSectionsEquiv M W).symm sM)), rfl⟩

/-- Invertibility of a sheaf of modules on a Deligne–Mumford stack can be checked after
restriction to every scheme chart of its small étale site. -/
@[blueprint "stack_module_isInvertible_of_scheme_chart_restrictions"]
theorem module_isInvertible_of_scheme_chart_restrictions
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (M : DifferentialStackModules X)
    (hcharts : ∀ c : SchemeChartEtaleObjectData X.toSchPseudofunctor,
      TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
        ((relativeChartRestriction c.object).obj M)) :
    TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1} M := by
  classical
  haveI : (inducedFunctor (fun Q : SchemeChartEtaleObjectData X.toSchPseudofunctor =>
      Q.object)).IsCoverDense (etaleTopology X.toSchPseudofunctor) :=
    schemeChart_coverDense _
  let ht : ∀ c : SchemeChartEtaleObjectData X.toSchPseudofunctor,
      TauCeti.SheafOfModules.LocalTrivializations.{u + 1, u + 1, u + 1}
        ((relativeChartRestriction c.object).obj M) :=
    fun c => @TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible _ _ _ _ _ _
      ((relativeChartRestriction c.object).obj M) (hcharts c)
  let ι := Σ c : SchemeChartEtaleObjectData X.toSchPseudofunctor, (ht c).I
  let Wfam : ι → AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    fun ci => (relativeChartSiteFunctor ci.1.object).obj ((ht ci.1).X ci.2)
  have hchart : ∀ a : SchemeChartEtaleObjectData X.toSchPseudofunctor,
      Sieve.ofObjects Wfam a.object ∈ etaleTopology X.toSchPseudofunctor a.object := by
    intro a
    obtain ⟨U, aa, haa⟩ := a.object.V.property.exists_etaleAtlas
    let s0 : AlgSpace.ofScheme.obj U ⟶ a.object.V := ObjectProperty.homMk aa
    let B0obj : AlgebraicSpaceEtaleObject (ofAlgSpace a.object.V).toSchPseudofunctor :=
      { V := AlgSpace.ofScheme.obj U
        v := HodgeAtoms.Stack.ofPresheafHom s0.hom
        isEtale := (isEtaleSpaceHom_iff s0).1 (isEtaleSpaceHom_of_etaleAtlas s0 haa) }
    let B0 : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace a.object.V).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace a.object.V).toSchPseudofunctor =>
          A.object) :=
      (⟨B0obj, U, Iso.refl _⟩ :
        SchemeChartEtaleObjectData (ofAlgSpace a.object.V).toSchPseudofunctor)
    let Fa := relativeChartSiteFunctor a.object
    let e : Fa.obj B0 ⟶ a.object := ⟨s0, Iso.refl _⟩
    have hecover : Sieve.ofArrows (fun _ : PUnit.{u + 1} => Fa.obj B0) (fun _ => e) ∈
        etaleTopology X.toSchPseudofunctor a.object := by
      apply Precoverage.generate_mem_toGrothendieck
      rw [etalePrecoverage_mem_iff]
      refine ⟨?_, ?_⟩
      · intro Y' f hf
        obtain ⟨i⟩ := hf
        exact isEtaleSpaceHom_of_etaleAtlas s0 haa
      · intro x
        obtain ⟨y, hy⟩ := points_map_comp_etaleAtlas_surjective (𝟙 (yoneda.obj U)) (by
          refine ⟨⟨U, 𝟙 _, EtaleAtlas.of_isIso (𝟙 _)⟩, ?_⟩
          simpa using (inferInstance : AlgebraicGeometry.Surjective (𝟙 U))) aa haa x
        exact ⟨Fa.obj B0, e, Presieve.ofArrows.mk PUnit.unit, y, hy⟩
    have hFB0 : Sieve.ofObjects Wfam (Fa.obj B0) ∈
        etaleTopology X.toSchPseudofunctor (Fa.obj B0) := by
      haveI : Fa.IsContinuous (schemeObjectSite (ofAlgSpace a.object.V).toSchPseudofunctor)
          (etaleTopology X.toSchPseudofunctor) :=
        relativeChartSiteFunctor_continuous a.object
      have hpush := (CoverPreserving.of_isContinuous Fa
        (schemeObjectSite (ofAlgSpace a.object.V).toSchPseudofunctor)
        (etaleTopology X.toSchPseudofunctor)).cover_preserve ((ht a).coversTop B0)
      refine (etaleTopology X.toSchPseudofunctor).superset_covering ?_ hpush
      intro Z g hg
      obtain ⟨Zc, β, α, hβ, rfl⟩ := hg
      obtain ⟨i, ⟨m⟩⟩ := (Sieve.mem_ofObjects_iff _ β).mp hβ
      exact ⟨⟨a, i⟩, ⟨α ≫ Fa.map m⟩⟩
    refine (etaleTopology X.toSchPseudofunctor).transitive hecover _ ?_
    intro Z f hf
    obtain ⟨⟨⟩, a', rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hf
    rw [Sieve.pullback_ofObjects, ← Sieve.pullback_ofObjects]
    exact (etaleTopology X.toSchPseudofunctor).pullback_stable a' hFB0
  have hcovTop : (etaleTopology X.toSchPseudofunctor).CoversTop Wfam := by
    intro X0
    refine (etaleTopology X.toSchPseudofunctor).transitive
      (Functor.is_cover_of_isCoverDense
        (inducedFunctor (fun Q : SchemeChartEtaleObjectData X.toSchPseudofunctor =>
          Q.object)) (etaleTopology X.toSchPseudofunctor) X0) _ ?_
    intro Y f hf
    obtain ⟨⟨aInd, lift, map, hfac⟩⟩ := hf
    rw [Sieve.pullback_ofObjects, ← Sieve.pullback_ofObjects]
    exact (etaleTopology X.toSchPseudofunctor).pullback_stable lift (hchart aInd)
  let tt : TauCeti.SheafOfModules.LocalTrivializations.{u + 1, u + 1, u + 1} M :=
    { I := ι
      X := Wfam
      coversTop := hcovTop
      iso := fun ci =>
        TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫
          Classical.choose (@isIso_unit_of_chart_localTrivialization _ ci.1 M
            (hcharts ci.1) ci.2) }
  exact tt.isInvertible

end HodgeAtoms.Stack
