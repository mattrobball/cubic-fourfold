module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small
public import TauCeti.CategoryTheory.Sites.AbelianSheafToGrpSheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic
public import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.PullbackSections
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.site_equivalence
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.CategoryTheory.Sites.CoverPreserving
import TauCeti.CategoryTheory.FiberedCategory.FiberedInGroupoids
import TauCeti.CategoryTheory.FiberedCategory.Grothendieck
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import StacksFrontier.AlgebraicGeometry.Topologies.CechVanishingStandardCovering
import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsors.SectionFromCechVanishing
import StacksFrontier.AlgebraicGeometry.Morphisms.FppfSourceLocality
import StacksFrontier.CategoryTheory.FiberedCategory.FiberedInGroupoidsPseudofunctor
import StacksFrontier.CategoryTheory.Sites.Gerbe.Localization

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_local_classes_small.affine_quasicoherent_torsor

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

/-- Naturality of a map out of the universe lift of an abelian presheaf,
evaluated on sections. -/
private theorem naturality_uliftUp {C : Type*} [Category* C]
    (Θ : C ⥤ AddCommGrpCat.{0}) (G : C ⥤ AddCommGrpCat.{1})
    (α : Θ ⋙ AddCommGrpCat.uliftFunctor.{1, 0} ⟶ G) {U U' : C} (k : U ⟶ U') (θ : Θ.obj U) :
    α.app U' (ULift.up (Θ.map k θ)) = G.map k (α.app U (ULift.up θ)) :=
  naturality_uliftUp_apply Θ G α k θ

/-- On an affine scheme, a sheaf for the fppf topology on which the sections of
a quasi-coherent module act simply transitively, and which has sections locally,
has a section over the whole scheme. -/
private theorem section_of_affine_quasicoherent_action {V : Scheme.{0}} [IsAffine V]
    (M : V.Modules) [M.IsQuasicoherent] (F : (Over V)ᵒᵖ ⥤ Type 1)
    (hF : Presheaf.IsSheaf (Scheme.fppfTopology.over V) F)
    (a : ∀ U : (Over V)ᵒᵖ,
      (Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M).obj U → F.obj U → F.obj U)
    (a_zero : ∀ U s, a U 0 s = s)
    (a_add : ∀ U θ θ' s, a U (θ + θ') s = a U θ (a U θ' s))
    (a_bij : ∀ U s, Function.Bijective fun θ => a U θ s)
    (a_nat : ∀ (U U' : (Over V)ᵒᵖ) (k : U ⟶ U') θ s,
      F.map k (a U θ s) =
        a U' ((Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M).map k θ) (F.map k s))
    (R : Sieve (Over.mk (𝟙 V))) (hR : R ∈ (Scheme.fppfTopology.over V) (Over.mk (𝟙 V)))
    (hRsec : ∀ (Z : Over V) (g : Z ⟶ Over.mk (𝟙 V)), R g → Nonempty (F.obj (op Z))) :
    Nonempty (F.obj (op (Over.mk (𝟙 V)))) :=
  exists_section_of_quasicoherent_action M F hF a a_zero a_add a_bij a_nat R hR hRsec

/-- A torsor under an abelian sheaf, on a site equivalent to the fppf site of
schemes over an affine scheme, has sections if the sheaf is the sheaf of
sections of a quasi-coherent module. -/
private theorem torsorSection_of_fppfCech {D : Type*} [Category* D]
    {K : GrothendieckTopology D} {A : Sheaf K AddCommGrpCat.{1}}
    (P : Sheaf.Torsor ((CategoryTheory.abelianSheafToGrpSheaf K).obj A))
    {V : Scheme.{0}} [IsAffine V] (e : D ≌ Over V)
    (hcov : ∀ (W : D) (R : Sieve W), R ∈ K W ↔
      R.functorPushforward e.functor ∈ (Scheme.fppfTopology.over V) (e.functor.obj W))
    (M : V.Modules) [M.IsQuasicoherent]
    (α : Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M ⋙
      AddCommGrpCat.uliftFunctor.{1, 0} ≅ e.inverse.op ⋙ A.obj)
    (t : D) : Nonempty (P.sheaf.obj.obj (op t)) :=
  exists_torsor_section_of_quasicoherent P e hcov M α t

/-- The slice of the big flat site over an object is the category of schemes over
its underlying scheme. -/
private theorem bigFlatSlice_isEquivalence
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (Y : AsSmall.{1} F.CoGrothendieck) :
    (Over.post (X := Y) ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
        Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
        Pseudofunctor.CoGrothendieck.forget F).obj Y)).IsEquivalence := by
  have hfib : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids
      (Pseudofunctor.CoGrothendieck.forget F) :=
    (Stacks.CategoryTheory.Functor.isFiberedInGroupoids_iff_and_isStronglyCartesian_and_isGroupoid
      (Pseudofunctor.CoGrothendieck.forget F)).1.2
      ((CategoryTheory.Functor.isFiberedInGroupoids_iff _).1 inferInstance)
  haveI := hfib.isEquivalence_overPost (AsSmall.down.obj Y)
  haveI : (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).IsEquivalence :=
    (AsSmall.equiv (C := F.CoGrothendieck)).isEquivalence_inverse
  haveI : (Over.post (X := Y) ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F)).IsEquivalence :=
    inferInstanceAs (Over.post (X := Y) (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F)).IsEquivalence
  haveI : (Over.iteratedSliceForward (((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F).obj Y)).IsEquivalence :=
    (Over.iteratedSliceEquiv _).isEquivalence_functor
  infer_instance

/-- Coverings of the slice of the big flat site over an object are the fppf
coverings of schemes over its underlying scheme. -/
private theorem bigFlatSlice_mem_iff
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (Y : AsSmall.{1} F.CoGrothendieck) (Z : Over Y) (R : Sieve Z) :
    R ∈ ((FlatTopology(F, site)).over Y) Z ↔
      R.functorPushforward (Over.post (X := Y)
          ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
            Pseudofunctor.CoGrothendieck.forget F) ⋙
        Over.iteratedSliceForward (((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).obj Y)) ∈
      (Scheme.fppfTopology.over (((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).obj Y).left)
        ((Over.post (X := Y) ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
            Pseudofunctor.CoGrothendieck.forget F) ⋙
          Over.iteratedSliceForward (((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
            Pseudofunctor.CoGrothendieck.forget F).obj Y)).obj Z) := by
  haveI : (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).IsEquivalence :=
    (AsSmall.equiv (C := F.CoGrothendieck)).isEquivalence_inverse
  haveI : (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).IsCoverDense site.siteTopology :=
    ⟨fun U => site.siteTopology.superset_covering
      (fun _ f _ => ⟨⟨AsSmall.up.obj U, f, 𝟙 U, Category.comp_id f⟩⟩)
      (site.siteTopology.top_mem U)⟩
  rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff,
    Sieve.overEquiv_apply, Sieve.overEquiv_apply,
    Functor.mem_inducedTopology_iff_of_isCoverDense, site.siteTopology_eq,
    cotangentForget_mem_inducedTopology_iff]
  refine (GrothendieckTopology.mem_over_iff _ _).trans ?_
  erw [Sieve.overEquiv_apply, ← Sieve.functorPushforward_comp,
    ← Sieve.functorPushforward_comp, ← Sieve.functorPushforward_comp,
    ← Sieve.functorPushforward_comp]
  rfl

/-- Over an affine point of the big flat site, a torsor under a sheaf of modules
realizing a quasi-coherent sheaf on the underlying scheme has a section over the
whole slice. -/
theorem dualPicardSmall_exists_torsorSection
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (Y : AsSmall.{1} F.CoGrothendieck)
    (haff : IsAffine (AsSmall.down.obj Y).base.left)
    (X : SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over Y))
    (M : QuasicoherentSheaf (AsSmall.down.obj Y).base.left)
    (eM : X ≅ ((flatSlice_vectorModuleRealizationBundle F site Y).functor).obj M)
    (P : Sheaf.Torsor ((CategoryTheory.abelianSheafToGrpSheaf
      (((FlatTopology(F, site)).over Y).over (Over.mk (𝟙 Y)))).obj
      (((SheafOfModules.toSheaf ((ringCatSheaf (FlatRing(site))).over Y)).obj X).over
        (Over.mk (𝟙 Y))))) :
    Nonempty (P.sheaf.obj.obj (op (Over.mk (𝟙 (Over.mk (𝟙 Y)))))) := by
  haveI : IsAffine (AsSmall.down.obj Y).base.left := haff
  let GB := flatSlice_vectorModuleRealizationBundle F site Y
  let Q := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
    Pseudofunctor.CoGrothendieck.forget F
  let V := (Q.obj Y).left
  haveI : SheafOfModules.IsQuasicoherent (show V.Modules from M.obj) := M.property
  let p : Over Y ⥤ Over V := Over.post (X := Y) Q ⋙ Over.iteratedSliceForward (Q.obj Y)
  haveI : p.IsEquivalence := bigFlatSlice_isEquivalence F Y
  haveI : IsAffine V := haff
  let t : Over Y := Over.mk (𝟙 Y)
  let e : Over t ≌ Over V :=
    (Over.equivalenceOfIsTerminal (Over.mkIdTerminal (X := Y))).trans p.asEquivalence
  have hcov : ∀ (W : Over t) (R : Sieve W), R ∈ (((FlatTopology(F, site)).over Y).over t) W ↔
      R.functorPushforward e.functor ∈ (Scheme.fppfTopology.over V) (e.functor.obj W) := by
    intro W R
    have h1 : R.functorPushforward e.functor =
        (R.functorPushforward (Over.forget t)).functorPushforward p :=
      Sieve.functorPushforward_comp (Over.forget t) p R
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_apply, h1]
    exact bigFlatSlice_mem_iff F hF site Y W.left _
  let bigAb : (Over V)ᵒᵖ ⥤ AddCommGrpCat.{0} :=
    (PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf V).obj).obj
      ((Scheme.bigPresheafFunctor V).obj M.obj)
  let qcpIso : Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M.obj ≅ bigAb :=
    NatIso.ofComponents (fun U => Iso.refl _) (fun {U U'} g => by
      ext s
      change Stacks.AlgebraicGeometry.pullbackSectionsMap M.obj g.unop s =
        Scheme.Modules.bigSectionsRestrict M.obj g.unop s
      refine Eq.trans ?_ (Scheme.Modules.bigSectionsRestrict_apply M.obj g.unop s).symm
      have h1 : ∀ h : (⊤ : U'.unop.left.Opens) = g.unop.left ⁻¹ᵁ ⊤,
          eqToHom h = 𝟙 (⊤ : U'.unop.left.Opens) := fun _ => Subsingleton.elim _ _
      change (((Scheme.Modules.pullback U'.unop.hom).obj M.obj).presheaf.map
        (eqToHom (show (⊤ : U'.unop.left.Opens) = g.unop.left ⁻¹ᵁ ⊤ from rfl)).op) _ = _
      erw [h1, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply,
        Scheme.Hom.pullbackSections_apply, Scheme.Modules.Hom.comp_app]
      exact AddCommGrpCat.comp_apply _ _ _)
  let δ : ((SheafOfModules.toSheaf ((ringCatSheaf (FlatRing(site))).over Y)).obj X).obj ≅
      p.op ⋙ bigAb ⋙ AddCommGrpCat.uliftFunctor.{1, 0} :=
    (sheafToPresheaf _ _).mapIso
        ((SheafOfModules.toSheaf ((ringCatSheaf (FlatRing(site))).over Y)).mapIso eM) ≪≫
      GB.comparison.app M
  let α : Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M.obj ⋙
        AddCommGrpCat.uliftFunctor.{1, 0} ≅
      e.inverse.op ⋙ (((SheafOfModules.toSheaf
        ((ringCatSheaf (FlatRing(site))).over Y)).obj X).over t).obj :=
    Functor.isoWhiskerRight qcpIso _ ≪≫
      Functor.isoWhiskerRight (NatIso.op e.counitIso) (bigAb ⋙ AddCommGrpCat.uliftFunctor.{1, 0}) ≪≫
      Functor.isoWhiskerLeft e.inverse.op (Functor.isoWhiskerLeft (Over.forget t).op δ.symm)
  exact torsorSection_of_fppfCech P e hcov M.obj α _

/-- The slice over any point of the big flat site is equivalent to the fppf
site of its underlying scheme. For a realization of a quasi-coherent sheaf,
this equivalence identifies its underlying additive presheaf with the
universe lift of the pullback sections of the sheaf. -/
theorem exists_flatSlice_quasicoherent_comparison
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (Y : AsSmall.{1} F.CoGrothendieck)
    (X : SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over Y))
    (M : QuasicoherentSheaf (AsSmall.down.obj Y).base.left)
    (eM : X ≅ ((flatSlice_vectorModuleRealizationBundle F site Y).functor).obj M) :
    let V := (AsSmall.down.obj Y).base.left
    ∃ e : Over Y ≌ Over V,
      (∀ (W : Over Y) (R : Sieve W), R ∈ ((FlatTopology(F, site)).over Y) W ↔
        R.functorPushforward e.functor ∈ (Scheme.fppfTopology.over V) (e.functor.obj W)) ∧
      Nonempty (Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor V M.obj ⋙
          AddCommGrpCat.uliftFunctor.{1, 0} ≅ e.inverse.op ⋙
        ((SheafOfModules.toSheaf ((ringCatSheaf (FlatRing(site))).over Y)).obj X).obj) := by
  let GB := flatSlice_vectorModuleRealizationBundle F site Y
  let Q := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
    Pseudofunctor.CoGrothendieck.forget F
  let V := (Q.obj Y).left
  have : SheafOfModules.IsQuasicoherent (show V.Modules from M.obj) := M.property
  let p : Over Y ⥤ Over V := Over.post (X := Y) Q ⋙ Over.iteratedSliceForward (Q.obj Y)
  have : p.IsEquivalence := bigFlatSlice_isEquivalence F Y
  let e := p.asEquivalence
  refine ⟨e, bigFlatSlice_mem_iff F hF site Y, ?_⟩
  let bigAb : (Over V)ᵒᵖ ⥤ AddCommGrpCat.{0} :=
    (PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf V).obj).obj
      ((Scheme.bigPresheafFunctor V).obj M.obj)
  obtain ⟨qcpIso⟩ := nonempty_quasiCoherentPresheafFunctor_iso M.obj
  let δ : ((SheafOfModules.toSheaf ((ringCatSheaf (FlatRing(site))).over Y)).obj X).obj ≅
      p.op ⋙ bigAb ⋙ AddCommGrpCat.uliftFunctor.{1, 0} :=
    (sheafToPresheaf _ _).mapIso
        ((SheafOfModules.toSheaf ((ringCatSheaf (FlatRing(site))).over Y)).mapIso eM) ≪≫
      GB.comparison.app M
  exact ⟨Functor.isoWhiskerRight qcpIso _ ≪≫
    Functor.isoWhiskerRight (NatIso.op e.counitIso) (bigAb ⋙ AddCommGrpCat.uliftFunctor.{1, 0}) ≪≫
    Functor.isoWhiskerLeft e.inverse.op δ.symm⟩

end HodgeAtoms
