module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf2.site_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.invertible_sheaf_invertible_module
public import StacksFrontier.AlgebraicGeometry.Quot.AffineFinitePresentationClosure
public import StacksFrontier.AlgebraicGeometry.Quot.RelativeIsomRepresentable
public import StacksFrontier.AlgebraicGeometry.Quot.RelativeHomSpaceAffine
public import StacksFrontier.AlgebraicGeometry.Quot.SpacePointsOverBaseChange
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import StacksFrontier.AlgebraicGeometry.Spaces.FlatModuleEtaleChartTransport
public import StacksFrontier.AlgebraicGeometry.Spaces.FlatModuleAllPoints
public import StacksFrontier.AlgebraicGeometry.Spaces.UniversallyClosedRepresentable
public import StacksFrontier.AlgebraicGeometry.Descent.VectorBundleCodimensionOne
public import StacksFrontier.AlgebraicGeometry.InvertibleTrivialization.Sheaf
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedQuasicoherentSelfChart
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleModulePullbackComp
public import StacksFrontier.AlgebraicGeometry.Spaces.Properness.ProperClosedSubset
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.Proper
public import StacksFrontier.AlgebraicGeometry.Spaces.SiteMorphismLocallySurjective
public import StacksFrontier.AlgebraicGeometry.Spaces.ProjectiveSpaceImmersionTwistSupport
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkEpiMono
public import StacksFrontier.AlgebraicGeometry.RingedSpace.TorsionFreeStalk
public import StacksFrontier.Topology.Sheaves.Modules.Colimits
public import StacksFrontier.AlgebraicGeometry.Spaces.ImmersionBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.DerivedPushforwardSupport
public import StacksFrontier.AlgebraicGeometry.AmplePowers.ModuleStalk
public import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.FlatLocus
public import StacksFrontier.AlgebraicGeometry.Size.AffineMorphism
public import StacksFrontier.AlgebraicGeometry.Size.FiniteType
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupSpaces.ModuleBaseChange

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

universe u

noncomputable section

/-- Quasi-compactness of a represented morphism whose underlying scheme morphism is
quasi-compact, tested on affine charts of the site. -/
private theorem spaceIsQuasiCompact_yonedaMap (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {U V : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (g : U ⟶ V)
    (hg : AlgebraicGeometry.QuasiCompact ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g)) :
    Stacks.AlgebraicGeometry.Space.IsQuasiCompact B S hS (yoneda.map g) := by
  haveI := Stacks.AlgebraicGeometry.hasPullbacks_bigFppfOver (B := B) (S := S) (hS := hS)
  refine Stacks.AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace_pullback_affine' B S hS _
    (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS V) ?_
  intro Z gZ hZaff
  obtain ⟨gz', hgZ⟩ : ∃ gz' : Z ⟶ V, yoneda.map gz' = gZ :=
    ⟨yonedaEquiv gZ, yonedaEquiv.symm_apply_apply gZ⟩
  subst hgZ
  haveI : AlgebraicGeometry.QuasiCompact ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g) := hg
  refine Stacks.AlgebraicGeometry.Space.isQuasiCompactSpace_of_iso B S hS
    (Stacks.CategoryTheory.StrictPullback.isPullback_map_pullback yoneda g gz').isoPullback ?_
  refine Stacks.AlgebraicGeometry.Space.isQuasiCompact_yoneda_of_compact B S hS _ ?_
  haveI : CompactSpace ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Z) := by
    haveI : AlgebraicGeometry.IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Z) := hZaff
    infer_instance
  have hpb : CategoryTheory.IsPullback
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Limits.pullback.fst g gz'))
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Limits.pullback.snd g gz'))
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map gz') :=
    CategoryTheory.IsPullback.map _ (CategoryTheory.IsPullback.of_hasPullback g gz')
  have e : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (Limits.pullback g gz') ≅
      Limits.pullback ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map gz') :=
    hpb.isoPullback
  exact Stacks.Spaces.compactSpace_of_iso (id e.symm) inferInstance

private theorem spaceIsQuasiCompact_comp_iso (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {F G H : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G) (e : G ≅ H)
    (hf : Stacks.AlgebraicGeometry.Space.IsQuasiCompact B S hS f) : Stacks.AlgebraicGeometry.Space.IsQuasiCompact B S hS (f ≫ e.hom) := by
  intro Z hZ hZqc gZ
  have h1 := hf Z hZ hZqc (gZ ≫ e.inv)
  have hcomm : Limits.pullback.fst (gZ ≫ e.inv) f ≫ gZ =
      Limits.pullback.snd (gZ ≫ e.inv) f ≫ (f ≫ e.hom) := by
    have hc := Limits.pullback.condition (f := gZ ≫ e.inv) (g := f)
    calc Limits.pullback.fst (gZ ≫ e.inv) f ≫ gZ
        = (Limits.pullback.fst (gZ ≫ e.inv) f ≫ (gZ ≫ e.inv)) ≫ e.hom := by simp
      _ = Limits.pullback.snd (gZ ≫ e.inv) f ≫ (f ≫ e.hom) := by
          rw [hc, CategoryTheory.Category.assoc]
  have hcomm' : Limits.pullback.fst gZ (f ≫ e.hom) ≫ (gZ ≫ e.inv) =
      Limits.pullback.snd gZ (f ≫ e.hom) ≫ f := by
    have hc := Limits.pullback.condition (f := gZ) (g := f ≫ e.hom)
    calc Limits.pullback.fst gZ (f ≫ e.hom) ≫ (gZ ≫ e.inv)
        = (Limits.pullback.fst gZ (f ≫ e.hom) ≫ gZ) ≫ e.inv := by
          rw [CategoryTheory.Category.assoc]
      _ = Limits.pullback.snd gZ (f ≫ e.hom) ≫ f := by
          simp [hc]
  let ei : Limits.pullback (gZ ≫ e.inv) f ≅ Limits.pullback gZ (f ≫ e.hom) :=
    { hom := Limits.pullback.lift _ _ hcomm
      inv := Limits.pullback.lift _ _ hcomm'
      hom_inv_id := by
        apply Limits.pullback.hom_ext <;> simp
      inv_hom_id := by
        apply Limits.pullback.hom_ext <;> simp }
  exact Stacks.AlgebraicGeometry.Space.isQuasiCompactSpace_of_iso B S hS ei h1

private theorem spaceIsLocallyOfFinitePresentation_siteπ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S C : Scheme.{u})
    (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S)
    [TauCeti.AlgebraicGeometry.FamilyOfCurves π] :
    Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B S hS
      (Stacks.AlgebraicGeometry.schemeSpaceMap (siteπ B S C hS hC π)).hom := by
  intro U V a b h ha hb comm
  obtain ⟨a', haa⟩ : ∃ a' : U ⟶ siteC B S C hS hC π, yoneda.map a' = a :=
    ⟨yonedaEquiv a, yonedaEquiv.symm_apply_apply a⟩
  obtain ⟨b', hbb⟩ : ∃ b' : V ⟶ siteS B S hS, yoneda.map b' = b :=
    ⟨yonedaEquiv b, yonedaEquiv.symm_apply_apply b⟩
  have haa : a = yoneda.map a' := haa.symm
  have hbb : b = yoneda.map b' := hbb.symm
  have ha' : AlgebraicGeometry.Etale ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a') := by
    rw [haa] at ha
    exact (Stacks.AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _).mp ha
  have hb' : AlgebraicGeometry.Etale ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b') := by
    rw [hbb] at hb
    exact (Stacks.AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _).mp hb
  have hcomm : h ≫ b' = a' ≫ siteπ B S C hS hC π := by
    have h2 : yoneda.map (h ≫ b') = yoneda.map (a' ≫ siteπ B S C hS hC π) := by
      rw [yoneda.map_comp, yoneda.map_comp, ← haa, ← hbb]
      exact comm
    have hf : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (k : X ⟶ Y), yonedaEquiv (yoneda.map k) = k := by
      intro X Y k
      rw [yonedaEquiv_apply]
      exact CategoryTheory.Category.id_comp k
    rw [← hf (h ≫ b'), ← hf (a' ≫ siteπ B S C hS hC π), h2]
  have hcomp : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h ≫
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b' =
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a' ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (siteπ B S C hS hC π) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hcomm]
  haveI : AlgebraicGeometry.Etale ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a') := ha'
  haveI : AlgebraicGeometry.Etale ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b') := hb'
  haveI : AlgebraicGeometry.LocallyOfFinitePresentation
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (siteπ B S C hS hC π)) := by
    show AlgebraicGeometry.LocallyOfFinitePresentation π
    exact ((TauCeti.AlgebraicGeometry.familyOfCurves_iff π).mp inferInstance).2.2.1
  haveI : AlgebraicGeometry.LocallyOfFinitePresentation
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map a') := by infer_instance
  haveI : AlgebraicGeometry.LocallyOfFinitePresentation
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b') := by
    rw [hcomp]
    infer_instance
  haveI : AlgebraicGeometry.LocallyOfFiniteType ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b') := by
    infer_instance
  exact Stacks.AlgebraicGeometry.locallyOfFinitePresentation_of_comp
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map b')

private theorem spaceIsQuasiSeparated_siteπ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S C : Scheme.{u})
    (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S)
    [TauCeti.AlgebraicGeometry.FamilyOfCurves π] :
    Stacks.AlgebraicGeometry.Space.IsQuasiSeparated B S hS
      (Stacks.AlgebraicGeometry.schemeSpaceMap (siteπ B S C hS hC π)).hom := by
  haveI := Stacks.AlgebraicGeometry.hasPullbacks_bigFppfOver (B := B) (S := S) (hS := hS)
  show Stacks.AlgebraicGeometry.Space.IsQuasiCompact B S hS
    (Limits.pullback.diagonal (yoneda.map (siteπ B S C hS hC π)))
  let e := (Stacks.CategoryTheory.StrictPullback.isPullback_map_pullback yoneda
    (siteπ B S C hS hC π) (siteπ B S C hS hC π)).isoPullback
  have he : e = (Stacks.CategoryTheory.StrictPullback.isPullback_map_pullback yoneda
    (siteπ B S C hS hC π) (siteπ B S C hS hC π)).isoPullback := rfl
  have hde : Limits.pullback.diagonal (yoneda.map (siteπ B S C hS hC π)) =
      yoneda.map (Limits.pullback.diagonal (siteπ B S C hS hC π)) ≫ e.hom := by
    apply Limits.pullback.hom_ext <;>
      simp only [he, CategoryTheory.Category.assoc,
        CategoryTheory.IsPullback.isoPullback_hom_fst,
        CategoryTheory.IsPullback.isoPullback_hom_snd,
        ← yoneda.map_comp, CategoryTheory.Limits.pullback.diagonal,
        CategoryTheory.Limits.pullback.lift_fst, CategoryTheory.Limits.pullback.lift_snd,
        yoneda.map_id]
  rw [hde]
  refine spaceIsQuasiCompact_comp_iso B S hS _ _ ?_
  refine spaceIsQuasiCompact_yonedaMap B S hS _ ?_
  have hpb : CategoryTheory.IsPullback
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Limits.pullback.fst (siteπ B S C hS hC π)
        (siteπ B S C hS hC π)))
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Limits.pullback.snd (siteπ B S C hS hC π)
        (siteπ B S C hS hC π)))
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (siteπ B S C hS hC π))
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (siteπ B S C hS hC π)) :=
    CategoryTheory.IsPullback.map _ (CategoryTheory.IsPullback.of_hasPullback _ _)
  let e2 := hpb.isoPullback
  have he2 : e2 = hpb.isoPullback := rfl
  have hde2' : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
      (Limits.pullback.diagonal (siteπ B S C hS hC π)) ≫ e2.hom =
      Limits.pullback.diagonal ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (siteπ B S C hS hC π)) := by
    apply Limits.pullback.hom_ext
    · simp only [he2, CategoryTheory.Category.assoc,
        CategoryTheory.IsPullback.isoPullback_hom_fst,
        CategoryTheory.IsPullback.isoPullback_hom_snd,
        ← Functor.map_comp, CategoryTheory.Limits.pullback.diagonal,
        CategoryTheory.Limits.pullback.lift_fst, CategoryTheory.Limits.pullback.lift_snd,
        Functor.map_id]
      exact (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_id _
    · simp only [he2, CategoryTheory.Category.assoc,
        CategoryTheory.IsPullback.isoPullback_hom_fst,
        CategoryTheory.IsPullback.isoPullback_hom_snd,
        ← Functor.map_comp, CategoryTheory.Limits.pullback.diagonal,
        CategoryTheory.Limits.pullback.lift_fst, CategoryTheory.Limits.pullback.lift_snd,
        Functor.map_id]
      exact (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_id _
  have hde2 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
      (Limits.pullback.diagonal (siteπ B S C hS hC π)) =
      Limits.pullback.diagonal ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (siteπ B S C hS hC π)) ≫
        e2.inv := by
    rw [← hde2']
    simp only [CategoryTheory.Category.assoc, Iso.hom_inv_id,
      CategoryTheory.Category.comp_id, CategoryTheory.Limits.pullback.diagonalObj]
  rw [hde2]
  haveI : AlgebraicGeometry.IsSeparated
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (siteπ B S C hS hC π)) := by
    show AlgebraicGeometry.IsSeparated π
    infer_instance
  haveI : AlgebraicGeometry.QuasiCompact
      (Limits.pullback.diagonal ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (siteπ B S C hS hC π))) := by
    infer_instance
  haveI : AlgebraicGeometry.QuasiCompact e2.inv := by infer_instance
  infer_instance

theorem spaceIsFinitePresentation_siteπ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S C : Scheme.{u})
    (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S)
    [TauCeti.AlgebraicGeometry.FamilyOfCurves π] :
    Stacks.AlgebraicGeometry.Space.IsFinitePresentation B S hS
      (Stacks.AlgebraicGeometry.schemeSpaceMap (siteπ B S C hS hC π)).hom :=
  ⟨spaceIsLocallyOfFinitePresentation_siteπ B S C hS hC π,
   spaceIsQuasiCompact_yonedaMap B S hS _ (by
     show AlgebraicGeometry.QuasiCompact π
     infer_instance),
   spaceIsQuasiSeparated_siteπ B S C hS hC π⟩


/-- The underlying module of an invertible sheaf is finite locally free in the Stacks
sense, from its rank-one local trivializations. -/
theorem invertibleSheaf_isFiniteLocallyFree {C : Scheme.{u}}
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf C) :
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} N.obj := by
  obtain ⟨q, hq⟩ := N.property.exists_isInvertible
  haveI : q.IsFiniteType := ⟨fun i => by
    haveI : Subsingleton (q.generators i).I := hq.basisSubsingleton i
    exact ⟨Finite.of_injective (fun _ : (q.generators i).I => ())
      (fun a b _ => Subsingleton.elim a b)⟩⟩
  exact ⟨q, hq.isLocallyFreeData, inferInstance⟩

/-- An invertible sheaf on a flat family is flat over the base. -/
private theorem isFlatOver_invertibleSheaf {C S : Scheme.{u}} (π : C ⟶ S)
    [TauCeti.AlgebraicGeometry.FamilyOfCurves π]
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf C) :
    Stacks.AlgebraicGeometry.IsFlatOver π.toLRSHom.toShHom N.obj := by
  haveI := invertibleSheaf_isFiniteLocallyFree N
  exact Stacks.AlgebraicGeometry.VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree π N.obj

/-- The Zariski restriction of the transported invertible sheaf is the sheaf itself. -/
private theorem representedZariskiRestriction_reprToEtaleObj
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S C : Scheme.{u})
    (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S)
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf C) :
    Nonempty (Stacks.AlgebraicGeometry.Space.representedZariskiRestriction B S hS
      (siteC B S C hS hC π)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS _)
      ((Stacks.AlgebraicGeometry.Space.representedZariskiToEtale B S hS
        (siteC B S C hS hC π)).obj N.obj) ≅ N.obj) := by
  have hqc : N.obj.IsQuasicoherent := inferInstance
  have e := Stacks.AlgebraicGeometry.Space.representedZariskiRestriction_representedQuasicoherentIso
    B S hS (siteC B S C hS hC π) N.obj hqc
  have hrw : (Stacks.AlgebraicGeometry.Space.representedZariskiToEtale B S hS
        (siteC B S C hS hC π)).obj N.obj =
      ((Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B S hS
        (siteC B S C hS hC π)).functor.obj ⟨N.obj, hqc⟩).obj :=
    (Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence_functor_obj_obj
      B S hS (siteC B S C hS hC π) N.obj hqc).symm
  rw [hrw]
  exact ⟨e⟩

open scoped Stacks.ModuleStalk in
/-- An invertible sheaf read on the small étale site of its represented space is flat
over the base along the represented structure morphism. -/
theorem spaceIsFlatOver_siteπ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (S C : Scheme.{u}) (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S)
    [TauCeti.AlgebraicGeometry.FamilyOfCurves π]
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf C) :
    Stacks.AlgebraicGeometry.Space.IsFlatOver B S hS
      (Stacks.AlgebraicGeometry.schemeSpace (siteC B S C hS hC π)).property
      (Stacks.AlgebraicGeometry.schemeSpaceMap (siteπ B S C hS hC π)).hom
      ((Stacks.AlgebraicGeometry.Space.representedZariskiToEtale B S hS
        (siteC B S C hS hC π)).obj N.obj) := by
  have hqcN : N.obj.IsQuasicoherent := inferInstance
  have hqc : Stacks.SheafOfModules.IsQuasicoherentOnSite
      ((Stacks.AlgebraicGeometry.Space.representedZariskiToEtale B S hS
        (siteC B S C hS hC π)).obj N.obj) :=
    Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_representedZariskiToEtale B S hS _
      hqcN
  refine Stacks.AlgebraicGeometry.Space.isFlatOver_of_forall_isFlatOverAtPoint B S hS
    (Stacks.AlgebraicGeometry.schemeSpaceMap (siteπ B S C hS hC π)) _ hqc (fun x => ?_)
  obtain ⟨u, hu⟩ : ∃ u : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj
        (siteC B S C hS hC π),
      x = Stacks.AlgebraicGeometry.Space.pointOfEtaleChart B S hS
        (Stacks.AlgebraicGeometry.Space.selfChart B S hS (siteC B S C hS hC π)) u :=
    ⟨Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS _ x, by
      rw [Stacks.AlgebraicGeometry.Space.pointOfEtaleChart_selfChart]
      exact (Equiv.symm_apply_apply _ x).symm⟩
  rw [hu]
  show Stacks.AlgebraicGeometry.Space.IsFlatOverAtPoint B S hS _
    (yoneda.map (siteπ B S C hS hC π)) _ _
  rw [Stacks.AlgebraicGeometry.Space.isFlatOverAtPoint_iff_isFlatOverAt_representedZariskiRestriction
    _ _ _ _ _ hqc u]
  obtain ⟨eN⟩ := representedZariskiRestriction_reprToEtaleObj B S C hS hC π N
  exact (Stacks.AlgebraicGeometry.isFlatOver_iff_of_iso π eN).mpr (isFlatOver_invertibleSheaf π N) u

/-- The represented structure morphism of a proper flat locally finitely presented
curve family is proper as a morphism of algebraic spaces. -/
private theorem spaceIsProper_siteπ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S C : Scheme.{u})
    (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S)
    [TauCeti.AlgebraicGeometry.FamilyOfCurves π] :
    Stacks.AlgebraicGeometry.Space.IsProper B S hS
      (Stacks.AlgebraicGeometry.schemeSpaceMap (siteπ B S C hS hC π)).hom := by
  haveI := Stacks.AlgebraicGeometry.hasPullbacks_bigFppfOver (B := B) (S := S) (hS := hS)
  have hfp := spaceIsFinitePresentation_siteπ B S C hS hC π
  refine ⟨?_, ⟨Stacks.AlgebraicGeometry.Space.isLocallyOfFiniteType_of_isLocallyOfFinitePresentation
      B S hS hfp.1, hfp.2.1⟩, ?_⟩
  · show Stacks.AlgebraicGeometry.Space.IsClosedImmersion B S hS
      (Limits.pullback.diagonal (yoneda.map (siteπ B S C hS hC π)))
    let e := (Stacks.CategoryTheory.StrictPullback.isPullback_map_pullback yoneda
      (siteπ B S C hS hC π) (siteπ B S C hS hC π)).isoPullback
    have he : e = (Stacks.CategoryTheory.StrictPullback.isPullback_map_pullback yoneda
      (siteπ B S C hS hC π) (siteπ B S C hS hC π)).isoPullback := rfl
    have hde : Limits.pullback.diagonal (yoneda.map (siteπ B S C hS hC π)) =
        yoneda.map (Limits.pullback.diagonal (siteπ B S C hS hC π)) ≫ e.hom := by
      apply Limits.pullback.hom_ext <;>
        simp only [he, CategoryTheory.Category.assoc,
          CategoryTheory.IsPullback.isoPullback_hom_fst,
          CategoryTheory.IsPullback.isoPullback_hom_snd,
          ← yoneda.map_comp, CategoryTheory.Limits.pullback.diagonal,
          CategoryTheory.Limits.pullback.lift_fst, CategoryTheory.Limits.pullback.lift_snd,
          yoneda.map_id]
    have hpb : CategoryTheory.IsPullback
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Limits.pullback.fst (siteπ B S C hS hC π)
          (siteπ B S C hS hC π)))
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Limits.pullback.snd (siteπ B S C hS hC π)
          (siteπ B S C hS hC π)))
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (siteπ B S C hS hC π))
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (siteπ B S C hS hC π)) :=
      CategoryTheory.IsPullback.map _ (CategoryTheory.IsPullback.of_hasPullback _ _)
    let e2 := hpb.isoPullback
    have he2 : e2 = hpb.isoPullback := rfl
    have hde2' : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
        (Limits.pullback.diagonal (siteπ B S C hS hC π)) ≫ e2.hom =
        Limits.pullback.diagonal ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (siteπ B S C hS hC π)) := by
      apply Limits.pullback.hom_ext
      · simp only [he2, CategoryTheory.Category.assoc,
          CategoryTheory.IsPullback.isoPullback_hom_fst,
          CategoryTheory.IsPullback.isoPullback_hom_snd,
          ← Functor.map_comp, CategoryTheory.Limits.pullback.diagonal,
          CategoryTheory.Limits.pullback.lift_fst, CategoryTheory.Limits.pullback.lift_snd,
          Functor.map_id]
        exact (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_id _
      · simp only [he2, CategoryTheory.Category.assoc,
          CategoryTheory.IsPullback.isoPullback_hom_fst,
          CategoryTheory.IsPullback.isoPullback_hom_snd,
          ← Functor.map_comp, CategoryTheory.Limits.pullback.diagonal,
          CategoryTheory.Limits.pullback.lift_fst, CategoryTheory.Limits.pullback.lift_snd,
          Functor.map_id]
        exact (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_id _
    have hde2 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
        (Limits.pullback.diagonal (siteπ B S C hS hC π)) =
        Limits.pullback.diagonal ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (siteπ B S C hS hC π)) ≫
          e2.inv := by
      rw [← hde2']
      simp only [CategoryTheory.Category.assoc, Iso.hom_inv_id,
        CategoryTheory.Category.comp_id, CategoryTheory.Limits.pullback.diagonalObj]
    have hdiagπ : AlgebraicGeometry.IsClosedImmersion
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
          (Limits.pullback.diagonal (siteπ B S C hS hC π))) := by
      rw [hde2]
      haveI : AlgebraicGeometry.IsSeparated
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (siteπ B S C hS hC π)) := by
        show AlgebraicGeometry.IsSeparated π
        infer_instance
      infer_instance
    rw [hde]
    refine Stacks.AlgebraicGeometry.Space.isClosedImmersion_comp B S hS _ _ ?_ ?_
    · exact Stacks.AlgebraicGeometry.Space.presheaf_inverseImage_yoneda_map B S hS _ _ hdiagπ
    · refine ⟨CategoryTheory.Functor.relativelyRepresentable.of_isIso yoneda e.hom, ?_⟩
      intro a b g fst snd hsq
      have hsndmap : CategoryTheory.IsIso (yoneda.map snd) :=
        hsq.isIso_snd_of_isIso inferInstance
      haveI : CategoryTheory.IsIso snd :=
        CategoryTheory.isIso_of_reflects_iso snd yoneda
      haveI : CategoryTheory.IsIso ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map snd) := by
        infer_instance
      show AlgebraicGeometry.IsClosedImmersion
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map snd)
      infer_instance
  · show Stacks.AlgebraicGeometry.Space.UniversallyClosed B S hS
      (yoneda.map (siteπ B S C hS hC π))
    refine Stacks.AlgebraicGeometry.Space.universallyClosed_yoneda_map B S hS _ ?_
    show AlgebraicGeometry.UniversallyClosed π
    infer_instance

/-- An invertible sheaf read on the small étale site of its represented space has
proper support over the base along the represented structure morphism. -/
theorem spaceHasProperSupportOver_siteπ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (S C : Scheme.{u}) (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S)
    [TauCeti.AlgebraicGeometry.FamilyOfCurves π]
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf C) :
    Stacks.AlgebraicGeometry.Space.CoherentSituation.HasProperSupportOver
      (Stacks.AlgebraicGeometry.schemeSpaceMap (siteπ B S C hS hC π))
      ((Stacks.AlgebraicGeometry.Space.representedZariskiToEtale B S hS
        (siteC B S C hS hC π)).obj N.obj) := by
  haveI : Stacks.Ample.IsInvertibleModule
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (siteC B S C hS hC π)) N.obj :=
    invertibleSheaf_isInvertibleModule N
  have hsupp : Stacks.AlgebraicGeometry.Space.supportOfSheaf B S hS
        (Stacks.AlgebraicGeometry.schemeSpace (siteC B S C hS hC π)).obj
        ((SheafOfModules.toSheaf _).obj
          ((Stacks.AlgebraicGeometry.Space.representedZariskiToEtale B S hS
            (siteC B S C hS hC π)).obj N.obj)) = Set.univ := by
    rw [Stacks.AlgebraicGeometry.Space.supportOfSheaf_toSheaf_eq_of_iso B S hS (Iso.refl _ :
        ((Stacks.AlgebraicGeometry.Space.representedZariskiToEtale B S hS
          (siteC B S C hS hC π)).obj N.obj) ≅
        ((Stacks.AlgebraicGeometry.Space.representedAssociatedModule B S hS
          (siteC B S C hS hC π)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS _)).obj N.obj))]
    exact Stacks.AlgebraicGeometry.Space.supportOfSheaf_representedAssociatedModule_eq_univ
      B S hS (siteC B S C hS hC π) N.obj
  letI := Stacks.AlgebraicGeometry.Space.pointTopology B S hS
    (Stacks.AlgebraicGeometry.schemeSpace (siteC B S C hS hC π)).obj
  refine ⟨Stacks.AlgebraicGeometry.Space.isLocallyOfFiniteType_of_isLocallyOfFinitePresentation
    B S hS (spaceIsFinitePresentation_siteπ B S C hS hC π).1, hsupp ▸ isClosed_univ, ?_⟩
  exact Stacks.AlgebraicGeometry.Space.isProper_comp' B S hS _ _
    (Stacks.AlgebraicGeometry.schemeSpace (siteC B S C hS hC π)).property
    (Stacks.AlgebraicGeometry.schemeSpace (siteS B S hS)).property
    (Stacks.AlgebraicGeometry.Space.isProper_ι_reducedClosedSubspace B S hS
      (Stacks.AlgebraicGeometry.schemeSpace (siteC B S C hS hC π)).obj
      (Stacks.AlgebraicGeometry.schemeSpace (siteC B S C hS hC π)).property _ _)
    (spaceIsProper_siteπ B S C hS hC π)

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor
