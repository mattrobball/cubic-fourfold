module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.canonical_proj_basechange_pointwise_incl
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.canonical_proj_basechange_pointwise
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalInclPullbackMono
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle.api
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w

/-- Two maps into the pullbacks of `F` at two test objects over the same scheme with equal
fibre objects, which agree up to that equality, give the same map on global sections after
the canonical identifications with the sections of `F`. -/
private theorem transport_inclusion_along_fiber_eq {X : StackInGroupoids.{u}}
    (F : StackFiniteLocallyFreeModule X) {T : Scheme.{u}}
    {fa fb : X.toSchPseudofunctor.obj ⟨op T⟩} (h : fa = fb) {N N' : T.Modules}
    (e : N ⟶ N')
    (g : N ⟶ (F.pullback (Pseudofunctor.CoGrothendieck.mk T fa)).obj)
    (g' : N' ⟶ (F.pullback (Pseudofunctor.CoGrothendieck.mk T fb)).obj)
    (hg : HEq (e ≫ g') g)
    (H : F.carrier.val.obj (op (Pseudofunctor.CoGrothendieck.mk T fa)) =
      F.carrier.val.obj (op (Pseudofunctor.CoGrothendieck.mk T fb))) :
    (g.val.app (op ⊤) ≫
        (((Scheme.Modules.pullbackId T).inv.app
            (F.pullback (Pseudofunctor.CoGrothendieck.mk T fa)).obj).val.app (op ⊤) ≫
          (F.pullbackIso (Pseudofunctor.CoGrothendieck.mk T fa)).inv.app
            (op (Over.mk (𝟙 (Pseudofunctor.CoGrothendieck.mk T fa)))))) ≫ eqToHom H =
      e.val.app (op ⊤) ≫ g'.val.app (op ⊤) ≫
        (((Scheme.Modules.pullbackId T).inv.app
            (F.pullback (Pseudofunctor.CoGrothendieck.mk T fb)).obj).val.app (op ⊤) ≫
          (F.pullbackIso (Pseudofunctor.CoGrothendieck.mk T fb)).inv.app
            (op (Over.mk (𝟙 (Pseudofunctor.CoGrothendieck.mk T fb))))) := by
  subst h
  obtain rfl := eq_of_heq hg
  exact (Category.comp_id _).trans (Category.assoc _ _ _)

/-- On global sections at a test point, the tautological inclusion is
the scheme-level inclusion at the point followed by the two comparisons of the ambient
module. -/
private theorem stackTautologicalInclusion_val_app_eq {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X) (F : StackFiniteLocallyFreeModule Y.X)
    {ρ : ℕ} (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ)
    (z : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    (stackTautologicalInclusion Y hY F hF).val.app (op z) =
      (tautologicalInclAtPoint Y hY F hF z).val.app (op ⊤) ≫
        (((Scheme.Modules.pullbackId z.base).inv.app
            (F.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
              (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) z)).obj).val.app (op ⊤) ≫
          (F.pullbackIso (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
              (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) z)).inv.app
            (op (Over.mk (𝟙 (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
              (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) z))))) := by
  exact ModuleCat.hom_ext (LinearMap.ext fun s =>
    stackTautologicalInclusion_val_app_apply Y hY F hF z s)

/-- The comparison of a pulled-back module at a test point, on the identity object of the
slice, is the comparison of the original module at the image point. -/
private theorem stackFiniteLocallyFree_pullback_pullbackIso_inv_app_id
    {W Z : StackInGroupoids.{u}} (g : StackInGroupoids.Hom W Z)
    (M : StackFiniteLocallyFreeModule Z) (x : W.toSchPseudofunctor.CoGrothendieck) :
    ((stackFiniteLocallyFree_pullback g M).pullbackIso x).inv.app (op (Over.mk (𝟙 x))) =
      (M.pullbackIso ((Pseudofunctor.CoGrothendieck.map g).obj x)).inv.app
        (op (Over.mk (𝟙 ((Pseudofunctor.CoGrothendieck.map g).obj x)))) := by
  have h : ∀ (k : (Pseudofunctor.CoGrothendieck.map g).obj x ⟶
      (Pseudofunctor.CoGrothendieck.map g).obj x), k = 𝟙 _ →
      HEq ((M.pullbackIso ((Pseudofunctor.CoGrothendieck.map g).obj x)).inv.app (op (Over.mk k)))
        ((M.pullbackIso ((Pseudofunctor.CoGrothendieck.map g).obj x)).inv.app
          (op (Over.mk (𝟙 ((Pseudofunctor.CoGrothendieck.map g).obj x))))) := by
    rintro k rfl
    rfl
  exact eq_of_heq (h _ ((Pseudofunctor.CoGrothendieck.map g).map_id x))

/-- The description of the tautological inclusion on global sections, for a pulled-back
module, written with the comparisons of the original module at the image point. -/
private theorem stackTautologicalInclusion_val_app_eq_of_pullback {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X) {Z : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y.X Z) (M : StackFiniteLocallyFreeModule Z) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback g M).pullback x).rank t = ρ)
    (z : (stackProjectiveBundleStack Y hY
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M))
      (stackFiniteLocallyFree_toEtale_hasRank hY
        (stackFiniteLocallyFree_pullback g M) ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    let x := (Pseudofunctor.CoGrothendieck.map g).obj
      (stackProjTestPoint Y hY
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M))
        (stackFiniteLocallyFree_toEtale_hasRank hY
          (stackFiniteLocallyFree_pullback g M) ρ hF) z)
    (stackTautologicalInclusion Y hY (stackFiniteLocallyFree_pullback g M) hF).val.app (op z) =
      (tautologicalInclAtPoint Y hY (stackFiniteLocallyFree_pullback g M) hF z).val.app (op ⊤) ≫
        (((Scheme.Modules.pullbackId z.base).inv.app (M.pullback x).obj).val.app (op ⊤) ≫
          (M.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))) := by
  intro x
  refine (stackTautologicalInclusion_val_app_eq Y hY _ hF z).trans ?_
  refine congrArg _ (congrArg _ ?_)
  exact stackFiniteLocallyFree_pullback_pullbackIso_inv_app_id g M _

/-- The tautological inclusion is injective on global sections at every test point. -/
private theorem stackTautologicalInclusion_val_app_mono {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X) (F : StackFiniteLocallyFreeModule Y.X)
    {ρ : ℕ} (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ)
    (z : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    Mono ((stackTautologicalInclusion Y hY F hF).val.app (op z)) := by
  have hmonoIncl : Mono (tautologicalInclAtPoint Y hY F hF z) := by
    let E := projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
      (projectiveBundlePoint (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) z))
    let t := stackProjTestSection Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) z
    let c := stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF
      (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) z)
    let π := Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : z.base.Modules)
    let L : FiniteLocallyFreeSheaf _ :=
      (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine (dualQuasicoherent E))
    have h1 : Mono ((Scheme.Modules.pullback t.1).map (schemeTautologicalIncl E)) :=
      schemeTautologicalIncl_pullback_mono E t.1
    have h2 : IsIso ((Scheme.Modules.pullbackComp t.1 π).hom.app E.obj) :=
      inferInstanceAs (IsIso (((Scheme.Modules.pullbackComp t.1 π).app E.obj).hom))
    have h3 : IsIso ((Scheme.Modules.pullbackCongr t.2).hom.app E.obj) :=
      inferInstanceAs (IsIso (((Scheme.Modules.pullbackCongr t.2).app E.obj).hom))
    have h4 : IsIso ((Scheme.Modules.pullbackId z.base).hom.app E.obj) :=
      inferInstanceAs (IsIso (((Scheme.Modules.pullbackId z.base).app E.obj).hom))
    have h5 : IsIso c.hom.hom :=
      inferInstanceAs (IsIso ((Scheme.Modules.isFiniteLocallyFree z.base).ι.mapIso c).hom)
    have hcomp : Mono (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj t.1 L) ≫
        (Scheme.Modules.pullback t.1).map (schemeTautologicalIncl E) ≫
        (Scheme.Modules.pullbackComp t.1 π).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr t.2).hom.app E.obj ≫
        (Scheme.Modules.pullbackId z.base).hom.app E.obj ≫ c.hom.hom) := by
      refine mono_comp' (IsIso.mono_of_iso _)
        (mono_comp' h1 (mono_comp' ?_ (mono_comp' ?_ (mono_comp' ?_ ?_))))
      · exact @IsIso.mono_of_iso _ _ _ _ _ h2
      · exact @IsIso.mono_of_iso _ _ _ _ _ h3
      · exact @IsIso.mono_of_iso _ _ _ _ _ h4
      · exact @IsIso.mono_of_iso _ _ _ _ _ h5
    exact hcomp
  have hmonoSheaf : Mono (C := SheafOfModules z.base.ringCatSheaf)
      (tautologicalInclAtPoint Y hY F hF z) := hmonoIncl
  have hmonoApp : Mono ((tautologicalInclAtPoint Y hY F hF z).val.app (op ⊤)) :=
    ModuleCat.mono_iff_injective _ |>.mpr (Stacks.SheafOfModules.injective_app_of_mono _ _)
  have hid : Mono (((Scheme.Modules.pullbackId z.base).inv.app
      (F.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) z)).obj).val.app (op ⊤)) :=
    inferInstanceAs (Mono (((SheafOfModules.evaluation _ (op ⊤)).mapIso
      ((Scheme.Modules.pullbackId z.base).app
        (F.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) z)).obj)).inv))
  have hcomp : Mono ((F.pullbackIso (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) z)).inv.app
      (op (Over.mk (𝟙 (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) z))))) :=
    inferInstanceAs (Mono (((PresheafOfModules.evaluation _ _).mapIso
      (F.pullbackIso (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) z))).inv))
  rw [stackTautologicalInclusion_val_app_eq Y hY F hF z]
  exact mono_comp' hmonoApp (mono_comp' hid hcomp)

/-- If a morphism of presheaves of modules factors objectwise through a morphism which is
injective objectwise, by isomorphisms, then these isomorphisms form an isomorphism of
presheaves of modules. -/
private theorem exists_iso_of_app_factor {C : Type*} [Category C] {R : Cᵒᵖ ⥤ RingCat.{v}}
    {M M' N : PresheafOfModules.{w} R} (ψ : M ⟶ N) (i : M' ⟶ N)
    (e : ∀ X, M.obj X ≅ M'.obj X) (h : ∀ X, ψ.app X = (e X).hom ≫ i.app X)
    (hi : ∀ X, Mono (i.app X)) :
    ∃ E : M ≅ M', ψ = E.hom ≫ i := by
  have nat : ∀ {X Z : Cᵒᵖ} (f : X ⟶ Z),
      M.map f ≫ (ModuleCat.restrictScalars (R.map f).hom).map (e Z).hom =
        (e X).hom ≫ M'.map f := by
    intro X Z f
    have hm : Mono ((ModuleCat.restrictScalars (R.map f).hom).map (i.app Z)) := by
      have h1 := hi Z
      rw [ModuleCat.mono_iff_injective] at h1 ⊢
      exact h1
    apply hm.right_cancellation
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← h Z,
      ψ.naturality f, i.naturality f, ← Category.assoc,
      ← h X]
  refine ⟨PresheafOfModules.isoMk e (fun _ _ f => nat f), ?_⟩
  apply PresheafOfModules.hom_ext
  intro X
  exact h X

variable {K : Type u} [Field K]
  (Y : StackOver (Spec (CommRingCat.of K)))
  (hY : IsDeligneMumford Y.X ∧
    dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
  (Y' : StackOver (Spec (CommRingCat.of K)))
  (hY' : IsDeligneMumford Y'.X ∧
    dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
  (u : StackOver.Hom Y' Y)
  (hu : IsProperMorphismDMStacks hY' hY u)
  (F : StackFiniteLocallyFreeModule Y.X)
  {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
    (F.pullback x).rank t = ρ)

include hu

/-- For the canonical projective-bundle base-change morphism (the total-stack
map induced by the canonical section-presheaf identification), forming a
2-Cartesian square, the pullbacks of the tautological line and of the ambient
module are identified with the new tautological data, compatibly with the
tautological inclusions. -/
@[blueprint "stackProjectiveBundle_pullbackMap_cartesian_exists_modules"]
theorem stackProjectiveBundle_pullbackMap_cartesian_exists_modules :
    let uF := stackFiniteLocallyFree_pullback u.left F
    let huF : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (uF.pullback x).rank t = ρ :=
      fun x t => hF ((Pseudofunctor.CoGrothendieck.map u.left).obj x) t
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF
    let uF_et := stackFiniteLocallyFree_toEtale uF
    let huF_et := stackFiniteLocallyFree_toEtale_hasRank hY'.1 uF ρ huF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let p := (stackProjectiveBundleProj Y hY.1 F_et hF_et)
    let P' := (stackProjectiveBundleStack Y' hY'.1 uF_et huF_et)
    let p' := (stackProjectiveBundleProj Y' hY'.1 uF_et huF_et)
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    let taut' := stackTautologicalLineSubbundle Y' hY'.1 uF huF
    ∀ (uP : StackOver.Hom P' P),
      IsTwoCartesian uP.left p'.left p.left u.left →
      uP.left = totalStackPresheafBaseChangeMap u.left
        (stackProjectiveBundleSections hY'.1 uF_et huF_et)
        (stackProjectiveBundleSections hY.1 F_et hF_et)
        (projectiveBundleNativePullbackSections_isoData Y Y' hY.1 hY'.1 u F hF).hom →
      ∃ (e : (stackFiniteLocallyFree_pullback uP.left taut.line).carrier ≅ taut'.line.carrier)
        (a : (stackFiniteLocallyFree_pullback uP.left
          (stackFiniteLocallyFree_pullback p.left F)).carrier ≅
          (stackFiniteLocallyFree_pullback p'.left uF).carrier),
        stackFiniteLocallyFree_pullbackMap uP.left taut.inclusion ≫ a.hom =
          e.hom ≫ taut'.inclusion := by
  intro uF huF F_et hF_et uF_et huF_et P p P' p' taut taut' uP hCart hcan
  let Gsec : (Pseudofunctor.CoGrothendieck Y'.toOver.left.toSchPseudofunctor)ᵒᵖ ⥤ Type u :=
    stackProjectiveBundleSections hY'.1 uF_et huF_et
  let Fsec : (Pseudofunctor.CoGrothendieck Y.toOver.left.toSchPseudofunctor)ᵒᵖ ⥤ Type u :=
    stackProjectiveBundleSections hY.1 F_et hF_et
  let α := projectiveBundleNativePullbackSections_isoData Y Y' hY.1 hY'.1 u F hF
  have hproj : uP.left ≫ p.left = p'.left ≫ u.left := by
    rw [hcan]
    exact totalStackPresheafBaseChangeMap_proj u.left Gsec Fsec α.hom
  let comp₁ : (stackFiniteLocallyFree_pullback uP.left
      (stackFiniteLocallyFree_pullback p.left F)).carrier ≅
      (stackFiniteLocallyFree_pullback (uP.left ≫ p.left) F).carrier :=
    stackFiniteLocallyFree_pullbackCompIso
      (W := P'.X) (Z := P.X) (Y := Y.X) uP.left p.left F
  let comp₂ : (stackFiniteLocallyFree_pullback (uP.left ≫ p.left) F).carrier ≅
      (stackFiniteLocallyFree_pullback (p'.left ≫ u.left) F).carrier :=
    eqToIso (congrArg (fun q =>
      (stackFiniteLocallyFree_pullback q F).carrier) hproj)
  let comp₃ : (stackFiniteLocallyFree_pullback (p'.left ≫ u.left) F).carrier ≅
      (stackFiniteLocallyFree_pullback p'.left uF).carrier :=
    (stackFiniteLocallyFree_pullbackCompIso
      (W := P'.X) (Z := Y'.X) (Y := Y.X) p'.left u.left F).symm
  let a : (stackFiniteLocallyFree_pullback uP.left
      (stackFiniteLocallyFree_pullback p.left F)).carrier ≅
      (stackFiniteLocallyFree_pullback p'.left uF).carrier := comp₁ ≪≫ comp₂ ≪≫ comp₃
  let R := (TauCeti.SheafOfModules.ringCatSheaf
    (StackBigFlatSite.structureSheaf P'.toOver.left.toSchPseudofunctor
      P'.toOver.left.isGroupoid)).obj
  let M : PresheafOfModules R :=
    (stackFiniteLocallyFree_pullback uP.left taut.line).carrier.val
  let M' : PresheafOfModules R := taut'.line.carrier.val
  let eAt : ∀ (y : P'.X.toSchPseudofunctor.CoGrothendieck),
      M.obj (op y) ≅ M'.obj (op y) := fun y =>
    let e := canonicalProjBaseChange_tautLineObjIso Y hY Y' hY' u F hF uP.left hcan y
    { hom := e.hom.hom.val.app (op ⊤)
      inv := e.inv.hom.val.app (op ⊤)
      hom_inv_id := by
        have hcomp : e.hom.hom ≫ e.inv.hom = 𝟙 _ :=
          congrArg (fun φ => φ.hom) e.hom_inv_id
        exact congrArg (fun φ => φ.val.app (op ⊤)) hcomp
      inv_hom_id := by
        have hcomp : e.inv.hom ≫ e.hom.hom = 𝟙 _ :=
          congrArg (fun φ => φ.hom) e.inv_hom_id
        exact congrArg (fun φ => φ.val.app (op ⊤)) hcomp }
  have haApp : ∀ y : P'.X.toSchPseudofunctor.CoGrothendieck,
      a.hom.val.app (op y) =
        eqToHom (congrArg (fun q : P'.X ⟶ Y.X =>
          (stackFiniteLocallyFree_pullback q F).carrier.val.obj (op y)) hproj) := by
    intro y
    have h1 : comp₁.hom.val.app (op y) = 𝟙 _ :=
      stackFiniteLocallyFree_pullbackCompIso_hom_app uP.left p.left F (op y)
    have h3 : comp₃.hom.val.app (op y) = 𝟙 _ := by
      have h := congrArg (fun φ => φ.val.app (op y))
        (stackFiniteLocallyFree_pullbackCompIso p'.left u.left F).hom_inv_id
      have k := stackFiniteLocallyFree_pullbackCompIso_hom_app p'.left u.left F (op y)
      exact ((Category.id_comp _).symm.trans (congrArg (fun f => f ≫
        (stackFiniteLocallyFree_pullbackCompIso p'.left u.left F).inv.val.app (op y)) k.symm)).trans h
    have h2 : ∀ (q q' : P'.X ⟶ Y.X) (e : q = q'),
        (eqToIso (congrArg (fun q => (stackFiniteLocallyFree_pullback q F).carrier) e)).hom.val.app
            (op y) =
          eqToHom (congrArg (fun q : P'.X ⟶ Y.X =>
            (stackFiniteLocallyFree_pullback q F).carrier.val.obj (op y)) e) := by
      intro q q' e
      subst e
      rfl
    exact (congrArg₂ (· ≫ ·) h1 (congrArg₂ (· ≫ ·) (h2 _ _ hproj) h3)).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have hincl_compat : ∀ (y : P'.X.toSchPseudofunctor.CoGrothendieck),
      (stackFiniteLocallyFree_pullbackMap uP.left taut.inclusion).val.app (op y) ≫
          a.hom.val.app (op y) =
        (eAt y).hom ≫ taut'.inclusion.val.app (op y) := by
    intro y
    have hA := canonicalProjBaseChange_tautLineObjIso_incl Y hY Y' hY' u F hF uP.left hcan y
    have hbase : stackProjTestPoint Y hY.1 F_et hF_et
          ((Pseudofunctor.CoGrothendieck.map uP.left).obj y) =
        (Pseudofunctor.CoGrothendieck.map u.left).obj
          (stackProjTestPoint Y' hY'.1 uF_et huF_et y) :=
      canonicalProjBaseChange_testPoint_eq Y hY Y' hY' u F hF uP.left hproj y
    have hfib : (stackProjTestPoint Y hY.1 F_et hF_et
          ((Pseudofunctor.CoGrothendieck.map uP.left).obj y)).fiber =
        ((Pseudofunctor.CoGrothendieck.map u.left).obj
          (stackProjTestPoint Y' hY'.1 uF_et huF_et y)).fiber :=
      eq_of_heq (congr_arg_heq (fun z : Y.X.toSchPseudofunctor.CoGrothendieck => z.fiber) hbase)
    have heAt : (eAt y).hom =
        (canonicalProjBaseChange_tautLineObjIso Y hY Y' hY' u F hF uP.left hcan y).hom.hom.val.app
          (op ⊤) := rfl
    have hi : taut.inclusion.val.app (op ((Pseudofunctor.CoGrothendieck.map uP.left).obj y)) = _ :=
      stackTautologicalInclusion_val_app_eq Y hY.1 F hF
        ((Pseudofunctor.CoGrothendieck.map uP.left).obj y)
    have hi' : taut'.inclusion.val.app (op y) = _ :=
      stackTautologicalInclusion_val_app_eq_of_pullback Y' hY'.1 u.left F huF y
    have hm : (stackFiniteLocallyFree_pullbackMap uP.left taut.inclusion).val.app (op y) =
        taut.inclusion.val.app (op ((Pseudofunctor.CoGrothendieck.map uP.left).obj y)) :=
      congrArg (fun φ => PresheafOfModules.Hom.app φ (op y))
        (stackFiniteLocallyFree_pullbackMap_val uP.left taut.inclusion)
    exact (congrArg₂ (· ≫ ·) (hm.trans hi) (haApp y)).trans
      ((transport_inclusion_along_fiber_eq F hfib _ _ _ hA _).trans
        (congrArg₂ (· ≫ ·) heAt.symm hi'.symm))
  have hincl_mono : ∀ y : P'.X.toSchPseudofunctor.CoGrothendieck,
      Mono (taut'.inclusion.val.app (op y)) := fun y =>
    stackTautologicalInclusion_val_app_mono Y' hY'.1 uF huF y
  obtain ⟨eP, heP⟩ := exists_iso_of_app_factor (M := M) (M' := M')
    (stackFiniteLocallyFree_pullbackMap uP.left taut.inclusion ≫ a.hom).val taut'.inclusion.val
    (fun X => eAt X.unop) (fun X => hincl_compat X.unop) (fun X => hincl_mono X.unop)
  let e₀ : (stackFiniteLocallyFree_pullback uP.left taut.line).carrier ≅ taut'.line.carrier :=
    { hom := ⟨eP.hom⟩
      inv := ⟨eP.inv⟩
      hom_inv_id := SheafOfModules.hom_ext eP.hom_inv_id
      inv_hom_id := SheafOfModules.hom_ext eP.inv_hom_id }
  exact ⟨e₀, a, SheafOfModules.hom_ext heP⟩

end HodgeAtoms.Stack
