module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.tautologicalInclAtPoint
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_test_pullback_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.scheme_tautological_section_compat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.scheme_tautological_line_base_change_crossing
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjTestPoint
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjTestSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.taut_point_compat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.native_pullback_sections_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.taut_line_compat_rhs

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section Fibre
variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)

/-- The tautological line at a test point and a section, pulled back along the section. -/
private noncomputable def tautFibreLine (x : Y.X.toSchPseudofunctor.CoGrothendieck)
    (t : (stackProjectiveBundleSections hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).obj (op x)) :
    FiniteLocallyFreeSheaf x.base :=
  (FiniteLocallyFreeSheaf.pullback t.1).obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
    (schemeTautologicalLine (dualQuasicoherent (projectiveBundleTestModule hY
      (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
      (projectiveBundlePoint x)))))

/-- The tautological inclusion at a test point and a section, on global sections. -/
private noncomputable def tautFibreIncl (x : Y.X.toSchPseudofunctor.CoGrothendieck)
    (t : (stackProjectiveBundleSections hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).obj (op x)) :
    (tautFibreLine Y hY F hF x t).obj.val.obj (op ⊤) ⟶ F.carrier.val.obj (op x) :=
  (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj t.1 _) ≫
    (Scheme.Modules.pullback t.1).map (schemeTautologicalIncl _) ≫
    (Scheme.Modules.pullbackComp t.1 _).hom.app _ ≫
    (Scheme.Modules.pullbackCongr t.2).hom.app _ ≫
    (Scheme.Modules.pullbackId x.base).hom.app _ ≫
    (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x).hom.hom).val.app (op ⊤) ≫
  ((Scheme.Modules.pullbackId x.base).inv.app (F.pullback x).obj).val.app (op ⊤) ≫
  (F.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))

/-- Over one base scheme, equal fibre objects give the same tautological inclusion. -/
private theorem tautFibreIncl_transport {T : Scheme.{u}}
    {a a' : Y.X.toSchPseudofunctor.obj (.mk (op T))} (h : a = a')
    (t : (stackProjectiveBundleSections hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).obj (op ⟨T, a⟩))
    (t' : (stackProjectiveBundleSections hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).obj (op ⟨T, a'⟩)) (ht : HEq t t') :
    ∃ (h1 : (tautFibreLine Y hY F hF ⟨T, a⟩ t).obj.val.obj (op ⊤) =
          (tautFibreLine Y hY F hF ⟨T, a'⟩ t').obj.val.obj (op ⊤)),
      ∀ (h2 : F.carrier.val.obj (op ⟨T, a⟩) = F.carrier.val.obj (op ⟨T, a'⟩)),
      tautFibreIncl Y hY F hF ⟨T, a⟩ t ≫ eqToHom h2 =
        eqToHom h1 ≫ tautFibreIncl Y hY F hF ⟨T, a'⟩ t' := by
  subst h
  obtain rfl := eq_of_heq ht
  exact ⟨rfl, fun _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩
end Fibre

/-- Gluing an isomorphism onto a square whose vertical maps are identifications. -/
private theorem taut_glue {C : Type*} [Category C] {A A' B D D' : C} (h1 : A = A') (h2 : D = D')
    (f : A ⟶ D) (f' : A' ⟶ D') (hf : f ≫ eqToHom h2 = eqToHom h1 ≫ f')
    (η : A' ≅ B) (w : B ⟶ D') (hw : η.inv ≫ f' = w) :
    (eqToIso h1 ≪≫ η).inv ≫ f ≫ eqToHom h2 = w := by
  subst h1 h2
  simpa [← hw] using congrArg (η.inv ≫ ·) hf

/-- The comparison of tautological lines at a test point of the pulled-back bundle. -/
private theorem tautFibre_pointCompat {S : Scheme.{u}} (Y WOver : StackOver S)
    (hY : IsDeligneMumford Y.X) (hW : IsDeligneMumford WOver.X)
    (incl : StackOver.Hom WOver Y) (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (z : (stackProjectiveBundleStack WOver hW
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback incl.left F))
      (stackFiniteLocallyFree_toEtale_hasRank hW (stackFiniteLocallyFree_pullback incl.left F) ρ
        (fun x t => hF ((Pseudofunctor.CoGrothendieck.map incl.left).obj x) t))).X.toSchPseudofunctor.CoGrothendieck) :
    let FW := stackFiniteLocallyFree_pullback incl.left F
    let hFW : ∀ (x : WOver.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (FW.pullback x).rank t = ρ :=
      fun x t => hF ((Pseudofunctor.CoGrothendieck.map incl.left).obj x) t
    let y := stackProjTestPoint WOver hW _ (stackFiniteLocallyFree_toEtale_hasRank hW FW ρ hFW) z
    let s' := stackProjTestSection WOver hW _ (stackFiniteLocallyFree_toEtale_hasRank hW FW ρ hFW) z
    let s := (nativePullbackSectionsIso Y WOver hY hW incl F hF).hom.app (op y) s'
    ∃ η : (tautFibreLine Y hY F hF ((Pseudofunctor.CoGrothendieck.map incl.left).obj y) s).obj.val.obj (op ⊤) ≅
        (tautFibreLine WOver hW FW hFW y s').obj.val.obj (op ⊤),
      η.inv ≫ tautFibreIncl Y hY F hF ((Pseudofunctor.CoGrothendieck.map incl.left).obj y) s =
        stackTautologicalInclusionApp WOver hW FW hFW (op z) := by
  intro FW hFW y s' s
  obtain ⟨η, hη⟩ := tautPointCompat Y WOver hY hW incl F hF z s rfl
  exact ⟨⟨η.hom.hom.val.app (op ⊤), η.inv.hom.val.app (op ⊤),
    congrArg (fun f => f.hom.val.app (op ⊤)) η.hom_inv_id,
    congrArg (fun f => f.hom.val.app (op ⊤)) η.inv_hom_id⟩, hη⟩

/-- Pointwise tautological line compatibility in step (b) of projective bundle geometry:
for each test point `z` of the projective bundle `PW.1`, the pulled-back tautological line
along `L` at `z` is isomorphic to `tautW.line` at `z`, compatibly with the tautological
inclusions. This is the pointwise step of `tautLineCompat`, proved from
`tautPointCompat` at the corresponding test points. -/
theorem tautLineCompat_point {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {ρ : ℕ} (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ)
    (WOver : StackOver (Spec (CommRingCat.of K))) (hW : IsDeligneMumford WOver.X)
    (incl : StackOver.Hom WOver Y)
    (L : (stackProjectiveBundle WOver hW
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback incl.left F))
        (stackFiniteLocallyFree_toEtale_hasRank hW
          (stackFiniteLocallyFree_pullback incl.left F) ρ
          (fun x t => hF ((Pseudofunctor.CoGrothendieck.map incl.left).obj x) t))).1.X.toSchPseudofunctor ⟶
      (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF)).X.toSchPseudofunctor)
    (hL' : L ≫ (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF)).left =
      (stackProjectiveBundle WOver hW
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback incl.left F))
        (stackFiniteLocallyFree_toEtale_hasRank hW
          (stackFiniteLocallyFree_pullback incl.left F) ρ
          (fun x t => hF ((Pseudofunctor.CoGrothendieck.map incl.left).obj x) t))).2.left ≫
        incl.left)
    (hsecL : ∀ z : (stackProjectiveBundle WOver hW
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback incl.left F))
        (stackFiniteLocallyFree_toEtale_hasRank hW
          (stackFiniteLocallyFree_pullback incl.left F) ρ
          (fun x t => hF ((Pseudofunctor.CoGrothendieck.map incl.left).obj x) t))).1.X.toSchPseudofunctor.CoGrothendieck,
      HEq (stackProjTestSection Y hY.1 (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF)
          ((Pseudofunctor.CoGrothendieck.map L).obj z))
        ((nativePullbackSectionsIso Y WOver hY.1 hW incl F hF).hom.app
          (op (stackProjTestPoint WOver hW
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback incl.left F))
            (stackFiniteLocallyFree_toEtale_hasRank hW
              (stackFiniteLocallyFree_pullback incl.left F) ρ
              (fun x t => hF ((Pseudofunctor.CoGrothendieck.map incl.left).obj x) t)) z))
          (stackProjTestSection WOver hW
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback incl.left F))
            (stackFiniteLocallyFree_toEtale_hasRank hW
              (stackFiniteLocallyFree_pullback incl.left F) ρ
              (fun x t => hF ((Pseudofunctor.CoGrothendieck.map incl.left).obj x) t)) z))) :
    let FW := stackFiniteLocallyFree_pullback incl.left F
    let hFW : ∀ (x : WOver.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (FW.pullback x).rank t = ρ :=
      fun x t => hF ((Pseudofunctor.CoGrothendieck.map incl.left).obj x) t
    let PW := stackProjectiveBundle WOver hW (stackFiniteLocallyFree_toEtale FW)
      (stackFiniteLocallyFree_toEtale_hasRank hW FW ρ hFW)
    let tautW := stackTautologicalLineSubbundle WOver hW FW hFW
    let P := stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF)
    let p := stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF)
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    ∀ z : PW.1.X.toSchPseudofunctor.CoGrothendieck,
      ∃ ηz : (stackFiniteLocallyFree_pullback L taut.line).carrier.val.obj (op z) ≅
          tautW.line.carrier.val.obj (op z),
        ηz.inv ≫ (stackFiniteLocallyFree_pullbackMap L taut.inclusion ≫
          (stackFiniteLocallyFree_pullbackCompIso L p.left F).hom ≫
          eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier) hL') ≫
          (stackFiniteLocallyFree_pullbackCompIso PW.2.left incl.left F).inv).val.app (op z) =
        tautW.inclusion.val.app (op z) := by
  intro FW hFW PW tautW P p taut z
  obtain ⟨η, hη⟩ := tautFibre_pointCompat Y WOver hY.1 hW incl F hF z
  have ha := Functor.congr_obj (congrArg (fun q => (q.app (.mk (op z.base))).toFunctor) hL') z.fiber
  obtain ⟨h1, h2⟩ := tautFibreIncl_transport Y hY.1 F hF ha _ _ (hsecL z)
  have h3 := congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier.val.obj (op z)) hL'
  refine ⟨eqToIso h1 ≪≫ η, ?_⟩
  exact (congrArg (fun g => (eqToIso h1 ≪≫ η).inv ≫ g)
    (tautLineCompat_rhs Y hY F hF WOver hW incl L hL' z)).trans
    (taut_glue h1 h3 _ _ (h2 h3) η _ hη)

end HodgeAtoms.Stack
