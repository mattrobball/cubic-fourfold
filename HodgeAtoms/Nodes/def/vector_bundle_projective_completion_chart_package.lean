module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf
import StacksFrontier.CategoryTheory.Monoidal.InternalHomUnitQuotient
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.trivialDualPullbackIso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphSection_schemeQuot
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveBundle_section_eq_of_quotient
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphSection_schemeQuot_pullback
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphSection_schemeSection_eq
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.schemeTautologicalIncl_pullback_dual
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.CoheratorInternalHom
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedOnComplement
import TauCeti.AlgebraicGeometry.ProjectiveBundle.RankOne
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.schemeDegreeOneQuotient_universalQuotient
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import TauCeti.AlgebraicGeometry.Sites.Big.SmallZariski
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.helpers_2
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_rank_one_isIso
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_lift_equiv
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionSectionSigma
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.pullbackTrivialObjIso_eq_unitIso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_carrier_projection_naturality
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_trivialPullbackIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuotOf_transport_eHom
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphQuot.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuotOf_transport_helper
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuotDefs
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionAffineChart_aux1
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionAffineChart_pre
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionAffineChart_post
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuotDefs.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section ProjectiveCompletionData

attribute [local instance] CategoryTheory.uliftCategory

variable {S : Scheme.{u}} (X : StackOver S) (hX : IsDeligneMumford X.X)
  {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
  (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)

/-- The map `𝒪_T ⟶ E_x` corresponding to the universal section at a test point `v` of `V`. -/
private def projectiveCompletionGraphSection_eHom
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    (v : bundle.total.toSchPseudofunctor.CoGrothendieck) :
    (InvertibleSheaf.toFiniteLocallyFree
        ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v).base).obj
        (InvertibleSheaf.trivial _) ⟶
      E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v) :=
  let x := (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v
  let sBig := (E.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) (bundle.universal.1 (op v))
  let sTop : Γ((E.pullback x).obj, ⊤) :=
    ((Scheme.Modules.pullbackId x.base).hom.app (E.pullback x).obj).val.app (op ⊤) sBig
  ObjectProperty.homMk
    ((InvertibleSheaf.trivialObjIsoUnit x.base).hom ≫
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x).obj).symm sTop)

/-- The top section of `E.pullback x` corresponding to an element of the section presheaf of `E`
at `x`. -/
private def projectiveCompletionTopSectionOfElement
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (e : (PresheafOfModules.presheaf E.carrier.val ⋙
      CategoryTheory.forget AddCommGrpCat).obj (op x)) :
    Γ((E.pullback x).obj, ⊤) :=
  ((Scheme.Modules.pullbackId x.base).hom.app (E.pullback x).obj).val.app (op ⊤)
    ((E.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) e)

/-- The element of the section presheaf of `E` at `x` corresponding to a map
`𝒪_x ⟶ E.pullback x`. -/
private def projectiveCompletionElementOfHom
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (eHom : (InvertibleSheaf.toFiniteLocallyFree x.base).obj
        (InvertibleSheaf.trivial x.base) ⟶ E.pullback x) :
    (PresheafOfModules.presheaf E.carrier.val ⋙
      CategoryTheory.forget AddCommGrpCat).obj (op x) :=
  (E.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))
    (((Scheme.Modules.pullbackId x.base).inv.app (E.pullback x).obj).val.app (op ⊤)
      ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x).obj)
        ((InvertibleSheaf.trivialObjIsoUnit x.base).inv ≫ eHom.hom)))

/-- Naturality of both scheme-level coordinates along a test arrow: the pullbacks of the
coordinates at the point of a section agree, up to the canonical trivial and transition
isomorphisms, with the coordinates at the point of the restricted section. -/
private theorem projectiveCompletionCoordABAtPoint_naturality
    {x' x : X.X.toSchPseudofunctor.CoGrothendieck} (f : x' ⟶ x)
    (s : (stackProjectiveBundleSections hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))).obj (op x))
    (s' : (stackProjectiveBundleSections hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))).obj (op x'))
    (hs' : s' = (stackProjectiveBundleSections hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))).map f.op s) :
    ∃ eL : (Scheme.Modules.pullback f.base).obj
          ((projectiveCompletionTaut X hX E hE).line.pullback
            (projectiveCompletionPointOfSection X hX E hE x s)).obj ≅
          ((projectiveCompletionTaut X hX E hE).line.pullback
            (projectiveCompletionPointOfSection X hX E hE x' s')).obj,
      (Scheme.Modules.pullback f.base).map
          (projectiveCompletionCoordAAtPoint X hX E hE
            (projectiveCompletionPointOfSection X hX E hE x s)) ≫
        (((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            ((stackFiniteLocallyFree_unit X.X).pullback x))).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree x'.base).ι.mapIso
            (finiteLocallyFree_trivialPullbackIso f.base))).hom =
        eL.hom ≫ projectiveCompletionCoordAAtPoint X hX E hE
          (projectiveCompletionPointOfSection X hX E hE x' s') ∧
      (Scheme.Modules.pullback f.base).map
          (projectiveCompletionCoordBAtPoint X hX E hE
            (projectiveCompletionPointOfSection X hX E hE x s)) ≫
        (((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            (E.pullback x))).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree x'.base).ι.mapIso
            (stackFiniteLocallyFree_trans E f))).hom =
        eL.hom ≫ projectiveCompletionCoordBAtPoint X hX E hE
          (projectiveCompletionPointOfSection X hX E hE x' s') := by
  subst s'
  obtain ⟨eL, hL⟩ := projectiveCompletionTautInclAtPoint_naturality X hX E hE f s
  let F := projectiveCompletionBundle X E
  let U := stackFiniteLocallyFree_unit X.X
  have hF : stackFiniteLocallyFree_trans F f =
      finiteLocallyFree_pullbackBiprodIso f.base (E.pullback x) (U.pullback x) ≪≫
        biprod.mapIso (stackFiniteLocallyFree_trans E f) (stackFiniteLocallyFree_trans U f) :=
    stackFiniteLocallyFree_trans_ofTrans _ _ _ _ f
  have hU : stackFiniteLocallyFree_trans U f = finiteLocallyFree_trivialPullbackIso f.base :=
    stackFiniteLocallyFree_trans_ofTrans _ (fun f => finiteLocallyFree_trivialPullbackIso f.base)
      (fun y => finiteLocallyFree_trivialPullbackIso_id y.base)
      (fun f g => finiteLocallyFree_trivialPullbackIso_comp f.base g.base) f
  have hsnd :
      (stackFiniteLocallyFree_trans F f).hom ≫
          (biprod.snd : F.pullback x' ⟶ U.pullback x') =
        (FiniteLocallyFreeSheaf.pullback f.base).map
          (biprod.snd : F.pullback x ⟶ U.pullback x) ≫
          (finiteLocallyFree_trivialPullbackIso f.base).hom := by
    rw [hF, ← hU]
    simp only [finiteLocallyFree_pullbackBiprodIso, Iso.trans_hom, Functor.mapBiprod_hom,
      biprod.mapIso_hom]
    erw [Category.assoc, biprod.map_snd, biprod.lift_snd_assoc] <;> rfl
  have hfst :
      (stackFiniteLocallyFree_trans F f).hom ≫
          (biprod.fst : F.pullback x' ⟶ E.pullback x') =
        (FiniteLocallyFreeSheaf.pullback f.base).map
          (biprod.fst : F.pullback x ⟶ E.pullback x) ≫
          (stackFiniteLocallyFree_trans E f).hom := by
    rw [hF]
    simp only [finiteLocallyFree_pullbackBiprodIso, Iso.trans_hom, Functor.mapBiprod_hom,
      biprod.mapIso_hom]
    erw [Category.assoc, biprod.map_fst, biprod.lift_fst_assoc] <;> rfl
  let K := Scheme.Modules.pullback f.base
  let y := projectiveCompletionPointOfSection X hX E hE x s
  let y' := projectiveCompletionPointOfSection X hX E hE x'
    ((stackProjectiveBundleSections hX (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hX F (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))).map f.op s)
  let i := tautologicalInclAtPoint X hX F (stackFiniteLocallyFree_biprod_unit_rank E hE) y
  let i' := tautologicalInclAtPoint X hX F (stackFiniteLocallyFree_biprod_unit_rank E hE) y'
  have compose {N : StackFiniteLocallyFreeModule X.X}
      (p : F.pullback x ⟶ N.pullback x) (p' : F.pullback x' ⟶ N.pullback x')
      (e : (FiniteLocallyFreeSheaf.pullback f.base).obj (N.pullback x) ≅ N.pullback x')
      (hp : (stackFiniteLocallyFree_trans F f).hom ≫ p' =
        (FiniteLocallyFreeSheaf.pullback f.base).map p ≫ e.hom) :
      K.map (i ≫ p.hom) ≫
        (((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (N.pullback x))).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree x'.base).ι.mapIso e)).hom =
        eL.hom ≫ (i' ≫ p'.hom) := by
    have hp' := congrArg (fun m => m.hom) hp
    change _ ≫ _ = ((FiniteLocallyFreeSheaf.pullback f.base).map p).hom ≫ e.hom.hom at hp'
    rw [FiniteLocallyFreeSheaf.pullback_map_hom] at hp'
    have hp'' := congrArg
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (F.pullback x)).symm ≫ ·) hp'
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hp''
    change K.map (i ≫ p.hom) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (N.pullback x)).symm ≫
        e.hom.hom = _
    erw [K.map_comp i p.hom, Category.assoc, ← hp'']
    have hL' : K.map i ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (F.pullback x)).symm ≫
        (stackFiniteLocallyFree_trans F f).hom.hom = eL.hom ≫ i' := hL
    exact (reassoc_of% hL') p'.hom
  refine ⟨eL, ?_, ?_⟩
  · rw [projectiveCompletionCoordAAtPoint_eq, projectiveCompletionCoordAAtPoint_eq]
    exact compose biprod.snd biprod.snd (finiteLocallyFree_trivialPullbackIso f.base) hsnd
  · rw [projectiveCompletionCoordBAtPoint_eq, projectiveCompletionCoordBAtPoint_eq]
    exact compose biprod.fst biprod.fst (stackFiniteLocallyFree_trans E f) hfst

/-- Dualizing a normalized degree-one quotient factors the pulled-back tautological
inclusion through the chosen line. -/
private theorem schemeTautologicalIncl_pullback_factor
    {T : Scheme.{u}} (D : FiniteLocallyFreeSheaf T)
    (g : (InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T) ⟶ D)
    (s : T ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent D).obj)
    (hs : s ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent D).obj = 𝟙 T)
    (ψ : ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T)).dual.obj ≅
      (Scheme.Modules.pullback s).obj (schemeTautologicalO1 (dualQuasicoherent D)).obj)
    (q : (Scheme.Modules.pullback (𝟙 T)).obj (dualQuasicoherent D).obj ⟶
      ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T)).dual.obj)
    (hqg : q = (Scheme.Modules.pullbackId T).hom.app (dualQuasicoherent D).obj ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map g.op).hom)
    (hψ : (Scheme.Modules.pullbackId T).inv.app (dualQuasicoherent D).obj ≫ q ≫ ψ.hom =
      (Scheme.Modules.pullbackId T).inv.app D.dual.obj ≫
        (Scheme.Modules.pullbackComp s (Scheme.Modules.projectiveBundleπ (dualQuasicoherent D).obj)
          ≪≫ Scheme.Modules.pullbackCongr hs).inv.app D.dual.obj ≫
          (Scheme.Modules.pullback s).map (schemeDegreeOneQuotient D)) :
    ∃ w : (Scheme.Modules.pullback s).obj
        (schemeTautologicalLine (dualQuasicoherent D)).obj ≅ (InvertibleSheaf.trivial T).obj,
      (Scheme.Modules.pullback s).map (schemeTautologicalIncl D) ≫
        (Scheme.Modules.pullbackComp s (Scheme.Modules.projectiveBundleπ (dualQuasicoherent D).obj)
          ≪≫ Scheme.Modules.pullbackCongr hs ≪≫ Scheme.Modules.pullbackId T).hom.app D.obj =
        w.hom ≫ g.hom := by
  have normalize {C : Type (u + 1)} [Category.{u} C] {A B E F : C}
      (i : A ≅ B) (f : B ⟶ E) (q₁ : A ⟶ E) (k : E ⟶ F) (r : B ⟶ F)
      (hq : q₁ = i.hom ≫ f) (h : i.inv ≫ q₁ ≫ k = r) : f ≫ k = r := by
    rw [hq, Category.assoc, Iso.inv_hom_id_assoc] at h
    exact h
  refine (schemeTautologicalIncl_pullback_factor_iff D g s hs).mp ⟨ψ, ?_⟩
  exact normalize (C := Scheme.Modules T)
    ((Scheme.Modules.pullbackId T).app (dualQuasicoherent D).obj)
    (FiniteLocallyFreeSheaf.dualFunctor.map g.op).hom q ψ.hom _ hqg hψ

/-- Transport a factorization of the normalized scheme inclusion through the comparison
between the test module and the Cartesian module. -/
private theorem projectiveCompletionTautInclAtPoint_of_factor
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (s : (stackProjectiveBundleSections hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))).obj (op x))
    (i : (InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base) ⟶
      (projectiveCompletionBundle X E).pullback x) :
    let F := projectiveCompletionBundle X E
    let hF := stackFiniteLocallyFree_biprod_unit_rank E hE
    let Fₑ := stackFiniteLocallyFree_toEtale F
    let hFₑ := stackFiniteLocallyFree_toEtale_hasRank hX F (r + 1) hF
    let D := projectiveBundleTestModule hX Fₑ hFₑ (projectiveBundlePoint x)
    let e := stackProjectiveBundle_testModuleIsoPullbackCompatible X hX F hF x
    let y := projectiveCompletionPointOfSection X hX E hE x s
    ∀ (hs : s.1 ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent D).obj = 𝟙 x.base)
      (w : (Scheme.Modules.pullback s.1).obj
        (schemeTautologicalLine (dualQuasicoherent D)).obj ≅ (InvertibleSheaf.trivial x.base).obj),
      (Scheme.Modules.pullback s.1).map (schemeTautologicalIncl D) ≫
        (Scheme.Modules.pullbackComp s.1 (Scheme.Modules.projectiveBundleπ (dualQuasicoherent D).obj)
          ≪≫ Scheme.Modules.pullbackCongr hs ≪≫ Scheme.Modules.pullbackId x.base).hom.app D.obj =
        w.hom ≫ (i ≫ e.inv).hom →
      ∃ u : ((projectiveCompletionTaut X hX E hE).line.pullback y).obj ≅
          (InvertibleSheaf.trivial x.base).obj,
        tautologicalInclAtPoint X hX F hF y = u.hom ≫ i.hom := by
  dsimp only
  intro hs w hw
  let Dtest := projectiveBundleTestModule hX
    (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
    (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
      (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x)
  let lineFLF := (InvertibleSheaf.toFiniteLocallyFree
    (Scheme.Modules.projectiveBundle (dualQuasicoherent Dtest).obj)).obj
      (schemeTautologicalLine (dualQuasicoherent Dtest))
  let e := stackProjectiveBundle_testModuleIsoPullbackCompatible X hX
    (projectiveCompletionBundle X E) (stackFiniteLocallyFree_biprod_unit_rank E hE) x
  have hinv : e.inv.hom ≫ e.hom.hom = 𝟙 _ :=
    ObjectProperty.isoInv_hom_id_hom e
  let h_eq : ((projectiveCompletionTaut X hX E hE).line.pullback
        (projectiveCompletionPointOfSection X hX E hE x s)).obj =
      (Scheme.Modules.pullback s.1).obj (schemeTautologicalLine (dualQuasicoherent Dtest)).obj :=
    FiniteLocallyFreeSheaf.pullback_obj_obj s.1 lineFLF
  have aux_calc : ∀ {A B K K1 K2 L M N : x.base.Modules}
      (h : A = B) (m : B ⟶ K) (p1 : K ⟶ K1) (p2 : K1 ⟶ K2) (p3 : K2 ⟶ L)
      (eh : L ⟶ M) (ei : M ⟶ L) (wh : B ⟶ N) (ih : N ⟶ M),
      m ≫ (p1 ≫ p2 ≫ p3) = wh ≫ (ih ≫ ei) →
      ei ≫ eh = 𝟙 M →
      eqToHom h ≫ m ≫ p1 ≫ p2 ≫ p3 ≫ eh = (eqToHom h ≫ wh) ≫ ih := by
    rintro A _ K K1 K2 L M N rfl m p1 p2 p3 eh ei wh ih hmp hinv
    simp only [eqToHom_refl, Category.id_comp]
    calc m ≫ p1 ≫ p2 ≫ p3 ≫ eh
        = (m ≫ (p1 ≫ p2 ≫ p3)) ≫ eh := by simp only [Category.assoc]
      _ = (wh ≫ (ih ≫ ei)) ≫ eh := by rw [hmp]
      _ = wh ≫ ih := by simp only [Category.assoc, hinv, Category.comp_id]
  refine ⟨eqToIso h_eq ≪≫ w, ?_⟩
  unfold tautologicalInclAtPoint
  exact aux_calc h_eq
    ((Scheme.Modules.pullback s.1).map (schemeTautologicalIncl Dtest))
    ((Scheme.Modules.pullbackComp s.1
      (Scheme.Modules.projectiveBundleπ (dualQuasicoherent Dtest).obj)).hom.app Dtest.obj)
    ((Scheme.Modules.pullbackCongr hs).hom.app Dtest.obj)
    ((Scheme.Modules.pullbackId x.base).hom.app Dtest.obj)
    e.hom.hom e.inv.hom w.hom i.hom hw hinv

/-- At a graph point, the first coordinate followed by the map corresponding to the
universal section is the second coordinate of the graph section. -/
private theorem projectiveCompletionGraphSection_coordB
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    (v : bundle.total.toSchPseudofunctor.CoGrothendieck) :
    projectiveCompletionCoordAAtPoint X hX E hE
        (projectiveCompletionPointOfSection X hX E hE
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)
          (projectiveCompletionGraphSection X hX E hE bundle v)) ≫
        (projectiveCompletionGraphSection_eHom X hX E bundle v).hom =
      projectiveCompletionCoordBAtPoint X hX E hE
        (projectiveCompletionPointOfSection X hX E hE
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)
          (projectiveCompletionGraphSection X hX E hE bundle v)) := by
  let x := (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v
  let F := projectiveCompletionBundle X E
  let hF := stackFiniteLocallyFree_biprod_unit_rank E hE
  let Fₑ := stackFiniteLocallyFree_toEtale F
  let hFₑ := stackFiniteLocallyFree_toEtale_hasRank hX F (r + 1) hF
  let D := projectiveBundleTestModule hX Fₑ hFₑ (projectiveBundlePoint x)
  let O := (InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base)
  let e := stackProjectiveBundle_testModuleIsoPullbackCompatible X hX F hF x
  let m := projectiveCompletionGraphSection_eHom X hX E bundle v
  let i : O ⟶ F.pullback x := biprod.lift m (𝟙 O)
  let g : O ⟶ D := i ≫ e.inv
  let q := projectiveCompletionGraphQuot X hX E hE bundle v
  let hq := projectiveCompletionGraphQuot_epi X hX E hE bundle v
  let sec := projectiveCompletionGraphSection X hX E hE bundle v
  obtain ⟨hs, ψ, hψ⟩ := projectiveCompletionGraphSection_schemeQuot D q hq
  have hqg : q = (Scheme.Modules.pullbackId x.base).hom.app (dualQuasicoherent D).obj ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map g.op).hom := by
    change _ = _ ≫ (FiniteLocallyFreeSheaf.dualFunctor.map (e.inv.op ≫ i.op)).hom
    erw [Functor.map_comp]
    exact Eq.refl _
  obtain ⟨w, hw⟩ := schemeTautologicalIncl_pullback_factor D g sec.1 hs ψ q hqg hψ
  obtain ⟨u, hu⟩ := projectiveCompletionTautInclAtPoint_of_factor X hX E hE x sec i hs w hw
  let y := projectiveCompletionPointOfSection X hX E hE x sec
  let a : F.pullback x ⟶ O := biprod.snd
  let b : F.pullback x ⟶ E.pullback x := biprod.fst
  rw [projectiveCompletionCoordAAtPoint_eq, projectiveCompletionCoordBAtPoint_eq]
  change (tautologicalInclAtPoint X hX F hF y ≫ a.hom) ≫ m.hom =
    tautologicalInclAtPoint X hX F hF y ≫ b.hom
  have ha : i.hom ≫ a.hom = 𝟙 _ := congrArg (fun k => k.hom) (biprod.lift_snd m (𝟙 O))
  have hb : i.hom ≫ b.hom = m.hom := congrArg (fun k => k.hom) (biprod.lift_fst m (𝟙 O))
  erw [hu]
  have hproj : (i.hom ≫ a.hom) ≫ m.hom = i.hom ≫ b.hom :=
    (congrArg (· ≫ m.hom) ha).trans ((Category.id_comp _).trans hb.symm)
  have h₁ := congrArg (· ≫ m.hom) (Category.assoc u.hom i.hom a.hom)
  have h₂ := Category.assoc u.hom (i.hom ≫ a.hom) m.hom
  have h₃ := congrArg (u.hom ≫ ·) hproj
  have h₄ := (Category.assoc u.hom i.hom b.hom).symm
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- Restricting the universal section along a test arrow corresponds, at the top section
level, to pulling back the associated map `𝒪 ⟶ E_x` and transporting along the transition
isomorphism. -/
private theorem projectiveCompletion_universalRestrict
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    {v : bundle.total.toSchPseudofunctor.CoGrothendieck}
    {x' : X.X.toSchPseudofunctor.CoGrothendieck}
    (f : x' ⟶ (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v) :
    (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        (E.pullback x').obj).symm
        (projectiveCompletionTopSectionOfElement X E x'
          ((PresheafOfModules.presheaf E.carrier.val ⋙
            CategoryTheory.forget AddCommGrpCat).map f.op
              (bundle.universal.1 (op v)))) =
      (InvertibleSheaf.trivialObjIsoUnit x'.base).inv ≫
        (((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            ((stackFiniteLocallyFree_unit X.X).pullback
              ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)))).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree x'.base).ι.mapIso
            (finiteLocallyFree_trivialPullbackIso f.base))).inv ≫
        (Scheme.Modules.pullback f.base).map
          (projectiveCompletionGraphSection_eHom X hX E bundle v).hom ≫
        (((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)))).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree x'.base).ι.mapIso
            (stackFiniteLocallyFree_trans E f))).hom := by
  let y := (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v
  let s := projectiveCompletionTopSectionOfElement X E y (bundle.universal.1 (op v))
  let φ := eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (E.pullback y)).symm ≫
    (stackFiniteLocallyFree_trans E f).hom.hom
  let t := φ.val.app (op ⊤) (f.base.pullbackSections (E.pullback y).obj ⊤ s)
  let back (a : X.X.toSchPseudofunctor.CoGrothendieck)
      (r : Γ((E.pullback a).obj, ⊤)) :=
    (E.pullbackIso a).inv.app (op (Over.mk (𝟙 a)))
      (((Scheme.Modules.pullbackId a.base).inv.app (E.pullback a).obj).val.app (op ⊤) r)
  -- Pass from sections on schemes back to the big site before restricting.
  have hn : back x' t = E.carrier.val.map f.op (back y s) :=
    stackFiniteLocallyFree_carrierProjection_naturality E f.op s
  have hs : back y s = bundle.universal.1 (op v) := by
    let a := (E.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) (bundle.universal.1 (op v))
    have h₁ := congrArg (fun η => (η.app (E.pullback y).obj).val.app (op ⊤) a)
      (Scheme.Modules.pullbackId y.base).hom_inv_id
    have h₂ := congrArg (fun η => (η.app (op (Over.mk (𝟙 y)))) (bundle.universal.1 (op v)))
      (E.pullbackIso y).hom_inv_id
    exact (congrArg (fun z => (E.pullbackIso y).inv.app (op (Over.mk (𝟙 y))) z) h₁).trans h₂
  have ht : projectiveCompletionTopSectionOfElement X E x' (back x' t) = t := by
    let a := ((Scheme.Modules.pullbackId x'.base).inv.app (E.pullback x').obj).val.app (op ⊤) t
    have h₁ := congrArg (fun η => (η.app (op (Over.mk (𝟙 x')))) a)
      (E.pullbackIso x').inv_hom_id
    have h₂ := congrArg (fun η => (η.app (E.pullback x').obj).val.app (op ⊤) t)
      (Scheme.Modules.pullbackId x'.base).inv_hom_id
    exact (congrArg (fun z =>
      ((Scheme.Modules.pullbackId x'.base).hom.app (E.pullback x').obj).val.app (op ⊤) z) h₁).trans h₂
  rw [hs] at hn
  have htop : projectiveCompletionTopSectionOfElement X E x'
      ((PresheafOfModules.presheaf E.carrier.val ⋙ CategoryTheory.forget AddCommGrpCat).map f.op
        (bundle.universal.1 (op v))) = t :=
    (congrArg (projectiveCompletionTopSectionOfElement X E x') hn.symm).trans ht
  have hc : (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x').obj).symm t =
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        ((Scheme.Modules.pullback f.base).obj (E.pullback y).obj)).symm
          (f.base.pullbackSections (E.pullback y).obj ⊤ s) ≫ φ := by
    apply (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
      (E.pullback x').obj).symm_apply_eq.mpr
    erw [Scheme.Modules.unitHomEquivTop_comp, Equiv.apply_symm_apply]
    rfl
  have hu : ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
        ((stackFiniteLocallyFree_unit X.X).pullback y))).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree x'.base).ι.mapIso
        (finiteLocallyFree_trivialPullbackIso f.base)).inv =
      (InvertibleSheaf.pullbackTrivialObjIso f.base).inv := by
    rw [Iso.trans_inv, Iso.symm_inv, eqToIso.hom]
    change (finiteLocallyFree_trivialPullbackIso f.base).inv.hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
        ((stackFiniteLocallyFree_unit X.X).pullback y)) = _
    erw [finiteLocallyFree_trivialPullbackIso_inv_hom, Category.assoc, eqToHom_trans]
    exact Category.comp_id _
  have he : (projectiveCompletionGraphSection_eHom X hX E bundle v).hom =
      (InvertibleSheaf.trivialObjIsoUnit y.base).hom ≫
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback y).obj).symm s := rfl
  rw [htop, hc, Scheme.Modules.unitHomEquivTop_symm_pullbackSections, hu, he,
    pullbackTrivialObjIso_eq_unitIso]
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv]
  let i := InvertibleSheaf.trivialObjIsoUnit y.base
  let j := InvertibleSheaf.trivialObjIsoUnit x'.base
  let F := Scheme.Modules.pullback f.base
  let w := (Scheme.Modules.pullbackObjUnitIso f.base).inv
  let a := (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
    (E.pullback y).obj).symm s
  change (w ≫ F.map a) ≫ φ =
    j.inv ≫ (j.hom ≫ w ≫ F.map i.inv) ≫ F.map (i.hom ≫ a) ≫ φ
  erw [Category.assoc w, Category.assoc j.hom, Iso.inv_hom_id_assoc,
    Category.assoc w, ← Functor.map_comp_assoc, Iso.inv_hom_id_assoc]

private theorem projectiveCompletionAffineChart_exists_eHom
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (s : (stackProjectiveBundleSections hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))).obj (op x))
    (hs : projectiveCompletionInAffineChart X hX E hE x s) :
    ∃ (eHom : (InvertibleSheaf.toFiniteLocallyFree x.base).obj
          (InvertibleSheaf.trivial x.base) ⟶ E.pullback x)
      (hq : Epi (projectiveCompletionGraphQuotOf X hX E hE x eHom)),
      s.1 = projectiveCompletionSectionOfQuot X hX E hE x eHom hq := by
  obtain ⟨eHom, hinc⟩ := projectiveCompletionTautInclAtPoint_eq_lift X hX E hE x s hs
  obtain ⟨hq, hpq, hsTau, hGraph⟩ :=
    projectiveCompletionAffineChart_pre_aux X hX E hE x s hs eHom
  exact ⟨eHom, projectiveCompletionGraphQuotOf_epi X hX E hE x eHom,
    projectiveCompletionSectionOfQuot_eq_of_tautIncl_aux X hX E hE x s hs eHom hinc
      hq hpq hsTau hGraph⟩


/-- Every element of the section presheaf of `E` is, up to an isomorphism of test points of
`X`, the universal section at a test point of `V` (essential surjectivity of
`bundle.represents`). -/
private theorem projectiveCompletion_exists_of_section
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (e : (PresheafOfModules.presheaf E.carrier.val ⋙
      CategoryTheory.forget AddCommGrpCat).obj (op x)) :
    ∃ (v : bundle.total.toSchPseudofunctor.CoGrothendieck)
      (φ : (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v ⟶ x),
      IsIso φ ∧ bundle.universal.1 (op v) =
        (PresheafOfModules.presheaf E.carrier.val ⋙
          CategoryTheory.forget AddCommGrpCat).map φ.op e := by
  let P := PresheafOfModules.presheaf E.carrier.val ⋙ CategoryTheory.forget AddCommGrpCat
  -- The comparison is defined on the opposite of the big site of the total stack.
  let C : bundle.total.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ P.Elements :=
    { obj := fun v => ⟨bundle.universal.1 v⟩
      map := fun a => ⟨(Pseudofunctor.CoGrothendieck.map bundle.proj).op.map a, bundle.universal.2 a⟩ }
  have hC : C.IsEquivalence := by
    have h := bundle.represents
    rw [sectionElementsPrecomp_def] at h
    exact h
  obtain ⟨v, ⟨i⟩⟩ := @Functor.EssSurj.mem_essImage _ _ _ _ _ hC.essSurj
    (Functor.elementsMk P (op x) e)
  let j := (Functor.Elements.π P).mapIso i
  exact ⟨v.unop, j.inv.unop, inferInstanceAs (IsIso j.inv.unop), i.inv.map_val.symm⟩

/-- The two composites of quotient data over a base arrow agree when the upper
entry of the graph is the restriction of the lower entry. -/
private theorem projectiveCompletionGraphQuotOf_transport
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    (v : bundle.total.toSchPseudofunctor.CoGrothendieck)
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (f : (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v ⟶ x)
    (eHom : (InvertibleSheaf.toFiniteLocallyFree x.base).obj
        (InvertibleSheaf.trivial x.base) ⟶ E.pullback x)
    (h : bundle.universal.1 (op v) =
      (PresheafOfModules.presheaf E.carrier.val ⋙
        CategoryTheory.forget AddCommGrpCat).map f.op
          (projectiveCompletionElementOfHom X E x eHom)) :
    let F := projectiveCompletionBundle X E
    let Fₑ := stackFiniteLocallyFree_toEtale F
    let hFₑ := stackFiniteLocallyFree_toEtale_hasRank hX F (r + 1)
      (stackFiniteLocallyFree_biprod_unit_rank E hE)
    let D := (projectiveBundleTestDual hX Fₑ hFₑ x).obj
    (Scheme.Modules.pullbackCongr (Category.id_comp f.base)).inv.app D ≫
      (Scheme.Modules.pullbackComp (𝟙 v.base) f.base).inv.app D ≫
      (Scheme.Modules.pullback (𝟙 v.base)).map
        (projectiveBundleTestDualIso hX Fₑ hFₑ f).hom ≫
      projectiveCompletionGraphQuot X hX E hE bundle v =
    (Scheme.Modules.pullbackCongr (Category.comp_id f.base)).inv.app D ≫
      (Scheme.Modules.pullbackComp f.base (𝟙 x.base)).inv.app D ≫
      (Scheme.Modules.pullback f.base).map (projectiveCompletionGraphQuotOf X hX E hE x eHom) ≫
      (trivialDualPullbackIso f.base).hom := by
  dsimp only
  let xv := (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v
  let eHomV := projectiveCompletionGraphSection_eHom X hX E bundle v
  let e := projectiveCompletionElementOfHom X E x eHom
  let sTopV := projectiveCompletionTopSectionOfElement X E xv (bundle.universal.1 (op v))
  let sTopX := (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x).obj)
    ((InvertibleSheaf.trivialObjIsoUnit x.base).inv ≫ eHom.hom)
  let back (a : X.X.toSchPseudofunctor.CoGrothendieck)
      (z : Γ((E.pullback a).obj, ⊤)) :=
    (E.pullbackIso a).inv.app (op (Over.mk (𝟙 a)))
      (((Scheme.Modules.pullbackId a.base).inv.app (E.pullback a).obj).val.app (op ⊤) z)
  have hbackX : back x sTopX = e := by
    rfl
  let sTopX' := (stackFiniteLocallyFree_trans E f).hom.hom.val.app (op ⊤)
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (E.pullback x)).symm).val.app
        (op ⊤)) (f.base.pullbackSections (E.pullback x).obj ⊤ sTopX))
  have hn := stackFiniteLocallyFree_carrierProjection_naturality E f.op sTopX
  have hn' : back xv sTopX' =
      (PresheafOfModules.presheaf E.carrier.val ⋙
        CategoryTheory.forget AddCommGrpCat).map f.op e :=
    hn.trans (congrArg ((PresheafOfModules.presheaf E.carrier.val ⋙
      CategoryTheory.forget AddCommGrpCat).map f.op) hbackX)
  have hsection : sTopV = projectiveCompletionTopSectionOfElement X E xv
      ((PresheafOfModules.presheaf E.carrier.val ⋙
        CategoryTheory.forget AddCommGrpCat).map f.op e) :=
    congrArg (projectiveCompletionTopSectionOfElement X E xv) h
  have htop_back (a : X.X.toSchPseudofunctor.CoGrothendieck)
      (z : Γ((E.pullback a).obj, ⊤)) :
      projectiveCompletionTopSectionOfElement X E a (back a z) = z := by
    let b := ((Scheme.Modules.pullbackId a.base).inv.app (E.pullback a).obj).val.app (op ⊤) z
    have h₁ := congrArg (fun η => (η.app (op (Over.mk (𝟙 a))) b))
      (E.pullbackIso a).inv_hom_id
    have h₂ := congrArg (fun η => (η.app (E.pullback a).obj).val.app (op ⊤) z)
      (Scheme.Modules.pullbackId a.base).inv_hom_id
    exact (congrArg (fun z => ((Scheme.Modules.pullbackId a.base).hom.app
      (E.pullback a).obj).val.app (op ⊤) z) h₁).trans h₂
  have hTop : sTopX' = sTopV := by
    exact (htop_back xv sTopX').symm.trans
      ((congrArg (projectiveCompletionTopSectionOfElement X E xv) hn').trans hsection.symm)
  have heV : eHomV.hom =
      (InvertibleSheaf.trivialObjIsoUnit xv.base).hom ≫
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback xv).obj).symm sTopV := rfl
  have heX : eHom.hom = (InvertibleSheaf.trivialObjIsoUnit x.base).hom ≫
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x).obj).symm sTopX := by
    dsimp only [sTopX]
    rw [Equiv.symm_apply_apply]
    exact (Iso.hom_inv_id_assoc _ _).symm
  have heHomV := projectiveCompletionGraphSection_eHom_transport_of_topSection_eq
    E f eHomV eHom sTopV sTopX heV heX hTop
  have hquot : projectiveCompletionGraphQuot X hX E hE bundle v =
      projectiveCompletionGraphQuotOf X hX E hE xv eHomV := by
    rw [projectiveCompletionGraphQuot_formula, projectiveCompletionGraphQuotOf_eq]
    rfl
  rw [hquot, projectiveCompletionGraphQuotOf_eq, projectiveCompletionGraphQuotOf_eq]
  exact projectiveCompletionGraphQuotOf_transport_of_eHom_eq X hX E hE f eHomV eHom heHomV

/-- Equality of the two composite quotient maps gives the commutative square of scheme
sections obtained by taking the projectivization of their rank-one targets. -/
private theorem projectiveBundle_graphQuotient_square
    {T' T : Scheme.{u}} (f : T' ⟶ T) (D : QuasicoherentSheaf T)
    (D' : QuasicoherentSheaf T')
    (e : (Scheme.Modules.pullback f).obj D.obj ≅ D'.obj)
    (q : (Scheme.Modules.pullback (𝟙 T)).obj D.obj ⟶
      (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree T).obj
        (InvertibleSheaf.trivial T))).obj)
    (q' : (Scheme.Modules.pullback (𝟙 T')).obj D'.obj ⟶
      (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree T').obj
        (InvertibleSheaf.trivial T'))).obj)
    (hq : Epi q) (hq' : Epi q')
    (h : (Scheme.Modules.pullbackCongr (Category.id_comp f)).inv.app D.obj ≫
        (Scheme.Modules.pullbackComp (𝟙 T') f).inv.app D.obj ≫
        (Scheme.Modules.pullback (𝟙 T')).map e.hom ≫ q' =
      (Scheme.Modules.pullbackCongr (Category.comp_id f)).inv.app D.obj ≫
        (Scheme.Modules.pullbackComp f (𝟙 T)).inv.app D.obj ≫
        (Scheme.Modules.pullback f).map q ≫ (trivialDualPullbackIso f).hom) :
    let O := dualQuasicoherent
      ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))
    let O' := dualQuasicoherent
      ((InvertibleSheaf.toFiniteLocallyFree T').obj (InvertibleSheaf.trivial T'))
    let π := @Scheme.Modules.projectiveBundleπ T O.obj O.property
    let π' := @Scheme.Modules.projectiveBundleπ T' O'.obj O'.property
    (@inv _ _ _ _ π' (projectiveBundleπ_trivialDual_isIso T') ≫
        @Scheme.Modules.projectiveBundleMap.{u} T' T' (𝟙 T') D'.obj O'.obj
          D'.property O'.property q' hq') ≫
      @Scheme.Modules.projectiveBundleMap.{u} T T' f D.obj D'.obj D.property D'.property
        e.hom (@IsIso.epi_of_iso _ _ _ _ _ e.isIso_hom) =
    f ≫ @inv _ _ _ _ π (projectiveBundleπ_trivialDual_isIso T) ≫
      @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) D.obj O.obj
        D.property O.property q hq := by
  classical
  intro O O'
  dsimp only
  have : Epi q := hq
  have : Epi q' := hq'
  have : Epi e.hom := (@IsIso.epi_of_iso _ _ _ _ _ e.isIso_hom)
  have : Epi (trivialDualPullbackIso f).hom :=
    (@IsIso.epi_of_iso _ _ _ _ _ (trivialDualPullbackIso f).isIso_hom)
  have : D.obj.IsQuasicoherent := D.property
  have : D'.obj.IsQuasicoherent := D'.property
  have : O.obj.IsQuasicoherent := O.property
  have : O'.obj.IsQuasicoherent := O'.property
  have : IsIso (@Scheme.Modules.projectiveBundleπ T O.obj O.property) :=
    projectiveBundleπ_trivialDual_isIso T
  have : IsIso (@Scheme.Modules.projectiveBundleπ T' O'.obj O'.property) :=
    projectiveBundleπ_trivialDual_isIso T'
  have epi_map_f_q : Epi ((Scheme.Modules.pullback f).map q) := by
    have := Functor.preservesEpimorphisms_of_adjunction
      (Scheme.Modules.pullbackPushforwardAdjunction f)
    exact Functor.map_epi (Scheme.Modules.pullback f) q
  have epi_map_id_e : Epi ((Scheme.Modules.pullback (𝟙 T')).map e.hom) := by
    have := Functor.preservesEpimorphisms_of_adjunction
      (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 T'))
    exact Functor.map_epi (Scheme.Modules.pullback (𝟙 T')) e.hom
  have hcongr1 : ∀ {A B : Scheme.{u}} {g₁ g₂ : A ⟶ B} (hfg : g₁ = g₂) (M : B.Modules),
      (Scheme.Modules.pullbackCongr hfg.symm).hom.app M =
        (Scheme.Modules.pullbackCongr hfg).inv.app M := by
    intro A B g₁ g₂ hfg M
    cases hfg
    simp [Scheme.Modules.pullbackCongr]
  have : Epi ((Scheme.Modules.pullbackComp (𝟙 T') f).inv.app D.obj ≫
      (Scheme.Modules.pullback (𝟙 T')).map e.hom ≫ q') :=
    epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (NatIso.inv_app_isIso _ _))
      (epi_comp' epi_map_id_e hq')
  have : Epi ((Scheme.Modules.pullbackCongr (Category.comp_id f)).inv.app D.obj ≫
      (Scheme.Modules.pullbackComp f (𝟙 T)).inv.app D.obj ≫
      (Scheme.Modules.pullback f).map q ≫ (trivialDualPullbackIso f).hom) :=
    epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (NatIso.inv_app_isIso _ _))
      (epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (NatIso.inv_app_isIso _ _))
        (epi_comp' epi_map_f_q
          (@IsIso.epi_of_iso _ _ _ _ _ (trivialDualPullbackIso f).isIso_hom)))
  have : Epi ((Scheme.Modules.pullbackComp f (𝟙 T)).inv.app D.obj ≫
      (Scheme.Modules.pullback f).map q ≫ (trivialDualPullbackIso f).hom) :=
    epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (NatIso.inv_app_isIso _ _))
      (epi_comp' epi_map_f_q
        (@IsIso.epi_of_iso _ _ _ _ _ (trivialDualPullbackIso f).isIso_hom))
  have step1 : Scheme.Modules.projectiveBundleMap (𝟙 T') D'.obj O'.obj q' ≫
        Scheme.Modules.projectiveBundleMap f D.obj D'.obj e.hom =
      Scheme.Modules.projectiveBundleMap (𝟙 T' ≫ f) D.obj O'.obj
        ((Scheme.Modules.pullbackComp (𝟙 T') f).inv.app D.obj ≫
          (Scheme.Modules.pullback (𝟙 T')).map e.hom ≫ q') :=
    HodgeAtoms.projectiveBundleMap_comp_pullback_universe (𝟙 T') f D.obj D'.obj O'.obj
      e.hom q'
  have step2 : Scheme.Modules.projectiveBundleMap (𝟙 T' ≫ f) D.obj O'.obj
        ((Scheme.Modules.pullbackComp (𝟙 T') f).inv.app D.obj ≫
          (Scheme.Modules.pullback (𝟙 T')).map e.hom ≫ q') =
      Scheme.Modules.projectiveBundleMap f D.obj O'.obj
        ((Scheme.Modules.pullbackCongr (Category.comp_id f)).inv.app D.obj ≫
          (Scheme.Modules.pullbackComp f (𝟙 T)).inv.app D.obj ≫
          (Scheme.Modules.pullback f).map q ≫ (trivialDualPullbackIso f).hom) := by
    apply HodgeAtoms.projectiveBundleMap_congr_pullback_universe (Category.id_comp f).symm
    rw [hcongr1 (Category.id_comp f) D.obj]
    exact h
  have step3 : Scheme.Modules.projectiveBundleMap f D.obj O'.obj
        ((Scheme.Modules.pullbackCongr (Category.comp_id f)).inv.app D.obj ≫
          (Scheme.Modules.pullbackComp f (𝟙 T)).inv.app D.obj ≫
          (Scheme.Modules.pullback f).map q ≫ (trivialDualPullbackIso f).hom) =
      Scheme.Modules.projectiveBundleMap f O.obj O'.obj (trivialDualPullbackIso f).hom ≫
        Scheme.Modules.projectiveBundleMap (𝟙 T) D.obj O.obj q := by
    have hcomp3 := HodgeAtoms.projectiveBundleMap_comp_pullback_universe f (𝟙 T)
      D.obj O.obj O'.obj q (trivialDualPullbackIso f).hom
    rw [hcomp3]
    apply HodgeAtoms.projectiveBundleMap_congr_pullback_universe (Category.comp_id f)
    have hcancel : (Scheme.Modules.pullbackCongr (Category.comp_id f)).hom.app D.obj ≫
        (Scheme.Modules.pullbackCongr (Category.comp_id f)).inv.app D.obj = 𝟙 _ :=
      Iso.hom_inv_id_app _ _
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hcancel).trans (Category.id_comp _))
  have step4 : @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T' O'.obj O'.property) (projectiveBundleπ_trivialDual_isIso T') ≫
        Scheme.Modules.projectiveBundleMap f O.obj O'.obj (trivialDualPullbackIso f).hom =
      f ≫ @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T O.obj O.property) (projectiveBundleπ_trivialDual_isIso T) := by
    have hπ := AlgebraicGeometry.Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ
      f O.obj O'.obj (trivialDualPullbackIso f).hom
    calc @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T' O'.obj O'.property) (projectiveBundleπ_trivialDual_isIso T') ≫
          Scheme.Modules.projectiveBundleMap f O.obj O'.obj (trivialDualPullbackIso f).hom
        = (@inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T' O'.obj O'.property) (projectiveBundleπ_trivialDual_isIso T') ≫
          Scheme.Modules.projectiveBundleMap f O.obj O'.obj (trivialDualPullbackIso f).hom) ≫
          (@Scheme.Modules.projectiveBundleπ T O.obj O.property) ≫ @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T O.obj O.property) (projectiveBundleπ_trivialDual_isIso T) := by
          simp only [IsIso.hom_inv_id, Category.comp_id]
      _ = @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T' O'.obj O'.property) (projectiveBundleπ_trivialDual_isIso T') ≫
          (Scheme.Modules.projectiveBundleMap f O.obj O'.obj (trivialDualPullbackIso f).hom ≫
            @Scheme.Modules.projectiveBundleπ T O.obj O.property) ≫
          @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T O.obj O.property) (projectiveBundleπ_trivialDual_isIso T) := by
          simp only [Category.assoc]
      _ = @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T' O'.obj O'.property) (projectiveBundleπ_trivialDual_isIso T') ≫
          (@Scheme.Modules.projectiveBundleπ T' O'.obj O'.property ≫ f) ≫
          @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T O.obj O.property) (projectiveBundleπ_trivialDual_isIso T) := by
          rw [hπ]
      _ = f ≫ @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T O.obj O.property) (projectiveBundleπ_trivialDual_isIso T) := by
          simp only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  calc (@inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T' O'.obj O'.property) (projectiveBundleπ_trivialDual_isIso T') ≫
        Scheme.Modules.projectiveBundleMap (𝟙 T') D'.obj O'.obj q') ≫
        Scheme.Modules.projectiveBundleMap f D.obj D'.obj e.hom
      = @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T' O'.obj O'.property) (projectiveBundleπ_trivialDual_isIso T') ≫
        (Scheme.Modules.projectiveBundleMap (𝟙 T') D'.obj O'.obj q' ≫
          Scheme.Modules.projectiveBundleMap f D.obj D'.obj e.hom) := Category.assoc _ _ _
    _ = @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T' O'.obj O'.property) (projectiveBundleπ_trivialDual_isIso T') ≫
        Scheme.Modules.projectiveBundleMap (𝟙 T' ≫ f) D.obj O'.obj
          ((Scheme.Modules.pullbackComp (𝟙 T') f).inv.app D.obj ≫
            (Scheme.Modules.pullback (𝟙 T')).map e.hom ≫ q') := by rw [step1]
    _ = @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T' O'.obj O'.property) (projectiveBundleπ_trivialDual_isIso T') ≫
        Scheme.Modules.projectiveBundleMap f D.obj O'.obj
          ((Scheme.Modules.pullbackCongr (Category.comp_id f)).inv.app D.obj ≫
            (Scheme.Modules.pullbackComp f (𝟙 T)).inv.app D.obj ≫
            (Scheme.Modules.pullback f).map q ≫ (trivialDualPullbackIso f).hom) := by
        rw [step2]
    _ = @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T' O'.obj O'.property) (projectiveBundleπ_trivialDual_isIso T') ≫
        (Scheme.Modules.projectiveBundleMap f O.obj O'.obj (trivialDualPullbackIso f).hom ≫
          Scheme.Modules.projectiveBundleMap (𝟙 T) D.obj O.obj q) := by rw [step3]
    _ = (@inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T' O'.obj O'.property) (projectiveBundleπ_trivialDual_isIso T') ≫
        Scheme.Modules.projectiveBundleMap f O.obj O'.obj (trivialDualPullbackIso f).hom) ≫
        Scheme.Modules.projectiveBundleMap (𝟙 T) D.obj O.obj q := (Category.assoc _ _ _).symm
    _ = (f ≫ @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T O.obj O.property) (projectiveBundleπ_trivialDual_isIso T)) ≫
        Scheme.Modules.projectiveBundleMap (𝟙 T) D.obj O.obj q := by rw [step4]
    _ = f ≫ @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T O.obj O.property) (projectiveBundleπ_trivialDual_isIso T) ≫
        Scheme.Modules.projectiveBundleMap (𝟙 T) D.obj O.obj q := Category.assoc _ _ _

/-- The graph section at `v`, transported along the projective-bundle test map, is the base
map followed by the section induced by the map corresponding to the universal section. -/
private theorem projectiveCompletionGraphSection_map_eq_of_eHom
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    (v : bundle.total.toSchPseudofunctor.CoGrothendieck)
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (φ : (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v ⟶ x)
    (eHom : (InvertibleSheaf.toFiniteLocallyFree x.base).obj
        (InvertibleSheaf.trivial x.base) ⟶ E.pullback x)
    (h : bundle.universal.1 (op v) =
      (PresheafOfModules.presheaf E.carrier.val ⋙
        CategoryTheory.forget AddCommGrpCat).map φ.op
          (projectiveCompletionElementOfHom X E x eHom))
    (hq : Epi (projectiveCompletionGraphQuotOf X hX E hE x eHom)) :
    (projectiveCompletionGraphSection X hX E hE bundle v).1 ≫
        projectiveBundleTestMap hX
          (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
          (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
            (stackFiniteLocallyFree_biprod_unit_rank E hE)) φ =
      φ.base ≫ projectiveCompletionSectionOfQuot X hX E hE x eHom hq := by
  let F := projectiveCompletionBundle X E
  let Fₑ := stackFiniteLocallyFree_toEtale F
  let hFₑ := stackFiniteLocallyFree_toEtale_hasRank hX F (r + 1)
    (stackFiniteLocallyFree_biprod_unit_rank E hE)
  let D := dualQuasicoherent
    (projectiveBundleTestModule hX Fₑ hFₑ (projectiveBundlePoint x))
  let D' := dualQuasicoherent (projectiveBundleTestModule hX Fₑ hFₑ
    (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)))
  rw [projectiveCompletionSectionOfQuot_eq]
  exact projectiveBundle_graphQuotient_square φ.base D D'
    (projectiveBundleTestDualIso hX Fₑ hFₑ φ)
    (projectiveCompletionGraphQuotOf X hX E hE x eHom)
    (projectiveCompletionGraphQuot X hX E hE bundle v)
    hq (projectiveCompletionGraphQuot_epi X hX E hE bundle v)
    (projectiveCompletionGraphQuotOf_transport X hX E hE bundle v x φ eHom h)

/-- The carrier of a Cartesian finite locally free module is zero exactly when every scheme
pullback is zero. -/
private theorem stackFiniteLocallyFree_isZero_carrier_iff
    {Z : StackInGroupoids.{u}} (M : StackFiniteLocallyFreeModule Z) :
    IsZero M.carrier ↔ ∀ y, IsZero (M.pullback y).obj := by
  let R := TauCeti.SheafOfModules.ringCatSheaf
    (Stack.StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)
  have comparison {y z : Z.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ y) :
      M.carrier.val.obj (op z) ≃ Γ((Scheme.Modules.pullback f.base).obj (M.pullback y).obj, ⊤) := by
    let i := (PresheafOfModules.evaluation _ (op (Over.mk f))).mapIso (M.pullbackIso y)
    exact ((CategoryTheory.forget _).mapIso i).toEquiv
  constructor
  · intro h y
    apply (IsZero.iff_id_eq_zero _).mpr
    ext U a
    let f := cartesianLift y.fiber U.ι
    let F := SheafOfModules.evaluation R (op (domainCartesianLift y.fiber U.ι))
    letI : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    have hsub := ModuleCat.subsingleton_of_isZero (F.map_isZero h)
    exact (Scheme.Modules.bigPresheafOpensAddEquiv (M.pullback y).obj U).injective
      ((comparison f).symm.injective (@Subsingleton.elim _ hsub _ _))
  · intro h
    apply (IsZero.iff_id_eq_zero _).mpr
    ext y a
    let F := SheafOfModules.evaluation y.unop.base.ringCatSheaf (op ⊤)
    letI : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    have hsub := ModuleCat.subsingleton_of_isZero (F.map_isZero (h y.unop))
    let j := F.mapIso ((Scheme.Modules.pullbackId y.unop.base).app (M.pullback y.unop).obj)
    exact (comparison (𝟙 y.unop)).injective
      (((CategoryTheory.forget _).mapIso j).toEquiv.injective (@Subsingleton.elim _ hsub _ _))

/-- If the first summand has zero carrier, the second projection of a direct sum of
Cartesian finite locally free modules is an isomorphism. -/
private theorem stackFiniteLocallyFree_biprod_snd_isIso_of_isZero
    {Z : StackInGroupoids.{u}} (M N : StackFiniteLocallyFreeModule Z)
    (h : IsZero M.carrier) :
    IsIso (stackFiniteLocallyFree_biprod_snd M N) := by
  let R := TauCeti.SheafOfModules.ringCatSheaf
    (Stack.StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)
  haveI : IsIso ((SheafOfModules.forget R).map (stackFiniteLocallyFree_biprod_snd M N)) := by
    apply Stacks.PresheafOfModules.isIso_of_isIso_app
    intro y
    let A := M.pullback y.unop
    let B := N.pullback y.unop
    let π : A ⊞ B ⟶ B := biprod.snd
    have hA := (stackFiniteLocallyFree_isZero_carrier_iff M).mp h y.unop
    letI : IsIso π := Stacks.CategoryTheory.Limits.isIso_biprod_snd_of_isZero_fst A B
      (IsZero.of_full_of_faithful_of_isZero (Scheme.Modules.isFiniteLocallyFree y.unop.base).ι A hA)
    have hπ : IsIso (π.hom.val.app (op ⊤)) :=
      @Functor.map_isIso _ _ _ _ _ _
        (SheafOfModules.evaluation y.unop.base.ringCatSheaf (op ⊤)) π.hom
        ((ObjectProperty.isIso_hom_iff π).2 (inferInstanceAs (IsIso π)))
    let I := (SheafOfModules.evaluation y.unop.base.ringCatSheaf (op ⊤)).mapIso
      ((Scheme.Modules.pullbackId y.unop.base).app B.obj)
    let J := (PresheafOfModules.evaluation _ (op (Over.mk (𝟙 y.unop)))).mapIso
      (N.pullbackIso y.unop)
    change IsIso ((stackFiniteLocallyFree_biprod_snd M N).val.app y)
    rw [stackFiniteLocallyFree_biprod_snd_app]
    exact IsIso.comp_isIso' hπ (IsIso.comp_isIso' I.isIso_inv J.isIso_inv)
  exact isIso_of_reflects_iso _ (SheafOfModules.forget R)

/-- Pulling back along a stack morphism preserves isomorphisms of Cartesian finite locally
free modules. -/
private theorem stackFiniteLocallyFree_pullbackMap_isIso
    {W Z : StackInGroupoids.{u}} (p : StackInGroupoids.Hom W Z)
    {M N : StackFiniteLocallyFreeModule Z} (φ : M.carrier ⟶ N.carrier) [IsIso φ] :
    IsIso (stackFiniteLocallyFree_pullbackMap p φ) := by
  let RW := TauCeti.SheafOfModules.ringCatSheaf
    (Stack.StackBigFlatSite.structureSheaf W.toSchPseudofunctor W.isGroupoid)
  let RZ := TauCeti.SheafOfModules.ringCatSheaf
    (Stack.StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)
  haveI : IsIso ((SheafOfModules.forget RW).map (stackFiniteLocallyFree_pullbackMap p φ)) := by
    change IsIso (stackFiniteLocallyFree_pullbackMap p φ).val
    rw [stackFiniteLocallyFree_pullbackMap_val]
    letI : IsIso φ.val := Functor.map_isIso (SheafOfModules.forget RZ) φ
    exact Functor.map_isIso _ φ.val
  exact isIso_of_reflects_iso _ (SheafOfModules.forget RW)

/-- In rank zero the total-space projection of a vector bundle is a fibrewise equivalence. -/
private theorem projectiveCompletion_bundle_proj_isFiberwiseEquiv
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E) (hr : r = 0) :
    bundle.proj.IsFiberwiseEquiv := by
  apply (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr
  have hz : IsZero E.carrier := (stackFiniteLocallyFree_isZero_carrier_iff E).mpr fun x =>
    (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mpr fun t =>
      (bundle.rank_eq x t).trans hr
  have hsub (x : X.X.toSchPseudofunctor.CoGrothendieckᵒᵖ) :
      Subsingleton (E.carrier.val.obj x) := by
    let F := SheafOfModules.evaluation
      (TauCeti.SheafOfModules.ringCatSheaf
        (Stack.StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid)) x
    letI : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    exact ModuleCat.subsingleton_of_isZero (F.map_isZero hz)
  let G := bundle.total.toSchPseudofunctor
  let P := PresheafOfModules.presheaf E.carrier.val ⋙ CategoryTheory.forget AddCommGrpCat
  let C : G.CoGrothendieckᵒᵖ ⥤ P.Elements :=
    { obj := fun v => ⟨bundle.universal.1 v⟩
      map := fun a => ⟨(Pseudofunctor.CoGrothendieck.map bundle.proj).op.map a, bundle.universal.2 a⟩ }
  haveI : C.IsEquivalence := by
    have h := bundle.represents
    rw [sectionElementsPrecomp_def] at h
    exact h
  have fullLift {v w : G.CoGrothendieck} (a : (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v ⟶ (Pseudofunctor.CoGrothendieck.map bundle.proj).obj w) :
      ∃ g : v ⟶ w, (Pseudofunctor.CoGrothendieck.map bundle.proj).map g = a := by
    have hs : Subsingleton (P.obj (C.obj (op v)).obj) := hsub (op ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v))
    let g' : C.obj (op w) ⟶ C.obj (op v) := ⟨a.op, @Subsingleton.elim _ hs _ _⟩
    obtain ⟨g, hg⟩ := C.map_surjective g'
    exact ⟨g.unop, Quiver.Hom.op_inj (congrArg (fun m => m.1) hg)⟩
  have faithfulLift {v w : G.CoGrothendieck} {a b : v ⟶ w}
      (h : (Pseudofunctor.CoGrothendieck.map bundle.proj).map a = (Pseudofunctor.CoGrothendieck.map bundle.proj).map b) : a = b := by
    apply Quiver.Hom.op_inj
    apply C.map_injective
    apply Functor.Elements.hom_ext
    exact congrArg Quiver.Hom.op h
  intro T
  let F := (bundle.proj.app ⟨op T⟩).toFunctor
  let I := ι G T
  let J := ι X.X.toSchPseudofunctor T
  have hI := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful (F := G) T
  have hJ := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful (F := X.X.toSchPseudofunctor) T
  have comm {a b : G.obj ⟨op T⟩} (g : a ⟶ b) :
      (Pseudofunctor.CoGrothendieck.map bundle.proj).map (I.map g) = J.map (F.map g) := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι bundle.proj T g
  letI : F.Faithful := ⟨by
    intro a b g k h
    apply hI.map_injective
    apply faithfulLift
    rw [comm, comm, h]⟩
  letI : F.Full := ⟨by
    intro a b k
    obtain ⟨g, hg⟩ := fullLift (v := I.obj a) (w := I.obj b) (J.map k)
    have hb : g.base = 𝟙 T := congrArg (fun f => f.base) hg
    have vert (g : Pseudofunctor.CoGrothendieck.Hom (I.obj a) (I.obj b))
        (h : g.base = 𝟙 T) : ∃ k' : a ⟶ b, I.map k' = g := by
      obtain ⟨d, u⟩ := g
      change d = 𝟙 T at h
      subst d
      let k' := u ≫ (G.mapId ⟨op T⟩).hom.toNatTrans.app b
      refine ⟨k', Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_⟩
      change k' ≫ (G.mapId ⟨op T⟩).inv.toNatTrans.app b = u ≫ eqToHom _
      have hunit := Iso.hom_inv_id_app (Cat.Hom.toNatIso (G.mapId ⟨op T⟩)) b
      erw [Category.assoc, hunit, Category.comp_id] <;> rfl
    obtain ⟨k', hk'⟩ := vert g hb
    refine ⟨k', hJ.map_injective ?_⟩
    erw [← comm, hk', hg] <;> rfl⟩
  letI : F.EssSurj := ⟨fun x => ⟨(bundle.zero.app ⟨op T⟩).toFunctor.obj x,
    ⟨eqToIso (congrArg (fun p => (p.app ⟨op T⟩).toFunctor.obj x) bundle.proj_zero)⟩⟩⟩
  exact (show F.IsEquivalence from ⟨inferInstance, inferInstance, inferInstance⟩)

/-- In rank zero the projective-bundle projection is a fibrewise equivalence. -/
private theorem projectiveCompletionProjPair_isFiberwiseEquiv (hr : r = 0) :
    (projectiveCompletionProjPair X hX E hE).2.left.IsFiberwiseEquiv := by
  subst r
  have h := stackProjectiveBundle_rank_one_isIso hX
    (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
    (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) 1
      (stackFiniteLocallyFree_biprod_unit_rank E hE))
  letI : IsIso (projectiveCompletionProjPair X hX E hE).2.left := h
  apply (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr
  intro T
  let q := (projectiveCompletionProjPair X hX E hE).2.left
  let e := asIso q
  let c : _ ≅ _ :=
    ⟨q.app ⟨op T⟩, e.inv.app ⟨op T⟩,
      congrArg (fun p => p.app ⟨op T⟩) e.hom_inv_id,
      congrArg (fun p => p.app ⟨op T⟩) e.inv_hom_id⟩
  exact (Cat.equivOfIso c).isEquivalence_functor

/-- The scheme tautological inclusion of a finite locally free sheaf of rank one is
an isomorphism. -/
private theorem schemeTautologicalIncl_isIso_of_rank_one {T : Scheme.{u}}
    (M : FiniteLocallyFreeSheaf T) (hr : ∀ t, M.rank t = 1) :
    IsIso (schemeTautologicalIncl M) := by
  let D := dualQuasicoherent M
  let e := projectiveBundleIsoRelativeProj D
  letI : D.obj.IsQuasicoherent := D.property
  have hInv : SheafOfModules.isInvertible T D.obj :=
    (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one M.dual).2 fun t =>
      (FiniteLocallyFreeSheaf.rank_dual_apply M t).trans (hr t)
  have hQ := schemeDegreeOneQuotient_universalQuotient M
  dsimp only at hQ
  have hU := @ProjectiveBundles.projectiveBundle.isIso_universalQuotient_of_isInvertible
    T D.obj hInv
  have hPull := @Functor.map_isIso _ _ _ _ _ _ (Scheme.Modules.pullback e.hom)
    (ProjectiveBundles.projectiveBundle.universalQuotient T D.obj) hU
  have heq : (Scheme.Modules.pullback e.hom).obj
      (ProjectiveBundles.projectiveBundle.twistingSheaf T D.obj 1).obj =
      (schemeTautologicalO1 D).obj := by
    rfl
  have hIsoQ : IsIso (schemeDegreeOneQuotient M) := by
    rw [← hQ]
    refine IsIso.comp_isIso' (NatIso.hom_app_isIso _ _) ?_
    refine IsIso.comp_isIso' (NatIso.inv_app_isIso _ _) ?_
    exact IsIso.comp_isIso' hPull (eqToIso heq).isIso_hom
  obtain ⟨j, Q, c, hj, hQf, hjdual⟩ := schemeTautologicalIncl_flf M
  haveI : IsIso Q.hom := IsIso.of_isIso_fac_left hQf
  haveI : IsIso Q := (ObjectProperty.isIso_hom_iff _).1 inferInstance
  let P := Scheme.Modules.projectiveBundle (dualQuasicoherent M).obj
  let dual := FiniteLocallyFreeSheaf.dualFunctor (X := P)
  have hD := (FiniteLocallyFreeSheaf.pullbackDualIso
    (Scheme.Modules.projectiveBundleπ (dualQuasicoherent M).obj) M).isIso_hom
  have hQV : IsIso (dual.map j.op ≫ c.hom) := @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ hD
    (inferInstanceAs (IsIso Q)) hjdual
  have hcancel : (dual.map j.op ≫ c.hom) ≫ c.inv = dual.map j.op :=
    (Category.assoc (dual.map j.op) c.hom c.inv).trans
      ((congrArg (dual.map j.op ≫ ·) c.hom_inv_id).trans (Category.comp_id _))
  haveI : IsIso (dual.map j.op) :=
    hcancel ▸ IsIso.comp_isIso' hQV c.isIso_inv
  haveI : dual.IsEquivalence := by
    change (FiniteLocallyFreeSheaf.dualFunctor (X := P)).IsEquivalence
    rw [← FiniteLocallyFreeSheaf.dualEquiv_inverse]
    infer_instance
  haveI : IsIso j.op := isIso_of_reflects_iso j.op dual
  haveI : IsIso j := isIso_of_op j
  haveI : IsIso j.hom := (ObjectProperty.isIso_hom_iff _).2 inferInstance
  rw [← hj]
  infer_instance

/-- In rank zero the first coordinate map `a : L ⟶ 𝒪_P` is an isomorphism. -/
private theorem projectiveCompletionCoordA_isIso_of_rank_zero (hr : r = 0) :
    IsIso (projectiveCompletionCoordA X hX E hE) := by
  subst r
  let q := (projectiveCompletionProjPair X hX E hE).2.left
  let F := projectiveCompletionBundle X E
  let hF := stackFiniteLocallyFree_biprod_unit_rank E hE
  let P := (projectiveCompletionProjPair X hX E hE).1.X
  let R := TauCeti.SheafOfModules.ringCatSheaf
    (Stack.StackBigFlatSite.structureSheaf P.toSchPseudofunctor P.isGroupoid)
  have hEzero : IsZero E.carrier := (stackFiniteLocallyFree_isZero_carrier_iff E).mpr
    fun x => (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).2 (hE x)
  let p := stackFiniteLocallyFree_biprod_snd E (stackFiniteLocallyFree_unit X.X)
  letI : IsIso p := stackFiniteLocallyFree_biprod_snd_isIso_of_isZero E
    (stackFiniteLocallyFree_unit X.X) hEzero
  haveI : IsIso (stackFiniteLocallyFree_pullbackMap q p) :=
    @stackFiniteLocallyFree_pullbackMap_isIso _ _ q _ _ p (inferInstanceAs (IsIso p))
  let i := (projectiveCompletionTaut X hX E hE).inclusion
  have hiMap : IsIso ((SheafOfModules.forget R).map i) := by
    apply Stacks.PresheafOfModules.isIso_of_isIso_app
    intro y
    let x := stackProjTestPoint X hX (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hX F 1 hF) y.unop
    let M := projectiveBundleTestModule hX (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hX F 1 hF) (projectiveBundlePoint x)
    have hM : ∀ t, M.rank t = 1 :=
      (FiniteLocallyFreeSheaf.isConstantRank_iff M 1).mp
        (projectiveBundleTestModule_isConstantRank hX _ _ (projectiveBundlePoint x))
    letI : IsIso (schemeTautologicalIncl M) := schemeTautologicalIncl_isIso_of_rank_one M hM
    let s := stackProjTestSection X hX (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hX F 1 hF) y.unop
    let e := stackProjectiveBundle_testModuleIsoPullbackCompatible X hX F hF x
    have hInc : IsIso (tautologicalInclAtPoint X hX F hF y.unop) := by
      unfold tautologicalInclAtPoint
      dsimp only
      have hp := @Functor.map_isIso _ _ _ _ _ _ (Scheme.Modules.pullback s.1)
        (schemeTautologicalIncl M) (schemeTautologicalIncl_isIso_of_rank_one M hM)
      let π := Scheme.Modules.projectiveBundleπ (dualQuasicoherent M).obj
      let i₀ := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj s.1
        ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine (dualQuasicoherent M))))
      have h₁ := NatIso.hom_app_isIso (Scheme.Modules.pullbackComp s.1 π) M.obj
      have h₂ := NatIso.hom_app_isIso (Scheme.Modules.pullbackCongr s.2) M.obj
      have h₃ := NatIso.hom_app_isIso (Scheme.Modules.pullbackId y.unop.base) M.obj
      have h₄ := (ObjectProperty.isIso_hom_iff e.hom).2 e.isIso_hom
      exact IsIso.comp_isIso' i₀.isIso_hom
        (IsIso.comp_isIso' hp (IsIso.comp_isIso' h₁
          (IsIso.comp_isIso' h₂ (IsIso.comp_isIso' h₃ h₄))))
    have hApp : IsIso ((tautologicalInclAtPoint X hX F hF y.unop).val.app (op ⊤)) :=
      @Functor.map_isIso _ _ _ _ _ _ (SheafOfModules.evaluation y.unop.base.ringCatSheaf (op ⊤))
        (tautologicalInclAtPoint X hX F hF y.unop) hInc
    change IsIso (stackTautologicalInclusionApp X hX F hF y)
    unfold stackTautologicalInclusionApp
    dsimp only
    let I := (SheafOfModules.evaluation x.base.ringCatSheaf (op ⊤)).mapIso
      ((Scheme.Modules.pullbackId x.base).app (F.pullback x).obj)
    let J := (PresheafOfModules.evaluation _ (op (Over.mk (𝟙 x)))).mapIso (F.pullbackIso x)
    exact IsIso.comp_isIso' hApp (IsIso.comp_isIso' I.isIso_inv J.isIso_inv)
  have hR : (SheafOfModules.forget R).ReflectsIsomorphisms := inferInstance
  have hi : IsIso i := @isIso_of_reflects_iso _ _ _ _ _ _ i (SheafOfModules.forget R) hiMap hR
  change IsIso (i ≫ stackFiniteLocallyFree_pullbackMap q p)
  exact IsIso.comp_isIso' hi (inferInstanceAs (IsIso (stackFiniteLocallyFree_pullbackMap q p)))

/-- If `b = 0` then the section `τ` is zero at every test object. -/
private theorem projectiveCompletionSectionTau_apply_eq_zero_of_coordB_eq_zero
    (h : ∀ y, (projectiveCompletionCoordB X hX E hE).val.app y = 0) :
    ∀ U, (projectiveCompletionSectionTau X hX E hE).val.app U = 0 := by
  let P := (projectiveCompletionProjPair X hX E hE).1.X
  let R := TauCeti.SheafOfModules.ringCatSheaf
    (Stack.StackBigFlatSite.structureSheaf P.toSchPseudofunctor P.isGroupoid)
  let b : SheafOfModules.{u} R := (projectiveCompletionTaut X hX E hE).line.carrier
  have hb : projectiveCompletionCoordB X hX E hE = (0 : b ⟶ _) := by
    apply SheafOfModules.Hom.ext
    apply PresheafOfModules.Hom.ext
    funext y
    exact h y
  have ht : projectiveCompletionSectionTau X hX E hE = 0 := by
    rw [projectiveCompletionSectionTau_eq_curry, hb]
    erw [stackFiniteLocallyFree_toEtaleMap_zero
      (M := (projectiveCompletionTaut X hX E hE).line)
      (N := stackFiniteLocallyFree_pullback (projectiveCompletionProjPair X hX E hE).2.left E),
      Functor.map_zero]
    erw [← MonoidalClosed.curry'_uncurry' (0 : _ ⟶ _)]
    congr 1
    erw [MonoidalClosed.uncurry', Stacks.MonoidalClosed.uncurry_eq_zero, comp_zero] <;> rfl
  intro U
  rw [ht]
  rfl











































/-- The graph section determines the vector: if an arrow `f : x' ⟶ x` of the big site of `X`
between the images of two test points `v'`, `v` of `V` carries the graph section of `v` to that of
`v'`, then it carries the universal section at `v` to the universal section at `v'`. -/
@[blueprint "projectiveCompletionGraphSection_determines"]
theorem projectiveCompletionGraphSection_determines
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    {v' v : bundle.total.toSchPseudofunctor.CoGrothendieck}
    (f : (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v' ⟶
      (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)
    (h : (⟨projectiveCompletionGraphSection X hX E hE bundle v',
        projectiveCompletionGraphSection_mem_affineChart X hX E hE bundle v'⟩ :
        (projectiveCompletionAffineChartSections X hX E hE).toFunctor.obj
          (op ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v'))) =
      (projectiveCompletionAffineChartSections X hX E hE).toFunctor.map f.op
        ⟨projectiveCompletionGraphSection X hX E hE bundle v,
          projectiveCompletionGraphSection_mem_affineChart X hX E hE bundle v⟩) :
    bundle.universal.1 (op v') =
      (PresheafOfModules.presheaf E.carrier.val ⋙ CategoryTheory.forget AddCommGrpCat).map f.op
        (bundle.universal.1 (op v)) := by
  have h1 : projectiveCompletionGraphSection X hX E hE bundle v' =
      (stackProjectiveBundleSections hX
        (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
        (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
          (stackFiniteLocallyFree_biprod_unit_rank E hE))).map f.op
        (projectiveCompletionGraphSection X hX E hE bundle v) := by
    simpa using congrArg Subtype.val h
  obtain ⟨eL, hA, hB⟩ := projectiveCompletionCoordABAtPoint_naturality X hX E hE f
    (projectiveCompletionGraphSection X hX E hE bundle v)
    (projectiveCompletionGraphSection X hX E hE bundle v') h1
  have ha_iso : IsIso (projectiveCompletionCoordAAtPoint X hX E hE
      (projectiveCompletionPointOfSection X hX E hE
        ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)
        (projectiveCompletionGraphSection X hX E hE bundle v))) :=
    projectiveCompletionGraphSection_mem_affineChart X hX E hE bundle v
  haveI : IsIso (projectiveCompletionCoordAAtPoint X hX E hE
      (projectiveCompletionPointOfSection X hX E hE
        ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)
        (projectiveCompletionGraphSection X hX E hE bundle v))) := ha_iso
  haveI : IsIso ((Scheme.Modules.pullback f.base).map
      (projectiveCompletionCoordAAtPoint X hX E hE
        (projectiveCompletionPointOfSection X hX E hE
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)
          (projectiveCompletionGraphSection X hX E hE bundle v)))) :=
    ((Scheme.Modules.pullback f.base).mapIso (@asIso _ _ _ _ _ ha_iso)).isIso_hom
  have key : (Scheme.Modules.pullback f.base).map
        (projectiveCompletionGraphSection_eHom X hX E bundle v).hom ≫
      (((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)))).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v').base).ι.mapIso
          (stackFiniteLocallyFree_trans E f))).hom =
      (((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          ((stackFiniteLocallyFree_unit X.X).pullback
            ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)))).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v').base).ι.mapIso
          (finiteLocallyFree_trivialPullbackIso f.base))).hom ≫
        (projectiveCompletionGraphSection_eHom X hX E bundle v').hom := by
    apply (cancel_epi ((Scheme.Modules.pullback f.base).map
      (projectiveCompletionCoordAAtPoint X hX E hE
        (projectiveCompletionPointOfSection X hX E hE
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)
          (projectiveCompletionGraphSection X hX E hE bundle v))))).mp
    have hmapA := ((Scheme.Modules.pullback f.base).map_comp _ _).symm.trans
      (congrArg (Scheme.Modules.pullback f.base).map
        (projectiveCompletionGraphSection_coordB X hX E hE bundle v))
    refine (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
                (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)))).symm ≪≫
              (Scheme.Modules.isFiniteLocallyFree
                ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v').base).ι.mapIso
                (stackFiniteLocallyFree_trans E f))).hom) hmapA)).trans hB).trans ?_
    refine (congrArg (eL.hom ≫ ·)
      (projectiveCompletionGraphSection_coordB X hX E hE bundle v').symm).trans ?_
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (projectiveCompletionGraphSection_eHom X hX E bundle v').hom) hA.symm)).trans ?_
    exact Category.assoc _ _ _
  have he' : (projectiveCompletionGraphSection_eHom X hX E bundle v').hom =
      (InvertibleSheaf.trivialObjIsoUnit
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v').base).hom ≫
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')).obj).symm
          (projectiveCompletionTopSectionOfElement X E
            ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')
            (bundle.universal.1 (op v'))) := rfl
  have hEq : (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')).obj).symm
        (projectiveCompletionTopSectionOfElement X E
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')
          ((PresheafOfModules.presheaf E.carrier.val ⋙
            CategoryTheory.forget AddCommGrpCat).map f.op
              (bundle.universal.1 (op v)))) =
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')).obj).symm
        (projectiveCompletionTopSectionOfElement X E
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')
          (bundle.universal.1 (op v'))) := by
    apply (cancel_epi ((InvertibleSheaf.trivialObjIsoUnit
      ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v').base).hom)).mp
    rw [projectiveCompletion_universalRestrict X hX E bundle f, ← he']
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Category.comp_id]
    have hkey := congrArg (fun t => (((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          ((stackFiniteLocallyFree_unit X.X).pullback
            ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)))).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v').base).ι.mapIso
          (finiteLocallyFree_trivialPullbackIso f.base))).inv ≫ t) key
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at hkey
    exact hkey
  have htop : projectiveCompletionTopSectionOfElement X E
        ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')
        ((PresheafOfModules.presheaf E.carrier.val ⋙
          CategoryTheory.forget AddCommGrpCat).map f.op
            (bundle.universal.1 (op v))) =
      projectiveCompletionTopSectionOfElement X E
        ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')
        (bundle.universal.1 (op v')) :=
    (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop _).symm.injective hEq
  have hinj : Function.Injective (projectiveCompletionTopSectionOfElement X E
      ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')) := by
    have hinj_gen : ∀ {R : Type u} [Ring R] {X Y : ModuleCat.{u} R}
        (f : X ⟶ Y) [IsIso f] {a b : X}, f a = f b → a = b := by
      intro R _ X Y f _ a b h
      have h2 : (inv f) (f a) = (inv f) (f b) := congrArg _ h
      simpa using h2
    intro a b hab
    have hab2 : (((Scheme.Modules.pullbackId
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v').base).hom.app
            (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')).obj).val.app
              (op ⊤))
          (((E.pullbackIso ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')).hom.app
            (op (Over.mk (𝟙 _)))) a) =
        (((Scheme.Modules.pullbackId
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v').base).hom.app
            (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')).obj).val.app
              (op ⊤))
          (((E.pullbackIso ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')).hom.app
            (op (Over.mk (𝟙 _)))) b) := hab
    haveI : IsIso ((E.pullbackIso ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')).hom.app
        (op (Over.mk (𝟙 _)))) :=
      ⟨⟨_, congrArg (fun φ => φ.app (op (Over.mk (𝟙 _))))
          (Iso.hom_inv_id (E.pullbackIso ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v'))),
        congrArg (fun φ => φ.app (op (Over.mk (𝟙 _))))
          (Iso.inv_hom_id (E.pullbackIso ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')))⟩⟩
    haveI : IsIso ((((Scheme.Modules.pullbackId
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v').base).hom.app
            (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')).obj).val.app
              (op ⊤))) :=
      ⟨⟨_, congrArg (fun φ => φ.val.app (op ⊤))
          (Iso.hom_inv_id_app (Scheme.Modules.pullbackId
            ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v').base)
            (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')).obj),
        congrArg (fun φ => φ.val.app (op ⊤))
          (Iso.inv_hom_id_app (Scheme.Modules.pullbackId
            ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v').base)
            (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')).obj)⟩⟩
    exact hinj_gen (f := ((E.pullbackIso ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')).hom.app
          (op (Over.mk (𝟙 _)))))
        (hinj_gen (f := (((Scheme.Modules.pullbackId
          ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v').base).hom.app
            (E.pullback ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v')).obj).val.app
              (op ⊤))) hab2)
  exact (hinj htop).symm

/-- Every section of the standard affine chart is a graph section: for every test point `x` of
`X` and every section `t` of `P_X(E ⊕ 𝒪_X)` over `x` lying in the chart `U`, there are a test
point `v` of `V` and an isomorphism `φ : x_v ⟶ x` of the big site of `X` from its image along
which `t` restricts to the graph section of `v`. -/
@[blueprint "projectiveCompletionAffineChart_exists_graph"]
theorem projectiveCompletionAffineChart_exists_graph
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (t : (projectiveCompletionAffineChartSections X hX E hE).toFunctor.obj (op x)) :
    ∃ (v : bundle.total.toSchPseudofunctor.CoGrothendieck)
      (φ : (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v ⟶ x),
      IsIso φ ∧
        (⟨projectiveCompletionGraphSection X hX E hE bundle v,
          projectiveCompletionGraphSection_mem_affineChart X hX E hE bundle v⟩ :
          (projectiveCompletionAffineChartSections X hX E hE).toFunctor.obj
            (op ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v))) =
        (projectiveCompletionAffineChartSections X hX E hE).toFunctor.map φ.op t := by
  obtain ⟨eHom, hq, hs_eq⟩ := projectiveCompletionAffineChart_exists_eHom X hX E hE x
    t.1 t.2
  obtain ⟨v, φ, hφiso, hv⟩ := projectiveCompletion_exists_of_section X hX E bundle x
    (projectiveCompletionElementOfHom X E x eHom)
  refine ⟨v, φ, hφiso, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply (projectiveBundleTestMap_isPullback hX
    (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
    (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
      (stackFiniteLocallyFree_biprod_unit_rank E hE)) φ).hom_ext
  · show (projectiveCompletionGraphSection X hX E hE bundle v).1 ≫
        projectiveBundleTestMap hX
          (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
          (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
            (stackFiniteLocallyFree_biprod_unit_rank E hE)) φ =
      ((stackProjectiveBundleSections hX
        (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
        (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
          (stackFiniteLocallyFree_biprod_unit_rank E hE))).map φ.op t.1).1 ≫
        projectiveBundleTestMap hX
          (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
          (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
            (stackFiniteLocallyFree_biprod_unit_rank E hE)) φ
    rw [projectiveCompletionGraphSection_map_eq_of_eHom X hX E hE bundle v x φ eHom hv hq,
      ← hs_eq]
    exact ((projectiveBundleTestMap_isPullback hX _ _ φ).lift_fst _ _ _).symm
  · exact ((projectiveCompletionGraphSection X hX E hE bundle v).2).trans
      (((stackProjectiveBundleSections hX
        (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
        (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
          (stackFiniteLocallyFree_biprod_unit_rank E hE))).map φ.op t.1).2).symm

theorem projectiveCompletionGraphMap_isEquiv
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E) (T : Scheme.{u}) :
    ((projectiveCompletionGraphMap X hX E hE bundle).left.app ⟨op T⟩).toFunctor.IsEquivalence :=
  totalStackPresheafLift_fiber_isEquivalence bundle.proj
    (PresheafOfModules.presheaf E.carrier.val ⋙ CategoryTheory.forget AddCommGrpCat)
    (projectiveCompletionAffineChartSections X hX E hE).toFunctor
    bundle.universal bundle.represents
    (fun v => ⟨projectiveCompletionGraphSection X hX E hE bundle v,
      projectiveCompletionGraphSection_mem_affineChart X hX E hE bundle v⟩)
    (fun f => projectiveCompletionGraphSection_natural X hX E hE bundle f)
    (fun f h => projectiveCompletionGraphSection_determines X hX E hE bundle f h)
    (fun x t => projectiveCompletionAffineChart_exists_graph X hX E hE bundle x t) T

set_option backward.isDefEq.respectTransparency false in
theorem projectiveCompletionGraphMap_over_X_naturality
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E) :
    let η : StackInGroupoids.Hom bundle.total X.X :=
      (CategoryTheory.Over.Hom.left
        (CategoryStruct.comp
          (X := StackOver.toOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩)
          (Y := StackOver.toOver (projectiveCompletionAffineChart X hX E hE))
          (Z := StackOver.toOver X)
          (projectiveCompletionGraphMap X hX E hE bundle)
          (CategoryStruct.comp
            (X := StackOver.toOver (projectiveCompletionAffineChart X hX E hE))
            (Y := StackOver.toOver (projectiveCompletionProjPair X hX E hE).1)
            (Z := StackOver.toOver X)
            (projectiveCompletionAffineChartIncl X hX E hE)
            (projectiveCompletionProjPair X hX E hE).2)))
    ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b),
      HEq (η.naturality f) (bundle.proj.naturality f) := by
  intro η a b f
  let Sec := (projectiveCompletionAffineChartSections X hX E hE).toFunctor
  let All := stackProjectiveBundleSections hX
    (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
    (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
      (stackFiniteLocallyFree_biprod_unit_rank E hE))
  let ιs := projectiveCompletionAffineChartSectionsIncl X hX E hE
  have hIQ : totalStackPresheafMap ιs ≫
      totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} All) =
      totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Sec) := by
    simpa [totalStackPresheafMap] using
      totalStackPresheafLift_proj
        (totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Sec)) All
        (fun y => ιs.app (op ⟨y.base, y.fiber.base⟩) y.fiber.fiber.down.as)
        (fun g => totalStackPresheafMap_natural ιs g)
  have hL : totalStackPresheafLift bundle.proj Sec
      (fun v => ⟨projectiveCompletionGraphSection X hX E hE bundle v,
        projectiveCompletionGraphSection_mem_affineChart X hX E hE bundle v⟩)
      (fun g => projectiveCompletionGraphSection_natural X hX E hE bundle g) ≫
      totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Sec) =
      bundle.proj :=
    totalStackPresheafLift_proj _ _ _ _
  have hη : η = bundle.proj :=
    (congrArg
        (fun t =>
          totalStackPresheafLift bundle.proj Sec
            (fun v => ⟨projectiveCompletionGraphSection X hX E hE bundle v,
              projectiveCompletionGraphSection_mem_affineChart X hX E hE bundle v⟩)
            (fun g => projectiveCompletionGraphSection_natural X hX E hE bundle g) ≫ t)
        hIQ).trans hL
  rw [hη]

theorem projectiveCompletionGraphMap_over_X
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E) :
    CategoryStruct.comp
      (X := StackOver.toOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩)
      (Y := StackOver.toOver (projectiveCompletionAffineChart X hX E hE))
      (Z := StackOver.toOver X)
      (projectiveCompletionGraphMap X hX E hE bundle)
      (CategoryStruct.comp
        (X := StackOver.toOver (projectiveCompletionAffineChart X hX E hE))
        (Y := StackOver.toOver (projectiveCompletionProjPair X hX E hE).1)
        (Z := StackOver.toOver X)
        (projectiveCompletionAffineChartIncl X hX E hE)
        (projectiveCompletionProjPair X hX E hE).2) =
      Over.homMk bundle.proj rfl := by
  apply CategoryTheory.Over.OverMorphism.ext
  let η : StackInGroupoids.Hom bundle.total X.X :=
    (CategoryTheory.Over.Hom.left
      (CategoryStruct.comp
        (X := StackOver.toOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩)
        (Y := StackOver.toOver (projectiveCompletionAffineChart X hX E hE))
        (Z := StackOver.toOver X)
        (projectiveCompletionGraphMap X hX E hE bundle)
        (CategoryStruct.comp
          (X := StackOver.toOver (projectiveCompletionAffineChart X hX E hE))
          (Y := StackOver.toOver (projectiveCompletionProjPair X hX E hE).1)
          (Z := StackOver.toOver X)
          (projectiveCompletionAffineChartIncl X hX E hE)
          (projectiveCompletionProjPair X hX E hE).2)))
  change η = bundle.proj
  have happ : η.app = bundle.proj.app := by
    funext a
    ext x
    rfl
  have hnat : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b),
      HEq (η.naturality f) (bundle.proj.naturality f) :=
    projectiveCompletionGraphMap_over_X_naturality X hX E hE bundle
  have strongTrans_ext {η θ : StackInGroupoids.Hom bundle.total X.X}
      (happ : η.app = θ.app)
      (hnat : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b),
        HEq (η.naturality f) (θ.naturality f)) : η = θ := by
    cases η with
    | mk app nat hn hi hc =>
      cases θ with
      | mk app' nat' hn' hi' hc' =>
        have happ' : app = app' := by
          simpa using happ
        subst app'
        have hnat' :
            @Eq (∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b),
              bundle.total.toSchPseudofunctor.map f ≫ app b ≅
                app a ≫ X.X.toSchPseudofunctor.map f) nat nat' := by
          apply funext
          intro a
          apply funext
          intro b
          apply funext
          intro f
          exact eq_of_heq (hnat (a := a) (b := b) f)
        clear hnat
        congr 1
  exact strongTrans_ext happ hnat

theorem projectiveCompletionSectionSigma_proj
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E) :
    CategoryStruct.comp
      (X := StackOver.toOver X)
      (Y := StackOver.toOver (projectiveCompletionProjPair X hX E hE).1)
      (Z := StackOver.toOver X)
      (projectiveCompletionSectionSigma X hX E hE bundle)
      (projectiveCompletionProjPair X hX E hE).2 =
      𝟙 (StackOver.toOver X) := by
  dsimp [projectiveCompletionSectionSigma]
  simp only [Category.assoc]
  rw [projectiveCompletionGraphMap_over_X]
  apply CategoryTheory.Over.OverMorphism.ext
  change bundle.zero.vcomp bundle.proj = 𝟙 X.X
  exact bundle.proj_zero

/-- If a finite locally free module has rank zero, its algebraic vector bundle total space is
equivalent to the base, as are the projective completion and its standard affine chart; the
remaining coordinate maps reduce to the zero-rank identities. -/
theorem projectiveCompletion_rank_zero
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E) (hr : r = 0) :
    IsZero E.carrier ∧
    bundle.proj.IsFiberwiseEquiv ∧
    IsIso (stackFiniteLocallyFree_biprod_snd E (stackFiniteLocallyFree_unit X.X)) ∧
    (projectiveCompletionProjPair X hX E hE).2.left.IsFiberwiseEquiv ∧
    IsIso (projectiveCompletionCoordA X hX E hE) ∧
    (projectiveCompletionAffineChartIncl X hX E hE).left.IsFiberwiseEquiv ∧
    (∀ y, (projectiveCompletionCoordB X hX E hE).val.app y = 0) ∧
    (∀ U, (projectiveCompletionSectionTau X hX E hE).val.app U = 0) := by
  have hzero_pull : ∀ y, IsZero (E.pullback y).obj := by
    intro y
    rw [FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero]
    intro t
    rw [hE y t, hr]
  have hzero : IsZero E.carrier :=
    (stackFiniteLocallyFree_isZero_carrier_iff E).mpr hzero_pull
  have hsnd : IsIso (stackFiniteLocallyFree_biprod_snd E (stackFiniteLocallyFree_unit X.X)) :=
    stackFiniteLocallyFree_biprod_snd_isIso_of_isZero E (stackFiniteLocallyFree_unit X.X) hzero
  have hBapp : ∀ y, (projectiveCompletionCoordB X hX E hE).val.app y = 0 := by
    intro y
    have hz : IsZero (stackFiniteLocallyFree_pullback
        (projectiveCompletionProjPair X hX E hE).2.left E).carrier := by
      apply (stackFiniteLocallyFree_isZero_carrier_iff _).mpr
      intro z
      exact hzero_pull _
    have hzobj : IsZero ((stackFiniteLocallyFree_pullback
        (projectiveCompletionProjPair X hX E hE).2.left E).carrier.val.obj y) := by
      letI : (SheafOfModules.evaluation
          (TauCeti.SheafOfModules.ringCatSheaf
            (Stack.StackBigFlatSite.structureSheaf
              (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor
              (projectiveCompletionProjPair X hX E hE).1.X.isGroupoid)) y).PreservesZeroMorphisms :=
        ⟨by
          intro A B
          ext x
          rfl⟩
      exact (SheafOfModules.evaluation
          (TauCeti.SheafOfModules.ringCatSheaf
            (Stack.StackBigFlatSite.structureSheaf
              (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor
              (projectiveCompletionProjPair X hX E hE).1.X.isGroupoid)) y).map_isZero hz
    exact hzobj.eq_of_tgt _ _
  have hGraph : (projectiveCompletionGraphMap X hX E hE bundle).left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr
      (projectiveCompletionGraphMap_isEquiv X hX E hE bundle)
  have hcomp : StackInGroupoids.Hom.IsFiberwiseEquiv
      ((projectiveCompletionGraphMap X hX E hE bundle).left.vcomp
        ((projectiveCompletionAffineChartIncl X hX E hE).left.vcomp
          (projectiveCompletionProjPair X hX E hE).2.left)) := by
    have h := congrArg Over.Hom.left (projectiveCompletionGraphMap_over_X X hX E hE bundle)
    simp at h
    change _ = bundle.proj at h
    show StackInGroupoids.Hom.IsFiberwiseEquiv
      ((projectiveCompletionGraphMap X hX E hE bundle).left ≫
        (projectiveCompletionAffineChartIncl X hX E hE).left ≫
        (projectiveCompletionProjPair X hX E hE).2.left)
    exact h.symm ▸ projectiveCompletion_bundle_proj_isFiberwiseEquiv X hX E bundle hr
  have hji : StackInGroupoids.Hom.IsFiberwiseEquiv
      ((projectiveCompletionGraphMap X hX E hE bundle).left.vcomp
        (projectiveCompletionAffineChartIncl X hX E hE).left) :=
    StackInGroupoids.Hom.IsFiberwiseEquiv.of_comp_right
      (projectiveCompletionProjPair_isFiberwiseEquiv X hX E hE hr)
      (by
        show StackInGroupoids.Hom.IsFiberwiseEquiv
          (((projectiveCompletionGraphMap X hX E hE bundle).left ≫
              (projectiveCompletionAffineChartIncl X hX E hE).left) ≫
            (projectiveCompletionProjPair X hX E hE).2.left)
        rw [Category.assoc]
        exact hcomp)
  have hIncl : (projectiveCompletionAffineChartIncl X hX E hE).left.IsFiberwiseEquiv :=
    StackInGroupoids.Hom.IsFiberwiseEquiv.of_comp_left hGraph hji
  exact ⟨hzero, projectiveCompletion_bundle_proj_isFiberwiseEquiv X hX E bundle hr, hsnd,
    projectiveCompletionProjPair_isFiberwiseEquiv X hX E hE hr,
    projectiveCompletionCoordA_isIso_of_rank_zero X hX E hE hr,
    hIncl,
    hBapp, projectiveCompletionSectionTau_apply_eq_zero_of_coordB_eq_zero X hX E hE hBapp⟩

/-- The projective completion chart package for a constant-rank finite locally free module `E` on
a Deligne–Mumford stack `X` over a base scheme `S`, together with its vector bundle `V → X` and
zero section `0_V : X → V`: constructs `F₀ = E ⊕ 𝒪_X`, `q : P = P_X(F₀) → X`, `L = 𝒪_P(-1)`,
`a : L → 𝒪_P`, `b : L → q^* E`, the standard affine chart `U ⊆ P` where `a` is an isomorphism,
the canonical isomorphism `j : V → U` over `X`, the section `σ = j ∘ 0_V : X → P`, on `P_et`
the Hom-sheaf `F = Hom_{𝒪_P}(L, q^* E)` with its tautological section `τ : 𝒪_P → F`, and their
open-immersion, equivalence, compatibility, and rank-zero specialization properties. -/
@[blueprint "def.vector_bundle_projective_completion_chart_package"]
def vectorBundleProjectiveCompletionChartPackage
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E) :
    PProd (StackFiniteLocallyFreeModule X.X)
      (PProd ((P : StackOver S) × StackOver.Hom P X)
      (PProd (StackFiniteLocallyFreeModule (projectiveCompletionProjPair X hX E hE).1.X)
      (PProd ((projectiveCompletionTaut X hX E hE).line.carrier ⟶
          (stackFiniteLocallyFree_pullback (projectiveCompletionProjPair X hX E hE).2.left
            (stackFiniteLocallyFree_unit X.X)).carrier)
      (PProd ((projectiveCompletionTaut X hX E hE).line.carrier ⟶
          (stackFiniteLocallyFree_pullback (projectiveCompletionProjPair X hX E hE).2.left E).carrier)
      (PProd (StackOver S)
      (PProd (StackOver.Hom (projectiveCompletionAffineChart X hX E hE)
          (projectiveCompletionProjPair X hX E hE).1)
      (PProd (StackOver.Hom ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
          (projectiveCompletionAffineChart X hX E hE))
      (PProd (StackOver.Hom X (projectiveCompletionProjPair X hX E hE).1)
      (PProd (SheafOfModules.{u + 1}
          (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing
              (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor)))
      (PProd (𝟙_ (SheafOfModules.{u + 1}
          (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing
              (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor))) ⟶
            projectiveCompletionHomSheaf X hX E hE)
      (representableOpenImmersion
          (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor
          (projectiveCompletionAffineChart X hX E hE).X.toSchPseudofunctor
          (projectiveCompletionAffineChartIncl X hX E hE).left ∧
        (projectiveCompletionGraphMap X hX E hE bundle).left.IsFiberwiseEquiv ∧
        (CategoryStruct.comp
          (X := StackOver.toOver ⟨bundle.total, bundle.proj.vcomp X.toBase⟩)
          (Y := StackOver.toOver (projectiveCompletionAffineChart X hX E hE))
          (Z := StackOver.toOver X)
          (projectiveCompletionGraphMap X hX E hE bundle)
          (CategoryStruct.comp
            (X := StackOver.toOver (projectiveCompletionAffineChart X hX E hE))
            (Y := StackOver.toOver (projectiveCompletionProjPair X hX E hE).1)
            (Z := StackOver.toOver X)
            (projectiveCompletionAffineChartIncl X hX E hE)
            (projectiveCompletionProjPair X hX E hE).2) =
          Over.homMk bundle.proj rfl) ∧
        (CategoryStruct.comp
          (X := StackOver.toOver X)
          (Y := StackOver.toOver (projectiveCompletionProjPair X hX E hE).1)
          (Z := StackOver.toOver X)
          (projectiveCompletionSectionSigma X hX E hE bundle)
          (projectiveCompletionProjPair X hX E hE).2 =
          𝟙 (StackOver.toOver X)) ∧
        (r = 0 →
          IsZero E.carrier ∧
          bundle.proj.IsFiberwiseEquiv ∧
          IsIso (stackFiniteLocallyFree_biprod_snd E (stackFiniteLocallyFree_unit X.X)) ∧
          (projectiveCompletionProjPair X hX E hE).2.left.IsFiberwiseEquiv ∧
          IsIso (projectiveCompletionCoordA X hX E hE) ∧
          (projectiveCompletionAffineChartIncl X hX E hE).left.IsFiberwiseEquiv ∧
          (∀ y, (projectiveCompletionCoordB X hX E hE).val.app y = 0) ∧
          (∀ U, (projectiveCompletionSectionTau X hX E hE).val.app U = 0))))))))))))) :=
  ⟨projectiveCompletionBundle X E,
   projectiveCompletionProjPair X hX E hE,
   (projectiveCompletionTaut X hX E hE).line,
   projectiveCompletionCoordA X hX E hE,
   projectiveCompletionCoordB X hX E hE,
   projectiveCompletionAffineChart X hX E hE,
   projectiveCompletionAffineChartIncl X hX E hE,
   projectiveCompletionGraphMap X hX E hE bundle,
   projectiveCompletionSectionSigma X hX E hE bundle,
   projectiveCompletionHomSheaf X hX E hE,
   projectiveCompletionSectionTau X hX E hE,
   projectiveCompletionAffineChartIncl_isOpen X hX E hE,
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff
      (projectiveCompletionGraphMap X hX E hE bundle).left).2
      (projectiveCompletionGraphMap_isEquiv X hX E hE bundle),
   projectiveCompletionGraphMap_over_X X hX E hE bundle,
   projectiveCompletionSectionSigma_proj X hX E hE bundle,
   projectiveCompletion_rank_zero X hX E hE bundle⟩

end ProjectiveCompletionData

end HodgeAtoms.Stack
