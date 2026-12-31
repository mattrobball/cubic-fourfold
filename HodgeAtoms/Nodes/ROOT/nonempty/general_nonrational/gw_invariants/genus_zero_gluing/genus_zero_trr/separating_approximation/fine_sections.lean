module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.fine_frames
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_sections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
public import StacksFrontier.AlgebraicGeometry.Modules.FreeMapIsoLocus
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
open Pseudofunctor.CoGrothendieck

open Stacks.AlgebraicGeometry (freeSectionsBasis freeSectionsBasis_apply)
open Stacks.AlgebraicGeometry.Scheme.Modules
attribute [local instance] CategoryTheory.uliftCategory

/-- The image of a trivialization on the standard sections is a basis. -/
theorem freeSectionsBasis_of_iso {X : Scheme.{0}} {M : X.Modules} {r : ℕ}
    (e : Stacks.AlgebraicGeometry.Scheme.Modules.free X (ULift.{0} (Fin r)) ≅ M) :
    LinearIndependent Γ(X, ⊤) (fun i => e.hom.app ⊤ (freeSectionsBasis X r i)) ∧
    Submodule.span Γ(X, ⊤) (Set.range fun i => e.hom.app ⊤ (freeSectionsBasis X r i)) = ⊤ := by
  let L : Γ(Stacks.AlgebraicGeometry.Scheme.Modules.free X (ULift.{0} (Fin r)), ⊤) →ₗ[Γ(X, ⊤)] Γ(M, ⊤) :=
    { toFun := e.hom.app ⊤
      map_add' := map_add _
      map_smul' := Scheme.Modules.Hom.app_smul _ }
  let b := (freeSectionsBasis X r).map (LinearEquiv.ofBijective L
    (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)))
  exact ⟨b.linearIndependent, b.span_eq⟩

/-- Evaluation on the standard sections commutes with pullback and change of target. -/
theorem freeHomOfSections_transition {X Y : Scheme.{0}} (f : X ⟶ Y) {r : ℕ}
    {M : Y.Modules} {N : X.Modules}
    (e : Stacks.AlgebraicGeometry.Scheme.Modules.free Y (ULift.{0} (Fin r)) ⟶ M)
    (t : (Scheme.Modules.pullback f).obj M ⟶ N) (i : Fin r) :
    (Scheme.Modules.Hom.app (X := X)
      ((SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (ULift.{0} (Fin r))).inv ≫
        (Scheme.Modules.pullback f).map e ≫ t) ⊤) (freeSectionsBasis X r i) =
      t.app ⊤ (f.pullbackSections M ⊤ (e.app ⊤ (freeSectionsBasis Y r i))) := by
  have he := HilbertGraph.pullbackObjFreeIso_inv_app_freeBasis f (I := ULift.{0} (Fin r)) ⟨i⟩
  rw [TauCeti.SheafOfModules.freeBasis_apply, TauCeti.SheafOfModules.freeBasis_apply,
    ← freeSectionsBasis_apply, ← freeSectionsBasis_apply] at he
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, he]
  exact congrArg (t.app ⊤) (f.pullbackSections_naturality _ ⊤ e (freeSectionsBasis Y r i))

/-- A map bijective on global sections after restriction to each open is invertible. -/
theorem freeHomOfSections_isIso_of_pullbacks {X : Scheme.{0}} {M N : X.Modules} (e : M ⟶ N)
    (h : ∀ U : X.Opens, Function.Bijective (((Scheme.Modules.pullback U.ι).map e).app ⊤)) :
    IsIso e := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  rw [ConcreteCategory.isIso_iff_bijective]
  have h₁ := Scheme.Modules.bijective_pullbackSectionsLE_ι M U ⊤ rfl
  have h₂ := Scheme.Modules.bijective_pullbackSectionsLE_ι N U ⊤ rfl
  apply (Function.Bijective.of_comp_iff' h₂ _).mp
  convert (h U).comp h₁ using 1
  funext s
  exact (U.ι.pullbackSectionsLE_naturality M U ⊤ (by simp) e s).symm

/-- The scheme of frames represents the specified family, preserving its fibres. -/
theorem frameScheme_of_qrrFrames {B : StackOver S₀} {r : ℕ}
    (V : ∀ x : B.X.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf x.base)
    (h : QrrFrames (forget B.X.toSchPseudofunctor) r V) :
    ∃ E : StackFiniteLocallyFreeModule B.X, (∀ x, Nonempty (E.pullback x ≅ V x)) ∧
      (∀ x (t : x.base), (E.pullback x).rank t = r) ∧ ∃ R x₀, IsFrameScheme E r R x₀ := by
  obtain ⟨t, hr, hid, hc, x₀, p, φ, hu⟩ := (qrrFrames_iff _ _ _).mp h
  let tr : ∀ {x y : B.X.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (V y) ≅ V x :=
    fun {x y} f => ObjectProperty.isoMk _ (eqToIso
      (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (V y)) ≪≫ t f)
  have hi : ∀ x, tr (𝟙 x) = (FiniteLocallyFreeSheaf.pullbackId x.base).app (V x) := by
    intro x
    apply Iso.ext
    apply ObjectProperty.hom_ext
    simp only [tr, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, Iso.trans_hom,
      eqToIso.hom, Iso.app_hom, FiniteLocallyFreeSheaf.pullbackId_app_hom_hom, hid]
    rfl
  have hcomp : ∀ {x y z : B.X.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) (g : y ⟶ z),
      tr (f ≫ g) = ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (V z) ≪≫
        (FiniteLocallyFreeSheaf.pullback f.base).mapIso (tr g)) ≪≫ tr f := by
    intro x y z f g
    apply Iso.ext
    apply ObjectProperty.hom_ext
    simp only [tr, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
      ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
      eqToIso.hom, FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom, Functor.map_comp, eqToHom_map,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hfg : (Scheme.Modules.pullback f.base).map (t g).hom ≫ (t f).hom =
        (Scheme.Modules.pullbackComp f.base g.base).hom.app (V z).obj ≫ (t (f ≫ g)).hom := by
      exact (hc f g).trans (congrArg (_ ≫ ·) (Category.id_comp _))
    erw [hfg, Iso.inv_hom_id_app_assoc]
  let E := stackFiniteLocallyFree_ofTrans (Z := B.X) V tr hi hcomp
  have rest : ∀ {x y : B.X.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y)
      (s : Γ((V y).obj, ⊤)), (E.carrier.val.map f.op).hom s =
        (t f).hom.app ⊤ (f.base.pullbackSections (V y).obj ⊤ s) := by
    intro x y f s
    change (Scheme.Modules.Hom.app (eqToHom
      (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (V y)).symm ≫ (tr f).hom.hom) ⊤) _ = _
    simp only [tr, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, Iso.trans_hom,
      eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  let b₀ : Fin r → Γ((V x₀).obj, ⊤) := fun i => Scheme.Modules.Hom.app (X := x₀.base) φ.hom ⊤ (freeSectionsBasis x₀.base r i)
  refine ⟨E, fun x => ⟨Iso.refl (V x)⟩, hr, Over.mk p, x₀,
    (isFrameScheme_iff _ _ _ _).mpr ⟨rfl, b₀, ?_, ?_⟩⟩
  · rw [isBundleFrame_iff]
    intro y f
    let e := (SheafOfModules.pullbackObjFreeIso f.base.toRingCatSheafHom
      (ULift.{0} (Fin r))).symm ≪≫ (Scheme.Modules.pullback f.base).mapIso φ ≪≫ t f
    have he : (fun i => (E.carrier.val.map f.op).hom (b₀ i)) =
        (fun i => Scheme.Modules.Hom.app (X := y.base) e.hom ⊤ (freeSectionsBasis y.base r i)) := by
      funext i
      exact (rest f _).trans (freeHomOfSections_transition f.base φ.hom (t f).hom i).symm
    rw [he]
    exact freeSectionsBasis_of_iso e
  · intro x b hb
    let ψ := freeHomOfSections (V x).obj b
    have hψ : IsIso ψ := by
      apply freeHomOfSections_isIso_of_pullbacks
      intro U
      let y := domainCartesianLift x.fiber U.ι
      let f : y ⟶ x := cartesianLift x.fiber U.ι
      let u := (SheafOfModules.pullbackObjFreeIso U.ι.toRingCatSheafHom (ULift.{0} (Fin r))).inv
      let s : Fin r → Γ((V y).obj, ⊤) := fun i => (E.carrier.val.map f.op).hom (b i)
      obtain ⟨h1,h2⟩ := (isBundleFrame_iff _ _ _).mp hb y f
      have hmap : u ≫ (Scheme.Modules.pullback U.ι).map ψ ≫ (t f).hom =
          freeHomOfSections (V y).obj s := by
        apply free_hom_ext
        intro i
        rw [freeHomOfSections_transition, freeHomOfSections_app_freeSectionsBasis]
        rw [freeHomOfSections_app_freeSectionsBasis]
        exact (rest f (b i)).symm
      have hb' := bijective_app_top_freeHomOfSections (V y).obj s h1 h2
      rw [← hmap] at hb'
      have hu' := ConcreteCategory.bijective_of_isIso (Scheme.Modules.Hom.app (X := U.toScheme)
        (SheafOfModules.pullbackObjFreeIso U.ι.toRingCatSheafHom (ULift.{0} (Fin r))).inv ⊤)
      have ht' := (ConcreteCategory.isIso_iff_bijective ((t f).hom.app ⊤)).mp (by infer_instance)
      exact (Function.Bijective.of_comp_iff' ht' _).mp
        ((Function.Bijective.of_comp_iff _ hu').mp hb')
    obtain ⟨f, hf, hf'⟩ := hu x (asIso ψ)
    have key : ∀ g : x ⟶ x₀, ((SheafOfModules.pullbackObjFreeIso g.base.toRingCatSheafHom
        (ULift.{0} (Fin r))).symm ≪≫ (Scheme.Modules.pullback g.base).mapIso φ ≪≫ t g = asIso ψ) ↔
        ∀ i, (E.carrier.val.map g.op).hom (b₀ i) = b i := by
      intro g
      constructor
      · intro hg i
        rw [rest]
        have hgi := congrArg (fun e => Scheme.Modules.Hom.app (X := x.base) e.hom ⊤
          (freeSectionsBasis x.base r i)) hg
        rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
          freeHomOfSections_transition, asIso_hom] at hgi
        exact hgi.trans (freeHomOfSections_app_freeSectionsBasis _ _ _)
      · intro hg
        apply Iso.ext
        apply free_hom_ext
        intro i
        exact (freeHomOfSections_transition g.base φ.hom (t g).hom i).trans
          ((rest g _).symm.trans ((hg i).trans (freeHomOfSections_app_freeSectionsBasis _ _ _).symm))
    exact ⟨f, (key f).mp hf, fun g hg => hf' g ((key g).mpr hg)⟩

/-- A coherent family with universal sheaf trivialization on the big site of a stack yields a bundle with a scheme of frames of sections. -/
theorem frameScheme_of_fineFrames {B : StackOver S₀} {r : ℕ}
    (h : HasFineFrames (forget B.X.toSchPseudofunctor) r) :
    ∃ (E : StackFiniteLocallyFreeModule B.X)
      (_ : ∀ (x : Pseudofunctor.CoGrothendieck B.X.toSchPseudofunctor) (t : x.base), (E.pullback x).rank t = r)
      (R : Over S₀) (x₀ : Pseudofunctor.CoGrothendieck B.X.toSchPseudofunctor), IsFrameScheme E r R x₀ := by
  obtain ⟨V, data⟩ := (hasFineFrames_iff _ _).mp h
  obtain ⟨E, _, hr, R, x, hx⟩ := frameScheme_of_qrrFrames (B := B) V
    ((qrrFrames_iff _ r _).mpr data)
  exact ⟨E, hr, R, x, hx⟩

end HodgeAtoms.Stack
