module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.bundlePullbackMap
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.fibre_cartesian
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_morphism_identifies.exists_iso_lift_of_fibrewiseFF
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

/-!
# Vector bundle total-space pullback and zero-projection 2-Cartesian cells

Provides:
* the presheaf isomorphism induced by a 2-isomorphism `α : q ≫ pW ≅ pW₁` on pullbacks of a
  finite locally free module;
* the bundle total-space pullback map with an explicit `IsTwoCartesianWithCell` certificate;
* the strengthening of `exists_iso_of_bundleTotal_universal_eq` preserving the projection 2-cell;
* the unique 2-cell `κ : c ≫ G.zp ≅ G₁.zp ≫ q` on zero fibres with `IsTwoCartesianWithCell`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- A 2-isomorphism `α : q ≫ pW ≅ pW₁` induces an isomorphism between the underlying presheaves of
sets of the pullbacks of a finite locally free module `N` along `pW₁` and along `q ≫ pW`. -/
noncomputable def stackFiniteLocallyFree_pullback_presheafIso
    {W W₁ F₀ : StackInGroupoids.{u}}
    (pW : StackInGroupoids.Hom W F₀) (q : StackInGroupoids.Hom W₁ W)
    (pW₁ : StackInGroupoids.Hom W₁ F₀)
    (α : @Iso (W₁.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show W₁.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from q.vcomp pW)
      (show W₁.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW₁))
    (N : StackFiniteLocallyFreeModule F₀) :
    (stackFiniteLocallyFree_pullback pW₁ N).carrier.val.presheaf ⋙
        CategoryTheory.forget AddCommGrpCat ≅
      (Pseudofunctor.CoGrothendieck.map q).op ⋙
        ((stackFiniteLocallyFree_pullback pW N).carrier.val.presheaf ⋙
          CategoryTheory.forget AddCommGrpCat) :=
  let FN := N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let α_comp : Pseudofunctor.CoGrothendieck.map q ⋙ Pseudofunctor.CoGrothendieck.map pW ≅
      Pseudofunctor.CoGrothendieck.map pW₁ :=
    eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq q pW).symm ≪≫ coGrothendieckMapIso α
  let pfIso : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
      (F : C ⥤ D) (R : Dᵒᵖ ⥤ RingCat.{u}) (M : PresheafOfModules.{u} R),
      ((PresheafOfModules.pushforward₀ F R).obj M).presheaf ⋙ CategoryTheory.forget AddCommGrpCat ≅
        F.op ⋙ (M.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
    fun _ _ _ => NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
  eqToIso (congrArg (fun M => M.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
      (stackFiniteLocallyFree_pullback_carrier_val pW₁ N)) ≪≫
    pfIso (Pseudofunctor.CoGrothendieck.map pW₁) _ N.carrier.val ≪≫
    Functor.isoWhiskerRight (NatIso.op α_comp) FN ≪≫
    Functor.associator (Pseudofunctor.CoGrothendieck.map q).op
      (Pseudofunctor.CoGrothendieck.map pW).op FN ≪≫
    Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map q).op
      (pfIso (Pseudofunctor.CoGrothendieck.map pW) _ N.carrier.val).symm ≪≫
    Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map q).op
      (eqToIso (congrArg (fun M => M.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
        (stackFiniteLocallyFree_pullback_carrier_val pW N))).symm

/-- Evaluation of `stackFiniteLocallyFree_pullback_presheafIso` on a section. -/
theorem stackFiniteLocallyFree_pullback_presheafIso_hom_app
    {W W₁ F₀ : StackInGroupoids.{u}}
    (pW : StackInGroupoids.Hom W F₀) (q : StackInGroupoids.Hom W₁ W)
    (pW₁ : StackInGroupoids.Hom W₁ F₀)
    (α : @Iso (W₁.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show W₁.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from q.vcomp pW)
      (show W₁.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW₁))
    (N : StackFiniteLocallyFreeModule F₀)
    (x : W₁.toSchPseudofunctor.CoGrothendieck)
    (s : (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj
      (op ((Pseudofunctor.CoGrothendieck.map pW₁).obj x))) :
    (stackFiniteLocallyFree_pullback_presheafIso pW q pW₁ α N).hom.app (op x) s =
      (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq q pW).symm ≪≫
          coGrothendieckMapIso α).hom.app x).op s := by
  have heqApp : ∀ {C : Type (u + 1)} [Category.{u} C] {F G : C ⥤ Type u} (h : F = G)
      (X : C) (hX : F.obj X = G.obj X), (eqToIso h).hom.app X = eqToHom hX := fun h X hX => by
    subst h; simp
  have heqAppSymm : ∀ {C : Type (u + 1)} [Category.{u} C] {F G : C ⥤ Type u} (h : F = G)
      (X : C) (hX : G.obj X = F.obj X), (eqToIso h).inv.app X = eqToHom hX := fun h X hX => by
    subst h; simp
  dsimp only [stackFiniteLocallyFree_pullback_presheafIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.associator_hom_app, Iso.symm_hom, NatIso.op_hom,
    NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, Iso.refl_hom, Iso.refl_inv]
  erw [heqApp _ (op x) rfl, heqAppSymm _ (op ((Pseudofunctor.CoGrothendieck.map q).obj x)) rfl,
    eqToHom_refl, eqToHom_refl]
  simp only [Category.id_comp, Category.comp_id]
  rfl

/-- The section of a pulled-back bundle given by a chart map equals the section of the original
bundle along the image arrow. -/
theorem bundleChartSection_pullback_eq {Z Y : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Z Y) (N : StackFiniteLocallyFreeModule Y)
    {x u : Pseudofunctor.CoGrothendieck Z.toSchPseudofunctor} (a : x ⟶ u)
    (φ : Over.mk a.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
      ((totalSpaceScheme u.base).obj (N.pullback ((Pseudofunctor.CoGrothendieck.map p).obj u)))) :
    bundleChartSection (stackFiniteLocallyFree_pullback p N) a φ =
      bundleChartSection N ((Pseudofunctor.CoGrothendieck.map p).map a) φ := by
  rw [bundleChartSection_eq_iff]
  exact (bundleChartSection_eq_iff N ((Pseudofunctor.CoGrothendieck.map p).map a) φ _).1 rfl

/-- The map of vector bundle total spaces from `exists_bundleTotal_map_universal`, together with
`IsTwoCartesianWithCell` for its strict projection equality. -/
theorem exists_bundleTotal_map_universal_withCell {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) {r : ℕ}
    (E : StackFiniteLocallyFreeModule X) (E₁ : StackFiniteLocallyFreeModule Y)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E)
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection Y hY r E₁)
    (g : StackInGroupoids.Hom Y X)
    (τ : E₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat ≅
      (Pseudofunctor.CoGrothendieck.map g).op ⋙
        (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)) :
    ∃ (u : StackInGroupoids.Hom V₁.total V.total) (hu_proj : u.vcomp V.proj = V₁.proj.vcomp g),
      IsTwoCartesianWithCell (F := V.total) (X := X) (F' := V₁.total) (X' := Y)
        V.proj g u V₁.proj (eqToIso hu_proj) ∧
      ∀ y : V₁.total.toSchPseudofunctor.CoGrothendieck,
        ∃ h : (Pseudofunctor.CoGrothendieck.map V.proj).obj
              ((Pseudofunctor.CoGrothendieck.map u).obj y) =
            (Pseudofunctor.CoGrothendieck.map g).obj ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj y),
          V.universal.1 (op ((Pseudofunctor.CoGrothendieck.map u).obj y)) =
            (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h).op
              (τ.hom.app (op ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj y))
                (V₁.universal.1 (op y))) := by
  obtain ⟨u, -, hu_proj, hsec⟩ := exists_bundleTotal_map_universal hX hY E E₁ V V₁ g τ
  refine ⟨u, hu_proj, ?_, hsec⟩
  have hrep := V.represents
  have hrep₁ := V₁.represents
  rw [sectionElementsPrecomp_def] at hrep hrep₁
  let FE := E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let FE₁ := E₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let Q : V.total.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ FE.Elements :=
    { obj := fun y => FE.elementsMk ((map V.proj).op.obj y) (V.universal.1 y)
      map := fun f => Functor.Elements.homMk ((map V.proj).op.map f) (V.universal.2 f) }
  let Q₁ : V₁.total.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ FE₁.Elements :=
    { obj := fun y => FE₁.elementsMk ((map V₁.proj).op.obj y) (V₁.universal.1 y)
      map := fun f => Functor.Elements.homMk ((map V₁.proj).op.map f) (V₁.universal.2 f) }
  have : Q.IsEquivalence := hrep
  have : Q₁.IsEquivalence := hrep₁
  have hι_inj : ∀ {S : StackInGroupoids.{u}} {T : Scheme.{u}}
      {x y : S.toSchPseudofunctor.obj ⟨op T⟩} {f f' : x ⟶ y},
      (ι S.toSchPseudofunctor T).map f = (ι S.toSchPseudofunctor T).map f' → f = f' := by
    intro S T x y f f' hff
    have := S.isGroupoid T
    have hfib : HEq ((ι S.toSchPseudofunctor T).map f).fiber
        ((ι S.toSchPseudofunctor T).map f').fiber := hff ▸ HEq.rfl
    have heq := eq_of_heq hfib
    simp only [ι_map_fiber] at heq
    exact (cancel_mono _).1 heq
  have hcell_ι : ∀ {A B : StackInGroupoids.{u}} {f₁ f₂ : StackInGroupoids.Hom A B}
      (hf : f₁ = f₂) (T : Scheme.{u}) (x : A.toSchPseudofunctor.obj ⟨op T⟩)
      (hobj : (map f₁).obj ⟨T, x⟩ = (map f₂).obj ⟨T, x⟩),
      (ι B.toSchPseudofunctor T).map
        (cellAt (@eqToIso _ Pseudofunctor.StrongTrans.homCategory f₁ f₂ hf).hom ⟨op T⟩ x) =
        eqToHom hobj := by
    intro A B f₁ f₂ hf T x hobj
    subst hf
    simp [cellAt, eqToHom_refl]
    rfl
  have hproj_faith : ∀ {T : Scheme.{u}} {x y : V.total.toSchPseudofunctor.obj ⟨op T⟩}
      {f f' : x ⟶ y},
      (V.proj.app ⟨op T⟩).toFunctor.map f = (V.proj.app ⟨op T⟩).toFunctor.map f' → f = f' := by
    intro T x y f f' hff
    have hq : Q.map ((ι V.total.toSchPseudofunctor T).map f).op =
        Q.map ((ι V.total.toSchPseudofunctor T).map f').op := by
      apply Functor.Elements.Hom.ext
      apply congrArg Quiver.Hom.op
      change (map V.proj).map ((ι V.total.toSchPseudofunctor T).map f) =
        (map V.proj).map ((ι V.total.toSchPseudofunctor T).map f')
      rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
        Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, hff]
    exact hι_inj (Quiver.Hom.op_inj (Q.map_injective hq))
  have hproj₁_faith : ∀ {T : Scheme.{u}} {x y : V₁.total.toSchPseudofunctor.obj ⟨op T⟩}
      {f f' : x ⟶ y},
      (V₁.proj.app ⟨op T⟩).toFunctor.map f = (V₁.proj.app ⟨op T⟩).toFunctor.map f' → f = f' := by
    intro T x y f f' hff
    have hq : Q₁.map ((ι V₁.total.toSchPseudofunctor T).map f).op =
        Q₁.map ((ι V₁.total.toSchPseudofunctor T).map f').op := by
      apply Functor.Elements.Hom.ext
      apply congrArg Quiver.Hom.op
      change (map V₁.proj).map ((ι V₁.total.toSchPseudofunctor T).map f) =
        (map V₁.proj).map ((ι V₁.total.toSchPseudofunctor T).map f')
      rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
        Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, hff]
    exact hι_inj (Quiver.Hom.op_inj (Q₁.map_injective hq))
  have hfullV : ∀ {T : Scheme.{u}} {x y : V.total.toSchPseudofunctor.obj ⟨op T⟩}
      (e : (V.proj.app ⟨op T⟩).toFunctor.obj x ⟶ (V.proj.app ⟨op T⟩).toFunctor.obj y),
      FE.map ((ι X.toSchPseudofunctor T).map e).op (V.universal.1 (op ⟨T, y⟩)) =
        V.universal.1 (op ⟨T, x⟩) →
      ∃ f : x ⟶ y, (V.proj.app ⟨op T⟩).toFunctor.map f = e := by
    intro T x y e he
    let G0 : Q.obj (op ⟨T, y⟩) ⟶ Q.obj (op ⟨T, x⟩) :=
      Functor.Elements.homMk ((ι X.toSchPseudofunctor T).map e).op he
    obtain ⟨k, hk⟩ := Q.map_surjective G0
    have hk' : (map V.proj).map k.unop = (ι X.toSchPseudofunctor T).map e :=
      congrArg (fun m => m.hom.unop) hk
    have hbase : k.unop.base = 𝟙 T := by
      have hb := congrArg (fun m => m.base) hk'
      exact hb
    obtain ⟨f, hf⟩ := exists_ι_map_of_base_eq_id (X := V.total.toSchPseudofunctor) (V := T)
      k.unop hbase
    refine ⟨f, hι_inj ?_⟩
    rw [← Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, hf, hk']
  have hfullV₁ : ∀ {T : Scheme.{u}} {x y : V₁.total.toSchPseudofunctor.obj ⟨op T⟩}
      (e : (V₁.proj.app ⟨op T⟩).toFunctor.obj x ⟶ (V₁.proj.app ⟨op T⟩).toFunctor.obj y),
      FE₁.map ((ι Y.toSchPseudofunctor T).map e).op (V₁.universal.1 (op ⟨T, y⟩)) =
        V₁.universal.1 (op ⟨T, x⟩) →
      ∃ f : x ⟶ y, (V₁.proj.app ⟨op T⟩).toFunctor.map f = e := by
    intro T x y e he
    let G0 : Q₁.obj (op ⟨T, y⟩) ⟶ Q₁.obj (op ⟨T, x⟩) :=
      Functor.Elements.homMk ((ι Y.toSchPseudofunctor T).map e).op he
    obtain ⟨k, hk⟩ := Q₁.map_surjective G0
    have hk' : (map V₁.proj).map k.unop = (ι Y.toSchPseudofunctor T).map e :=
      congrArg (fun m => m.hom.unop) hk
    have hbase : k.unop.base = 𝟙 T := congrArg (fun m => m.base) hk'
    obtain ⟨f, hf⟩ := exists_ι_map_of_base_eq_id (X := V₁.total.toSchPseudofunctor) (V := T)
      k.unop hbase
    refine ⟨f, hι_inj ?_⟩
    rw [← Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, hf, hk']
  refine isTwoCartesianWithCell_iff_points.2 ⟨?_, ?_, ?_⟩
  · -- Faithful
    intro V0 x y f f' _ h2
    exact hproj₁_faith h2
  · -- Full
    intro V0 x y a b hw
    let T := V0.as.unop
    have hV0 : V0 = ⟨op T⟩ := rfl
    obtain ⟨hx, hsx⟩ := hsec ⟨T, x⟩
    obtain ⟨hy, hsy⟩ := hsec ⟨T, y⟩
    have ha_univ : FE.map ((ι X.toSchPseudofunctor T).map ((V.proj.app ⟨op T⟩).toFunctor.map a)).op
        (V.universal.1 (op ((map u).obj ⟨T, y⟩))) = V.universal.1 (op ((map u).obj ⟨T, x⟩)) := by
      have h := V.universal.2 ((ι V.total.toSchPseudofunctor T).map a).op
      change FE.map ((map V.proj).map ((ι V.total.toSchPseudofunctor T).map a)).op
          (V.universal.1 (op ((map u).obj ⟨T, y⟩))) =
        V.universal.1 (op ((map u).obj ⟨T, x⟩)) at h
      rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι] at h
      exact h
    have hw_tot : (ι X.toSchPseudofunctor T).map ((V.proj.app ⟨op T⟩).toFunctor.map a) ≫
          eqToHom hy =
        eqToHom hx ≫ (ι X.toSchPseudofunctor T).map ((g.app ⟨op T⟩).toFunctor.map b) := by
      rw [← hcell_ι hu_proj T y hy, ← hcell_ι hu_proj T x hx, ← Functor.map_comp,
        ← Functor.map_comp, hw]
    have hsec_eq : FE.map (eqToHom hx).op
          (τ.hom.app (op ((map V₁.proj).obj ⟨T, x⟩))
            (FE₁.map ((ι Y.toSchPseudofunctor T).map b).op (V₁.universal.1 (op ⟨T, y⟩)))) =
        FE.map (eqToHom hx).op
          (τ.hom.app (op ((map V₁.proj).obj ⟨T, x⟩)) (V₁.universal.1 (op ⟨T, x⟩))) := by
      rw [← hsx, ← ha_univ, hsy]
      have hcomp1 : FE.map ((ι X.toSchPseudofunctor T).map ((V.proj.app ⟨op T⟩).toFunctor.map a)).op
            (FE.map (eqToHom hy).op (τ.hom.app (op ((map V₁.proj).obj ⟨T, y⟩))
              (V₁.universal.1 (op ⟨T, y⟩)))) =
          FE.map ((ι X.toSchPseudofunctor T).map ((V.proj.app ⟨op T⟩).toFunctor.map a) ≫
            eqToHom hy).op (τ.hom.app (op ((map V₁.proj).obj ⟨T, y⟩))
              (V₁.universal.1 (op ⟨T, y⟩))) := by
        rw [op_comp, Functor.map_comp]; rfl
      rw [hcomp1, hw_tot, op_comp, Functor.map_comp]
      have hnat := ConcreteCategory.congr_hom (τ.hom.naturality
        ((ι Y.toSchPseudofunctor T).map b).op) (V₁.universal.1 (op ⟨T, y⟩))
      change (τ.hom.app (op ((map V₁.proj).obj ⟨T, x⟩)))
          (FE₁.map ((ι Y.toSchPseudofunctor T).map b).op (V₁.universal.1 (op ⟨T, y⟩))) =
        FE.map ((map g).map ((ι Y.toSchPseudofunctor T).map b)).op
          (τ.hom.app (op ((map V₁.proj).obj ⟨T, y⟩)) (V₁.universal.1 (op ⟨T, y⟩))) at hnat
      rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι] at hnat
      rw [hnat]
      rfl
    have hb_univ : FE₁.map ((ι Y.toSchPseudofunctor T).map b).op (V₁.universal.1 (op ⟨T, y⟩)) =
        V₁.universal.1 (op ⟨T, x⟩) := by
      have h1 := congrArg (FE.map (eqToHom hx.symm).op) hsec_eq
      have hcancel : ∀ t, FE.map (eqToHom hx.symm).op (FE.map (eqToHom hx).op t) = t := by
        intro t
        have : FE.map (eqToHom hx.symm).op (FE.map (eqToHom hx).op t) =
            FE.map (eqToHom hx.symm ≫ eqToHom hx).op t := by rw [op_comp, Functor.map_comp]; rfl
        rw [this, eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]; rfl
      rw [hcancel, hcancel] at h1
      have h2 := congrArg (τ.inv.app (op ((map V₁.proj).obj ⟨T, x⟩))) h1
      have hinv : ∀ t, τ.inv.app (op ((map V₁.proj).obj ⟨T, x⟩))
          (τ.hom.app (op ((map V₁.proj).obj ⟨T, x⟩)) t) = t := fun t =>
        ConcreteCategory.congr_hom (τ.hom_inv_id_app _) t
      rw [hinv, hinv] at h2
      exact h2
    obtain ⟨f, hf⟩ := hfullV₁ b hb_univ
    refine ⟨f, hproj_faith ?_, hf⟩
    have := X.isGroupoid T
    refine (cancel_mono (cellAt (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
        (u.vcomp V.proj) (V₁.proj.vcomp g) hu_proj).hom ⟨op T⟩ y)).1 ?_
    have hnat_cell := ((@eqToIso _ Pseudofunctor.StrongTrans.homCategory
        (u.vcomp V.proj) (V₁.proj.vcomp g) hu_proj).hom.as.app ⟨op T⟩).toNatTrans.naturality f
    exact hnat_cell.trans ((congrArg (_ ≫ ·) (congrArg (g.app ⟨op T⟩).toFunctor.map hf)).trans
      hw.symm)
  · -- EssSurj
    intro V0 a b t
    let T := V0.as.unop
    have := X.isGroupoid T
    let sX : FE.obj (op ⟨T, (g.app ⟨op T⟩).toFunctor.obj b⟩) :=
      FE.map ((ι X.toSchPseudofunctor T).map (inv t)).op (V.universal.1 (op ⟨T, a⟩))
    let sY : FE₁.obj (op ⟨T, b⟩) := τ.inv.app (op ⟨T, b⟩) sX
    obtain ⟨x_tot_op, ⟨e₁⟩⟩ := hrep₁.essSurj.mem_essImage (FE₁.elementsMk (op ⟨T, b⟩) sY)
    let x_tot : V₁.total.toSchPseudofunctor.CoGrothendieck := x_tot_op.unop
    let φ : T ⟶ x_tot.base := e₁.hom.hom.unop.base
    let x : V₁.total.toSchPseudofunctor.obj ⟨op T⟩ :=
      (V₁.total.toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj x_tot.fiber
    let k_tot : (⟨T, x⟩ : V₁.total.toSchPseudofunctor.CoGrothendieck) ⟶ x_tot :=
      cartesianLift x_tot.fiber φ
    let gY_tot : (map V₁.proj).obj ⟨T, x⟩ ⟶ ⟨T, b⟩ :=
      (map V₁.proj).map k_tot ≫ e₁.inv.hom.unop
    have hgY_base : gY_tot.base = 𝟙 T := by
      have h1 : (e₁.hom.hom.unop ≫ e₁.inv.hom.unop).base = 𝟙 T := by
        have h : e₁.inv.hom ≫ e₁.hom.hom =
            𝟙 (op (⟨T, b⟩ : Y.toSchPseudofunctor.CoGrothendieck)) :=
          congrArg Functor.Elements.Hom.hom e₁.inv_hom_id
        have h' : e₁.hom.hom.unop ≫ e₁.inv.hom.unop =
            𝟙 (⟨T, b⟩ : Y.toSchPseudofunctor.CoGrothendieck) := Quiver.Hom.op_inj h
        exact congrArg (fun m => m.base) h'
      exact h1
    obtain ⟨gY, hgY⟩ := exists_ι_map_of_base_eq_id (X := Y.toSchPseudofunctor) (V := T)
      gY_tot hgY_base
    have hgY_univ : FE₁.map ((ι Y.toSchPseudofunctor T).map gY).op sY =
        V₁.universal.1 (op ⟨T, x⟩) := by
      rw [hgY]
      change FE₁.map ((map V₁.proj).map k_tot ≫ e₁.inv.hom.unop).op sY = V₁.universal.1 (op ⟨T, x⟩)
      rw [op_comp, Functor.map_comp]
      change FE₁.map ((map V₁.proj).map k_tot).op (FE₁.map e₁.inv.hom sY) = _
      have he1 : FE₁.map e₁.inv.hom sY = V₁.universal.1 (op x_tot) := e₁.inv.map_val
      rw [he1]
      exact V₁.universal.2 k_tot.op
    obtain ⟨hx, hsx⟩ := hsec ⟨T, x⟩
    let e_x : (V.proj.app ⟨op T⟩).toFunctor.obj ((u.app ⟨op T⟩).toFunctor.obj x) ⟶
        (g.app ⟨op T⟩).toFunctor.obj ((V₁.proj.app ⟨op T⟩).toFunctor.obj x) :=
      cellAt (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
        (u.vcomp V.proj) (V₁.proj.vcomp g) hu_proj).hom ⟨op T⟩ x
    let e_arr : (V.proj.app ⟨op T⟩).toFunctor.obj ((u.app ⟨op T⟩).toFunctor.obj x) ⟶
        (V.proj.app ⟨op T⟩).toFunctor.obj a :=
      e_x ≫ (g.app ⟨op T⟩).toFunctor.map gY ≫ inv t
    have he_univ : FE.map ((ι X.toSchPseudofunctor T).map e_arr).op (V.universal.1 (op ⟨T, a⟩)) =
        V.universal.1 (op ((map u).obj ⟨T, x⟩)) := by
      rw [hsx, ← hgY_univ]
      have hnat := ConcreteCategory.congr_hom (τ.hom.naturality
        ((ι Y.toSchPseudofunctor T).map gY).op) sY
      change (τ.hom.app (op ((map V₁.proj).obj ⟨T, x⟩)))
          (FE₁.map ((ι Y.toSchPseudofunctor T).map gY).op sY) =
        FE.map ((map g).map ((ι Y.toSchPseudofunctor T).map gY)).op
          (τ.hom.app (op ⟨T, b⟩) sY) at hnat
      rw [hnat, Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
      have hinv : τ.hom.app (op ⟨T, b⟩) sY = sX :=
        ConcreteCategory.congr_hom (τ.inv_hom_id_app (op ⟨T, b⟩)) sX
      rw [hinv]
      dsimp only [sX, e_arr]
      rw [Functor.map_comp, Functor.map_comp, hcell_ι hu_proj T x hx, op_comp, op_comp,
        Functor.map_comp, Functor.map_comp]
      rfl
    obtain ⟨f, hf⟩ := hfullV e_arr he_univ
    refine ⟨x, f, gY, ?_⟩
    rw [hf]
    dsimp only [e_arr]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rfl

/-- Strengthening of `exists_iso_of_bundleTotal_universal_eq` returning a 2-isomorphism whose
projection to the base stack equals the given 2-isomorphism `Θ`. -/
theorem exists_iso_of_bundleTotal_universal_eq_withCell {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) {r : ℕ} (E : StackFiniteLocallyFreeModule X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E)
    (a b : StackInGroupoids.Hom Y V.total)
    (Θ : @Iso (Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor from a.vcomp V.proj)
      (show Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor from b.vcomp V.proj))
    (h : ∀ y : Y.toSchPseudofunctor.CoGrothendieck,
      V.universal.1 (op ((Pseudofunctor.CoGrothendieck.map a).obj y)) =
        (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          ((coGrothendieckMapIso Θ).hom.app y).op
          (V.universal.1 (op ((Pseudofunctor.CoGrothendieck.map b).obj y)))) :
    ∃ γ : @Iso (Y.toSchPseudofunctor ⟶ V.total.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory a b,
      ∀ (T : Scheme.{u}) (y : Y.toSchPseudofunctor.obj ⟨op T⟩),
        (V.proj.app ⟨op T⟩).toFunctor.map (cellAt γ.hom ⟨op T⟩ y) = cellAt Θ.hom ⟨op T⟩ y := by
  have hrep := V.represents
  rw [sectionElementsPrecomp_def] at hrep
  let FE := E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let Q : V.total.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ FE.Elements :=
    { obj := fun y => FE.elementsMk ((map V.proj).op.obj y) (V.universal.1 y)
      map := fun f => Functor.Elements.homMk ((map V.proj).op.map f) (V.universal.2 f) }
  have : Q.IsEquivalence := hrep
  have hfaithful : ∀ {s t : V.total.toSchPseudofunctor.CoGrothendieck} (k l : s ⟶ t),
      (map V.proj).map k = (map V.proj).map l → k = l := by
    intro s t k l hkl
    exact Quiver.Hom.op_inj (Q.map_injective (Functor.Elements.Hom.ext (congrArg Quiver.Hom.op hkl)))
  have hfull : ∀ (s t : V.total.toSchPseudofunctor.CoGrothendieck)
      (e : (map V.proj).obj s ⟶ (map V.proj).obj t)
      (_ : FE.map e.op (V.universal.1 (op t)) = V.universal.1 (op s)),
      ∃ k : s ⟶ t, (map V.proj).map k = e := by
    intro s t e he
    obtain ⟨k, hk⟩ := Q.map_surjective (Functor.Elements.homMk e.op he : Q.obj (op t) ⟶ Q.obj (op s))
    exact ⟨k.unop, congrArg (fun m => m.hom.unop) hk⟩
  let θ : map a ⋙ map V.proj ≅ map b ⋙ map V.proj :=
    eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq a V.proj).symm ≪≫
      coGrothendieckMapIso Θ ≪≫
      eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq b V.proj)
  have hθ_hom : ∀ y, θ.hom.app y = (coGrothendieckMapIso Θ).hom.app y := fun y => by
    have heq : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] {F G : C ⥤ D}
        (he : F = G) (z : C),
        (eqToIso he).hom.app z = eqToHom (congrArg (fun K => K.obj z) he) :=
      fun he z => by subst he; simp
    have hL : (eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq a V.proj).symm).hom.app y = 𝟙 _ := by
      rw [heq]; exact eqToHom_refl _ _
    have hR : (eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq b V.proj)).hom.app y = 𝟙 _ := by
      rw [heq]; exact eqToHom_refl _ _
    dsimp only [θ]
    change (eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq a V.proj).symm).hom.app y ≫
        (coGrothendieckMapIso Θ).hom.app y ≫
        (eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq b V.proj)).hom.app y = _
    rw [hL, hR]
    erw [Category.id_comp, Category.comp_id]
  have hθ_base : ∀ y, (θ.hom.app y).base = 𝟙 y.base := fun y => by
    rw [hθ_hom y, coGrothendieckMapIso_hom_app]; rfl
  have hex : ∀ y : Y.toSchPseudofunctor.CoGrothendieck,
      ∃ k : (map a).obj y ⟶ (map b).obj y, (map V.proj).map k = θ.hom.app y := fun y =>
    hfull ((map a).obj y) ((map b).obj y) (θ.hom.app y) (by rw [hθ_hom y]; exact (h y).symm)
  have hex' : ∀ y : Y.toSchPseudofunctor.CoGrothendieck,
      ∃ k : (map b).obj y ⟶ (map a).obj y, (map V.proj).map k = θ.inv.app y := by
    intro y
    refine hfull ((map b).obj y) ((map a).obj y) (θ.inv.app y) ?_
    rw [h y, ← hθ_hom y]
    change FE.map (θ.inv.app y).op (FE.map (θ.hom.app y).op (V.universal.1 (op ((map b).obj y)))) = _
    have hcomp : FE.map (θ.inv.app y).op (FE.map (θ.hom.app y).op (V.universal.1 (op ((map b).obj y)))) =
        FE.map (θ.inv.app y ≫ θ.hom.app y).op (V.universal.1 (op ((map b).obj y))) := by
      rw [op_comp, Functor.map_comp]; rfl
    rw [hcomp, θ.inv_hom_id_app y, op_id, CategoryTheory.Functor.map_id]; rfl
  choose κ hκ using hex
  choose κ' hκ' using hex'
  have h₁ : ∀ y, κ y ≫ κ' y = 𝟙 _ := fun y => hfaithful _ _ (by
    rw [Functor.map_comp, hκ, hκ', CategoryTheory.Functor.map_id]; exact θ.hom_inv_id_app y)
  have h₂ : ∀ y, κ' y ≫ κ y = 𝟙 _ := fun y => hfaithful _ _ (by
    rw [Functor.map_comp, hκ', hκ, CategoryTheory.Functor.map_id]; exact θ.inv_hom_id_app y)
  let η : map a ≅ map b :=
    NatIso.ofComponents (fun y => ⟨κ y, κ' y, h₁ y, h₂ y⟩) fun {y y'} g => hfaithful _ _ (by
      rw [Functor.map_comp, Functor.map_comp, hκ, hκ]
      exact θ.hom.naturality g)
  obtain ⟨γ, hγ⟩ := exists_strongTransIso_of_total a b η fun y => by
    have hb : ((map V.proj).map (κ y)).base = 𝟙 y.base := by rw [hκ]; exact hθ_base y
    exact hb
  refine ⟨γ, fun T y => ?_⟩
  have hι : (ι X.toSchPseudofunctor T).map
        ((V.proj.app ⟨op T⟩).toFunctor.map (cellAt γ.hom ⟨op T⟩ y)) =
      (ι X.toSchPseudofunctor T).map (cellAt Θ.hom ⟨op T⟩ y) := by
    rw [← Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, hγ T y]
    change (map V.proj).map (κ ⟨T, y⟩) = _
    rw [hκ ⟨T, y⟩, hθ_hom ⟨T, y⟩, coGrothendieckMapIso_hom_app]
  have := X.isGroupoid T
  have hfib : HEq ((ι X.toSchPseudofunctor T).map
        ((V.proj.app ⟨op T⟩).toFunctor.map (cellAt γ.hom ⟨op T⟩ y))).fiber
      ((ι X.toSchPseudofunctor T).map (cellAt Θ.hom ⟨op T⟩ y)).fiber := hι ▸ HEq.rfl
  have heq := eq_of_heq hfib
  simp only [ι_map_fiber] at heq
  exact (cancel_mono _).1 heq

/-- Given 2-Cartesian squares on the deformation spaces (`μ`), zero-fibre inclusions (`η`), and
centres (`sq`), together with `hcomm` and `hcomm₁`, the unique lift `κ : c ≫ zp ≅ zp₁ ≫ q`
through the closed immersion `w` makes the zero-fibre-over-centre square `IsTwoCartesianWithCell`
and satisfies the pointwise pasting equation in `CoGrothendieck`. -/
theorem exists_zeroProjection_cell_isTwoCartesian
    {W Z W₁ Z₁ Dtot Dtot₁ D0 D0₁ : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z} {w₁ : StackInGroupoids.Hom W₁ Z₁}
    (hw : IsClosedImmersion w)
    {p : StackInGroupoids.Hom Z₁ Z} {q : StackInGroupoids.Hom W₁ W}
    {sq : (show W₁.toSchPseudofunctor ⟶ W.toSchPseudofunctor from q) ≫
        (show W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from w) ≅
      (show W₁.toSchPseudofunctor ⟶ Z₁.toSchPseudofunctor from w₁) ≫
        (show Z₁.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from p)}
    (hsq : IsTwoCartesianWithCell (F := W) (X := Z) (F' := W₁) (X' := Z₁) w p q w₁ sq)
    {pr : StackInGroupoids.Hom Dtot Z} {pr₁ : StackInGroupoids.Hom Dtot₁ Z₁}
    {inc : StackInGroupoids.Hom D0 Dtot} {inc₁ : StackInGroupoids.Hom D0₁ Dtot₁}
    {zp : StackInGroupoids.Hom D0 W} {zp₁ : StackInGroupoids.Hom D0₁ W₁}
    (hcomm : @Iso (D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from zp.vcomp w)
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from inc.vcomp pr))
    (hcomm₁ : @Iso (D0₁.toSchPseudofunctor ⟶ Z₁.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0₁.toSchPseudofunctor ⟶ Z₁.toSchPseudofunctor from zp₁.vcomp w₁)
      (show D0₁.toSchPseudofunctor ⟶ Z₁.toSchPseudofunctor from inc₁.vcomp pr₁))
    {m : StackInGroupoids.Hom Dtot₁ Dtot} {c : StackInGroupoids.Hom D0₁ D0}
    {μ : @Iso (Dtot₁.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show Dtot₁.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from m.vcomp pr)
      (show Dtot₁.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from pr₁.vcomp p)}
    (hμ : IsTwoCartesianWithCell (F := Dtot) (X := Z) (F' := Dtot₁) (X' := Z₁) pr p m pr₁ μ)
    {η : @Iso (D0₁.toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0₁.toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from c.vcomp inc)
      (show D0₁.toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from inc₁.vcomp m)}
    (hη : IsTwoCartesianWithCell (F := D0) (X := Dtot) (F' := D0₁) (X' := Dtot₁) inc m c inc₁ η) :
    ∃ κ : @Iso (D0₁.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show D0₁.toSchPseudofunctor ⟶ W.toSchPseudofunctor from c.vcomp zp)
        (show D0₁.toSchPseudofunctor ⟶ W.toSchPseudofunctor from zp₁.vcomp q),
      IsTwoCartesianWithCell (F := D0) (X := W) (F' := D0₁) (X' := W₁) zp q c zp₁ κ ∧
      ∀ y : D0₁.toSchPseudofunctor.CoGrothendieck,
        (Pseudofunctor.CoGrothendieck.map w).map ((coGrothendieckMapIso κ).hom.app y) ≫
          squareCellComponent q w w₁ p sq ((Pseudofunctor.CoGrothendieck.map zp₁).obj y) ≫
          (Pseudofunctor.CoGrothendieck.map p).map ((coGrothendieckMapIso hcomm₁).hom.app y) =
        (coGrothendieckMapIso hcomm).hom.app ((Pseudofunctor.CoGrothendieck.map c).obj y) ≫
          (Pseudofunctor.CoGrothendieck.map pr).map ((coGrothendieckMapIso η).hom.app y) ≫
          (coGrothendieckMapIso μ).hom.app ((Pseudofunctor.CoGrothendieck.map inc₁).obj y) := by
  let cL : D0₁.toSchPseudofunctor ⟶ D0.toSchPseudofunctor := c
  let r : D0.toSchPseudofunctor ⟶ W.toSchPseudofunctor := zp
  let r₁ : D0₁.toSchPseudofunctor ⟶ W₁.toSchPseudofunctor := zp₁
  let ι₀ : D0.toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor := inc
  let ι₁ : D0₁.toSchPseudofunctor ⟶ Dtot₁.toSchPseudofunctor := inc₁
  let mL : Dtot₁.toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor := m
  let P : Dtot.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := pr
  let P₁ : Dtot₁.toSchPseudofunctor ⟶ Z₁.toSchPseudofunctor := pr₁
  let pL : Z₁.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := p
  let qL : W₁.toSchPseudofunctor ⟶ W.toSchPseudofunctor := q
  let wL : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := w
  let w₁L : W₁.toSchPseudofunctor ⟶ Z₁.toSchPseudofunctor := w₁
  let ρ : (cL ≫ r) ≫ wL ≅ (r₁ ≫ qL) ≫ wL :=
    α_ cL r wL ≪≫ Bicategory.whiskerLeftIso cL hcomm ≪≫ (α_ cL ι₀ P).symm ≪≫
      Bicategory.whiskerRightIso η P ≪≫ α_ ι₁ mL P ≪≫ Bicategory.whiskerLeftIso ι₁ μ ≪≫
      (α_ ι₁ P₁ pL).symm ≪≫ Bicategory.whiskerRightIso hcomm₁.symm pL ≪≫ α_ r₁ w₁L pL ≪≫
      Bicategory.whiskerLeftIso r₁ sq.symm ≪≫ (α_ r₁ qL wL).symm
  obtain ⟨κ, hκ⟩ := IntrinsicConeDescent.exists_iso_lift_of_fibrewiseFF wL
    (fun S => (isClosedImmersion_fibrewise_fullyFaithful w hw S.as.unop).symm) ρ
  have hκ_pt : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : D0₁.toSchPseudofunctor.obj V),
      (wL.app V).toFunctor.map (cellAt κ.hom V x) ≫
        cellAt sq.hom V ((r₁.app V).toFunctor.obj x) ≫
        (pL.app V).toFunctor.map (cellAt hcomm₁.hom V x) =
      cellAt hcomm.hom V ((cL.app V).toFunctor.obj x) ≫
        (P.app V).toFunctor.map (cellAt η.hom V x) ≫
        cellAt μ.hom V ((ι₁.app V).toFunctor.obj x) := by
    intro V x
    have := Z.isGroupoid V.as.unop
    have h1 := congrArg (fun m' => cellAt m' V x) hκ
    change (wL.app V).toFunctor.map (cellAt κ.hom V x) =
      𝟙 _ ≫ cellAt hcomm.hom V ((cL.app V).toFunctor.obj x) ≫ 𝟙 _ ≫
        (P.app V).toFunctor.map (cellAt η.hom V x) ≫ 𝟙 _ ≫
        cellAt μ.hom V ((ι₁.app V).toFunctor.obj x) ≫ 𝟙 _ ≫
        (pL.app V).toFunctor.map (cellAt hcomm₁.inv V x) ≫ 𝟙 _ ≫
        cellAt sq.inv V ((r₁.app V).toFunctor.obj x) ≫ 𝟙 _ at h1
    simp only [Category.id_comp, Category.comp_id] at h1
    rw [h1]
    have hsq_inv : cellAt sq.inv V ((r₁.app V).toFunctor.obj x) ≫
        cellAt sq.hom V ((r₁.app V).toFunctor.obj x) = 𝟙 _ :=
      congrArg (fun m' => cellAt m' V ((r₁.app V).toFunctor.obj x)) sq.inv_hom_id
    have hhc_inv : (pL.app V).toFunctor.map (cellAt hcomm₁.inv V x) ≫
        (pL.app V).toFunctor.map (cellAt hcomm₁.hom V x) = 𝟙 _ := by
      rw [← Functor.map_comp]
      have h : cellAt hcomm₁.inv V x ≫ cellAt hcomm₁.hom V x = 𝟙 _ :=
        congrArg (fun m' => cellAt m' V x) hcomm₁.inv_hom_id
      rw [h, CategoryTheory.Functor.map_id]
    simp only [Category.assoc, ← Category.assoc (cellAt sq.inv V _), hsq_inv, Category.id_comp]
    rw [hhc_inv]
    erw [Category.comp_id]
  -- Prove IsTwoCartesianWithCell via FibreCartesian pasting + cancel
  have hκ_cart : IsTwoCartesianWithCell (F := D0) (X := W) (F' := D0₁) (X' := W₁) zp q c zp₁ κ := by
    have := W.isGroupoid
    have := W₁.isGroupoid
    have := Z.isGroupoid
    have := Z₁.isGroupoid
    have := Dtot.isGroupoid
    have := Dtot₁.isGroupoid
    have hη_p := isTwoCartesianWithCell_iff_points.1 hη
    have hμ_p := isTwoCartesianWithCell_iff_points.1 hμ
    have hsq_p := isTwoCartesianWithCell_iff_points.1 hsq
    refine isTwoCartesianWithCell_iff_points.2 ?_
    have hfc : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ,
        FibreCartesian (cL.app V).toFunctor (r₁.app V).toFunctor
          (r.app V).toFunctor (qL.app V).toFunctor (κ.hom.as.app V).toNatTrans := by
      intro V
      -- Paste hη and hμ on fibre V
      let cF := (cL.app V).toFunctor
      let ιF := (ι₀.app V).toFunctor
      let ι₁F := (ι₁.app V).toFunctor
      let mF := (mL.app V).toFunctor
      let PF := (P.app V).toFunctor
      let P₁F := (P₁.app V).toFunctor
      let pF := (pL.app V).toFunctor
      let ηF := (η.hom.as.app V).toNatTrans
      let μF := (μ.hom.as.app V).toNatTrans
      let pasteCell : cF ⋙ (ιF ⋙ PF) ⟶ (ι₁F ⋙ P₁F) ⋙ pF :=
        { app := fun x => PF.map (ηF.app x) ≫ μF.app (ι₁F.obj x)
          naturality := fun x y f => by
            dsimp
            have hηnat : ιF.map (cF.map f) ≫ ηF.app y = ηF.app x ≫ mF.map (ι₁F.map f) :=
              ηF.naturality f
            have hμnat : PF.map (mF.map (ι₁F.map f)) ≫ μF.app (ι₁F.obj y) =
                μF.app (ι₁F.obj x) ≫ pF.map (P₁F.map (ι₁F.map f)) :=
              μF.naturality (ι₁F.map f)
            rw [← Category.assoc, ← PF.map_comp, hηnat, PF.map_comp, Category.assoc,
              hμnat, Category.assoc] }
      have hpaste : FibreCartesian cF (ι₁F ⋙ P₁F) (ιF ⋙ PF) pF pasteCell := by
        refine (fibreCartesian_iff _ _ _ _ _).2 ⟨?_, ?_, ?_⟩
        · intro x y f g h1 h2
          refine hη_p.1 V x y f g h1 (hμ_p.1 V _ _ _ _ ?_ h2)
          have h := congrArg (fun k => inv (ηF.app x) ≫ ιF.map k ≫ ηF.app y) h1
          have hnf : ιF.map (cF.map f) ≫ ηF.app y = ηF.app x ≫ mF.map (ι₁F.map f) :=
            ηF.naturality f
          have hng : ιF.map (cF.map g) ≫ ηF.app y = ηF.app x ≫ mF.map (ι₁F.map g) :=
            ηF.naturality g
          rw [hnf, hng] at h
          simpa using h
        · intro x y a b hw'
          let a' := inv (ηF.app x) ≫ ιF.map a ≫ ηF.app y
          have ha' : PF.map a' ≫ μF.app (ι₁F.obj y) = μF.app (ι₁F.obj x) ≫ pF.map b := by
            dsimp only [a']
            rw [PF.map_comp, PF.map_comp, PF.map_inv, Category.assoc, Category.assoc,
              IsIso.inv_comp_eq]
            dsimp only [pasteCell, Functor.comp_map] at hw'
            simpa only [Category.assoc] using hw'
          obtain ⟨d, hd1, hd2⟩ := hμ_p.2.1 V (ι₁F.obj x) (ι₁F.obj y) a' b ha'
          obtain ⟨f, hf1, hf2⟩ := hη_p.2.1 V x y a d (by
            rw [hd1]; dsimp only [a']
            change ιF.map a ≫ ηF.app y = ηF.app x ≫ inv (ηF.app x) ≫ ιF.map a ≫ ηF.app y
            simp)
          exact ⟨f, hf1, (congrArg P₁F.map hf2).trans hd2⟩
        · intro a b t
          obtain ⟨d, f₁, g₁, hw1⟩ := hμ_p.2.2 V (ιF.obj a) b t
          obtain ⟨x, f₂, g₂, hw2⟩ := hη_p.2.2 V a d (inv f₁)
          refine ⟨x, f₂, P₁F.map g₂ ≫ g₁, ?_⟩
          dsimp [pasteCell]
          have hf₂ : ιF.map f₂ = ηF.app x ≫ mF.map g₂ ≫ f₁ := by
            have h := congrArg (· ≫ f₁) hw2
            simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h
            exact h
          have hμnat : PF.map (mF.map g₂) ≫ μF.app d = μF.app (ι₁F.obj x) ≫ pF.map (P₁F.map g₂) :=
            μF.naturality g₂
          rw [hf₂, PF.map_comp, PF.map_comp, Category.assoc, Category.assoc, hw1,
            ← Category.assoc (PF.map (mF.map g₂)), hμnat, Category.assoc, pF.map_comp,
            Category.assoc]
      have hsq_fc : FibreCartesian (qL.app V).toFunctor (w₁L.app V).toFunctor
          (wL.app V).toFunctor pF (sq.hom.as.app V).toNatTrans :=
        (fibreCartesian_iff _ _ _ _ _).2 ⟨hsq_p.1 V, hsq_p.2.1 V, hsq_p.2.2 V⟩
      exact hsq_fc.cancel hpaste (hcomm.hom.as.app V).toNatTrans (hcomm₁.hom.as.app V).toNatTrans
        (κ.hom.as.app V).toNatTrans (fun x => hκ_pt V x)
    exact ⟨fun V => ((fibreCartesian_iff _ _ _ _ _).1 (hfc V)).1,
      fun V => ((fibreCartesian_iff _ _ _ _ _).1 (hfc V)).2.1,
      fun V => ((fibreCartesian_iff _ _ _ _ _).1 (hfc V)).2.2⟩
  refine ⟨κ, hκ_cart, fun y => ?_⟩
  rcases y with ⟨T, x⟩
  have h1 := congrArg (ι Z.toSchPseudofunctor T).map (hκ_pt ⟨op T⟩ x)
  simp only [Functor.map_comp] at h1
  rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
    coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
  have hsq_eq : squareCellComponent q w w₁ p sq ((map zp₁).obj ⟨T, x⟩) =
      (ι Z.toSchPseudofunctor T).map (cellAt sq.hom ⟨op T⟩ ((zp₁.app ⟨op T⟩).toFunctor.obj x)) := by
    dsimp only [squareCellComponent, totalModificationComponent]
    have hL : (Pseudofunctor.CoGrothendieck.mapCompIso q w).inv.app ((map zp₁).obj ⟨T, x⟩) = 𝟙 _ :=
      rfl
    have hR : (Pseudofunctor.CoGrothendieck.mapCompIso w₁ p).hom.app ((map zp₁).obj ⟨T, x⟩) = 𝟙 _ :=
      rfl
    rw [hL, hR]
    erw [Category.id_comp, Category.comp_id]
    rw [Functor.mapIso_hom, Iso.app_hom, Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  rw [hsq_eq]
  exact h1

end HodgeAtoms.Stack
