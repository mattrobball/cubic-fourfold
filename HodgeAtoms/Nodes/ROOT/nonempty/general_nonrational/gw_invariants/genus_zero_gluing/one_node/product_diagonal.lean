module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.Concepts.scheme_stack_map_to_scheme_pullback
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The square of a scheme over the base. -/
local notation "sq(" Y ")" => Over.mk (pullback.fst (Over.hom Y) (Over.hom Y) ≫ Over.hom Y)

/-- The two components of a map to `Y × Y` are maps over the base. -/
theorem exists_components {S : Scheme.{0}} {Y : Over S} {B : StackOver S}
    (t : StackOver.Hom B (schemeOverStack sq(Y))) :
    ∃ a b : StackOver.Hom B (schemeOverStack Y),
      t.left.vcomp (schemeStackMap (pullback.fst Y.hom Y.hom)) = a.left ∧
      t.left.vcomp (schemeStackMap (pullback.snd Y.hom Y.hom)) = b.left := by
  have htoBase : ∀ G : Over S, (schemeOverStack G).toBase = schemeStackMap G.hom := by
    intro G
    change HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map G.hom).hom =
      schemeStackMap G.hom
    rw [HodgeAtoms.schemeStackMap_def,
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_map_hom]
  have hpt : ∀ {V' V : Scheme.{0}} (φ : V' ⟶ V) (b : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (z : (schemeStack V').toSchPseudofunctor.obj b),
      (((schemeStackMap φ).app b).toFunctor.obj z).down.as = z.down.as ≫ φ := by
    intro V' V φ b z
    rw [HodgeAtoms.schemeStackMap_def]
    rfl
  have hstr : ∀ (G : Over S) {T : Scheme.{0}}
      (z : (schemeStack G.left).toSchPseudofunctor.obj (.mk (op T))),
      (schemeOverStack G).str z = z.down.as ≫ G.hom := by
    intro G T z
    show pt (yoneda.obj S) (((schemeOverStack G).toBase.app (.mk (op T))).toFunctor.obj z) =
      z.down.as ≫ G.hom
    rw [htoBase G]
    exact hpt G.hom _ z
  refine ⟨StackOver.Hom.mk' (t.left.vcomp (schemeStackMap (pullback.fst Y.hom Y.hom))) ?_,
    StackOver.Hom.mk' (t.left.vcomp (schemeStackMap (pullback.snd Y.hom Y.hom))) ?_, rfl, rfl⟩
  · intro T x
    calc (schemeOverStack Y).str
          (((t.left.vcomp (schemeStackMap (pullback.fst Y.hom Y.hom))).app (.mk (op T))).toFunctor.obj x)
        = ((t.left.app (.mk (op T))).toFunctor.obj x).down.as ≫
            (pullback.fst Y.hom Y.hom ≫ Y.hom) := by
          show (schemeOverStack Y).str
              (((schemeStackMap (pullback.fst Y.hom Y.hom)).app (.mk (op T))).toFunctor.obj
                ((t.left.app (.mk (op T))).toFunctor.obj x)) = _
          rw [hstr, hpt, Category.assoc]
      _ = (schemeOverStack sq(Y)).str ((t.left.app (.mk (op T))).toFunctor.obj x) :=
          (hstr sq(Y) _).symm
      _ = B.str x := t.str_app T x
  · intro T x
    calc (schemeOverStack Y).str
          (((t.left.vcomp (schemeStackMap (pullback.snd Y.hom Y.hom))).app (.mk (op T))).toFunctor.obj x)
        = ((t.left.app (.mk (op T))).toFunctor.obj x).down.as ≫
            (pullback.snd Y.hom Y.hom ≫ Y.hom) := by
          show (schemeOverStack Y).str
              (((schemeStackMap (pullback.snd Y.hom Y.hom)).app (.mk (op T))).toFunctor.obj
                ((t.left.app (.mk (op T))).toFunctor.obj x)) = _
          rw [hstr, hpt, Category.assoc]
      _ = (schemeOverStack sq(Y)).str ((t.left.app (.mk (op T))).toFunctor.obj x) :=
          (congrArg (fun φ => ((t.left.app (.mk (op T))).toFunctor.obj x).down.as ≫ φ)
            (pullback.condition).symm).trans (hstr sq(Y) _).symm
      _ = B.str x := t.str_app T x

/-- Two maps from a stack to a scheme `Y` over a base are the components of one map to `Y × Y`. -/
theorem existsUnique_hom_square {S : Scheme.{0}} {Y : Over S} {B : StackOver S}
    (a b : StackOver.Hom B (schemeOverStack Y)) :
    ∃! t : StackOver.Hom B (schemeOverStack sq(Y)),
      t.left.vcomp (schemeStackMap (pullback.fst Y.hom Y.hom)) = a.left ∧
      t.left.vcomp (schemeStackMap (pullback.snd Y.hom Y.hom)) = b.left := by
  have htoBase : ∀ G : Over S, (schemeOverStack G).toBase = schemeStackMap G.hom := by
    intro G
    change HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map G.hom).hom =
      schemeStackMap G.hom
    rw [HodgeAtoms.schemeStackMap_def,
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_map_hom]
  have hpt : ∀ {V' V : Scheme.{0}} (φ : V' ⟶ V) (bb : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (z : (schemeStack V').toSchPseudofunctor.obj bb),
      (((schemeStackMap φ).app bb).toFunctor.obj z).down.as = z.down.as ≫ φ := by
    intro V' V φ bb z
    rw [HodgeAtoms.schemeStackMap_def]
    rfl
  have hstr : ∀ (G : Over S) {T : Scheme.{0}}
      (z : (schemeStack G.left).toSchPseudofunctor.obj (.mk (op T))),
      (schemeOverStack G).str z = z.down.as ≫ G.hom := by
    intro G T z
    show pt (yoneda.obj S) (((schemeOverStack G).toBase.app (.mk (op T))).toFunctor.obj z) =
      z.down.as ≫ G.hom
    rw [htoBase G]
    exact hpt G.hom _ z
  have hw : a.left.vcomp (schemeStackMap Y.hom) = b.left.vcomp (schemeStackMap Y.hom) := by
    have ha : a.left.vcomp (schemeStackMap Y.hom) = B.toBase := by
      rw [← htoBase Y]
      exact Over.w a
    have hb : b.left.vcomp (schemeStackMap Y.hom) = B.toBase := by
      rw [← htoBase Y]
      exact Over.w b
    rw [ha, hb]
  let F := schemeStackMapToSchemePullback Y.hom Y.hom a.left b.left hw
  have hFobj : ∀ (T : Scheme.{0}) (x : B.X.toSchPseudofunctor.obj (.mk (op T))),
      ((F.app (.mk (op T))).toFunctor.obj x).down.as =
        pullback.lift (((a.left.app (.mk (op T))).toFunctor.obj x).down.as)
          (((b.left.app (.mk (op T))).toFunctor.obj x).down.as)
          (congrArg (fun A : StackInGroupoids.Hom B.X (schemeStack S) =>
            ((A.app (.mk (op T))).toFunctor.obj x).down.as) hw) := by
    intro T x
    rfl
  have hFfst : F.vcomp (schemeStackMap (pullback.fst Y.hom Y.hom)) = a.left := by
    apply hom_schemeStack_eq_of_iso
    apply strongTransIsoSchemeStackOfObjEq
    intro T x
    show (((schemeStackMap (pullback.fst Y.hom Y.hom)).app (.mk (op T))).toFunctor.obj
        ((F.app (.mk (op T))).toFunctor.obj x)).down.as =
      ((a.left.app (.mk (op T))).toFunctor.obj x).down.as
    rw [hpt, hFobj, pullback.lift_fst]
  have hFsnd : F.vcomp (schemeStackMap (pullback.snd Y.hom Y.hom)) = b.left := by
    apply hom_schemeStack_eq_of_iso
    apply strongTransIsoSchemeStackOfObjEq
    intro T x
    show (((schemeStackMap (pullback.snd Y.hom Y.hom)).app (.mk (op T))).toFunctor.obj
        ((F.app (.mk (op T))).toFunctor.obj x)).down.as =
      ((b.left.app (.mk (op T))).toFunctor.obj x).down.as
    rw [hpt, hFobj, pullback.lift_snd]
  refine ⟨StackOver.Hom.mk' F ?_, ⟨?_, ?_⟩, ?_⟩
  · intro T x
    calc (schemeOverStack sq(Y)).str ((F.app (.mk (op T))).toFunctor.obj x)
        = ((F.app (.mk (op T))).toFunctor.obj x).down.as ≫
            (pullback.fst Y.hom Y.hom ≫ Y.hom) := hstr sq(Y) _
      _ = ((a.left.app (.mk (op T))).toFunctor.obj x).down.as ≫ Y.hom := by
          rw [hFobj, ← Category.assoc, pullback.lift_fst]
      _ = (schemeOverStack Y).str ((a.left.app (.mk (op T))).toFunctor.obj x) :=
          (hstr Y _).symm
      _ = B.str x := a.str_app T x
  · show F.vcomp (schemeStackMap (pullback.fst Y.hom Y.hom)) = a.left
    exact hFfst
  · show F.vcomp (schemeStackMap (pullback.snd Y.hom Y.hom)) = b.left
    exact hFsnd
  · intro t' ht'
    have hc1 : ∀ (T : Scheme.{0}) (x : B.X.toSchPseudofunctor.obj (.mk (op T))),
        ((t'.left.app (.mk (op T))).toFunctor.obj x).down.as ≫ pullback.fst Y.hom Y.hom =
          ((a.left.app (.mk (op T))).toFunctor.obj x).down.as := by
      intro T x
      rw [← hpt (pullback.fst Y.hom Y.hom) (.mk (op T))
        ((t'.left.app (.mk (op T))).toFunctor.obj x)]
      exact congrArg (fun φ : StackInGroupoids.Hom B.X (schemeStack Y.left) =>
        ((φ.app (.mk (op T))).toFunctor.obj x).down.as) ht'.1
    have hc2 : ∀ (T : Scheme.{0}) (x : B.X.toSchPseudofunctor.obj (.mk (op T))),
        ((t'.left.app (.mk (op T))).toFunctor.obj x).down.as ≫ pullback.snd Y.hom Y.hom =
          ((b.left.app (.mk (op T))).toFunctor.obj x).down.as := by
      intro T x
      rw [← hpt (pullback.snd Y.hom Y.hom) (.mk (op T))
        ((t'.left.app (.mk (op T))).toFunctor.obj x)]
      exact congrArg (fun φ : StackInGroupoids.Hom B.X (schemeStack Y.left) =>
        ((φ.app (.mk (op T))).toFunctor.obj x).down.as) ht'.2
    have hleft : t'.left = F := by
      apply hom_schemeStack_eq_of_iso
      apply strongTransIsoSchemeStackOfObjEq
      intro T x
      apply pullback.hom_ext
      · rw [hc1 T x, hFobj, pullback.lift_fst]
      · rw [hc2 T x, hFobj, pullback.lift_snd]
    obtain ⟨l, hl⟩ := t'
    have hlF : l = F := hleft
    subst hlF
    rfl

/-- **The diagonal of `Y` in a product `D × Y × Y`.** If `B₁ = D × Y` and `B₂ = B₁ × Y`, then the pullback
of the diagonal of `Y` along `B₂ ⟶ Y × Y` is again the product `D × Y`. -/
theorem productDiagonal_isTwoCartesian {S : Scheme.{0}} {Y : Over S} {D B₁ B₂ : StackOver S}
    (π₁ : StackOver.Hom B₁ D) (v₁ : StackOver.Hom B₁ (schemeOverStack Y))
    (_ : IsTwoCartesian v₁.left π₁.left (schemeStackMap Y.hom) D.toBase)
    (π₂ : StackOver.Hom B₂ B₁) (v₂ : StackOver.Hom B₂ (schemeOverStack Y))
    (_ : IsTwoCartesian v₂.left π₂.left (schemeStackMap Y.hom) B₁.toBase)
    (t : StackOver.Hom B₂ (schemeOverStack sq(Y)))
    (_ : t.left.vcomp (schemeStackMap (pullback.fst Y.hom Y.hom)) = π₂.left.vcomp v₁.left)
    (_ : t.left.vcomp (schemeStackMap (pullback.snd Y.hom Y.hom)) = v₂.left)
    (i : StackOver.Hom (schemeOverStack Y) (schemeOverStack sq(Y)))
    (_ : i.left = schemeStackMap (pullback.lift (𝟙 Y.left) (𝟙 Y.left) rfl)) :
    IsTwoCartesian (StackOver.twoFibreProductSnd t i).left
      ((StackOver.twoFibreProductFst t i).left.vcomp (π₂.left.vcomp π₁.left))
      (schemeStackMap Y.hom) D.toBase := by
  rename_i hsq1 hsq2 ht1 ht2 hi
  have htoBase : ∀ G : Over S, (schemeOverStack G).toBase = schemeStackMap G.hom := by
    intro G
    change HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map G.hom).hom =
      schemeStackMap G.hom
    rw [HodgeAtoms.schemeStackMap_def,
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_map_hom]
  have hpt : ∀ {V' V : Scheme.{0}} (φ : V' ⟶ V) (bb : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (z : (schemeStack V').toSchPseudofunctor.obj bb),
      (((schemeStackMap φ).app bb).toFunctor.obj z).down.as = z.down.as ≫ φ := by
    intro V' V φ bb z
    rw [HodgeAtoms.schemeStackMap_def]
    rfl
  have hstr : ∀ (G : Over S) {T : Scheme.{0}}
      (z : (schemeStack G.left).toSchPseudofunctor.obj (.mk (op T))),
      (schemeOverStack G).str z = z.down.as ≫ G.hom := by
    intro G T z
    show pt (yoneda.obj S) (((schemeOverStack G).toBase.app (.mk (op T))).toFunctor.obj z) =
      z.down.as ≫ G.hom
    rw [htoBase G]
    exact hpt G.hom _ z
  obtain ⟨⟨_, _, _, P₁, k₁, l₁, β₁, hβ₁⟩, hP₁, hk₁, hl₁⟩ := hsq1
  change P₁ = B₁.X.toSchPseudofunctor at hP₁
  subst P₁
  change HEq k₁ v₁.left at hk₁
  change HEq l₁ π₁.left at hl₁
  cases eq_of_heq hk₁
  cases eq_of_heq hl₁
  obtain ⟨⟨_, _, _, P₂, k₂, l₂, β₂, hβ₂⟩, hP₂, hk₂, hl₂⟩ := hsq2
  change P₂ = B₂.X.toSchPseudofunctor at hP₂
  subst P₂
  change HEq k₂ v₂.left at hk₂
  change HEq l₂ π₂.left at hl₂
  cases eq_of_heq hk₂
  cases eq_of_heq hl₂
  have hcanon : @IsTwoCartesian (StackOver.twoFibreProduct t i).X B₂.X (schemeOverStack Y).X
      (schemeOverStack sq(Y)).X
      (TauCeti.Stack.twoFiberProduct.fst t.left i.left)
      (TauCeti.Stack.twoFiberProduct.snd t.left i.left) t.left i.left := by
    refine isTwoCartesian_of_lift_isEquivalence _ _ _ _
      (TauCeti.Stack.twoFiberProduct.iso t.left i.left) ?_
    intro b
    refine { faithful := ⟨by
              intro x y m n h
              apply CategoricalPullback.hom_ext
              · exact congrArg CategoricalPullback.Hom.fst h
              · exact congrArg CategoricalPullback.Hom.snd h⟩,
             full := ⟨by
              intro x y μ
              exact ⟨μ, by
                apply CategoricalPullback.hom_ext <;> rfl⟩⟩,
             essSurj := ⟨by
              intro z
              exact ⟨z, ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _)
                (schemeStack_hom_subsingleton _ _ _)⟩⟩⟩ }
  have houter : IsTwoCartesian (π₂.left.vcomp π₁.left) t.left D.toBase
      ((schemeStackMap (pullback.fst Y.hom Y.hom)).vcomp (schemeStackMap Y.hom)) := by
    refine isTwoCartesian_of_lift_isEquivalence _ _ _ _ ?_ ?_
    · apply eqToIso
      apply strongTrans_eq_of_pt
      intro T x
      have hL : ((((π₂.left.vcomp π₁.left).vcomp D.toBase).app (.mk (op T))).toFunctor.obj x).down.as =
          B₂.str x :=
        (π₁.str_app T _).trans (π₂.str_app T x)
      have hR : (((t.left.vcomp ((schemeStackMap (pullback.fst Y.hom Y.hom)).vcomp
            (schemeStackMap Y.hom))).app (.mk (op T))).toFunctor.obj x).down.as =
          B₂.str x := by
        show (((schemeStackMap Y.hom).app (.mk (op T))).toFunctor.obj
            (((schemeStackMap (pullback.fst Y.hom Y.hom)).app (.mk (op T))).toFunctor.obj
              ((t.left.app (.mk (op T))).toFunctor.obj x))).down.as = B₂.str x
        rw [hpt, hpt]
        have c1 : ((t.left.app (.mk (op T))).toFunctor.obj x).down.as ≫
              pullback.fst Y.hom Y.hom =
            (((π₂.left.vcomp v₁.left).app (.mk (op T))).toFunctor.obj x).down.as := by
          rw [← hpt]
          exact congrArg (fun φ : StackInGroupoids.Hom B₂.X (schemeStack Y.left) =>
            ((φ.app (.mk (op T))).toFunctor.obj x).down.as) ht1
        rw [c1, ← hstr]
        exact (v₁.str_app T _).trans (π₂.str_app T x)
      show ((((π₂.left.vcomp π₁.left).vcomp D.toBase).app (.mk (op T))).toFunctor.obj x).down.as =
        (((t.left.vcomp ((schemeStackMap (pullback.fst Y.hom Y.hom)).vcomp
          (schemeStackMap Y.hom))).app (.mk (op T))).toFunctor.obj x).down.as
      rw [hL, hR]
    · intro b
      obtain ⟨T⟩ := b
      set F₁ := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        ((schemeStackMap Y.hom).app ⟨op T⟩).toFunctor (D.toBase.app ⟨op T⟩).toFunctor
        (B₁.X.toSchPseudofunctor.obj ⟨op T⟩)).obj
        ⟨(v₁.left.app ⟨op T⟩).toFunctor, (π₁.left.app ⟨op T⟩).toFunctor,
          Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β₁ ⟨op T⟩)⟩ with hF₁def
      haveI : F₁.IsEquivalence := hβ₁ (op T)
      set F₂ := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        ((schemeStackMap Y.hom).app ⟨op T⟩).toFunctor (B₁.toBase.app ⟨op T⟩).toFunctor
        (B₂.X.toSchPseudofunctor.obj ⟨op T⟩)).obj
        ⟨(v₂.left.app ⟨op T⟩).toFunctor, (π₂.left.app ⟨op T⟩).toFunctor,
          Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β₂ ⟨op T⟩)⟩ with hF₂def
      haveI : F₂.IsEquivalence := hβ₂ (op T)
      have hcomp1 : ∀ (T : Scheme.{0}) (w : B₂.X.toSchPseudofunctor.obj (.mk (op T))),
          ((t.left.app (.mk (op T))).toFunctor.obj w).down.as ≫ pullback.fst Y.hom Y.hom =
            ((v₁.left.app (.mk (op T))).toFunctor.obj
              ((π₂.left.app (.mk (op T))).toFunctor.obj w)).down.as := by
        intro T w
        rw [← hpt]
        exact congrArg (fun φ : StackInGroupoids.Hom B₂.X (schemeStack Y.left) =>
          ((φ.app (.mk (op T))).toFunctor.obj w).down.as) ht1
      have hcomp2 : ∀ (T : Scheme.{0}) (w : B₂.X.toSchPseudofunctor.obj (.mk (op T))),
          ((t.left.app (.mk (op T))).toFunctor.obj w).down.as ≫ pullback.snd Y.hom Y.hom =
            ((v₂.left.app (.mk (op T))).toFunctor.obj w).down.as := by
        intro T w
        rw [← hpt]
        exact congrArg (fun φ : StackInGroupoids.Hom B₂.X (schemeStack Y.left) =>
          ((φ.app (.mk (op T))).toFunctor.obj w).down.as) ht2
      refine { faithful := ⟨by
                intro x y m n h
                have hD : ((π₁.left.app ⟨op T⟩).toFunctor.map
                      ((π₂.left.app ⟨op T⟩).toFunctor.map m)) =
                    ((π₁.left.app ⟨op T⟩).toFunctor.map
                      ((π₂.left.app ⟨op T⟩).toFunctor.map n)) :=
                  congrArg CategoricalPullback.Hom.fst h
                have hπ₂ : (π₂.left.app ⟨op T⟩).toFunctor.map m =
                    (π₂.left.app ⟨op T⟩).toFunctor.map n := by
                  apply F₁.map_injective
                  apply CategoricalPullback.hom_ext
                  · exact schemeStack_hom_subsingleton _ _ _
                  · exact hD
                apply F₂.map_injective
                apply CategoricalPullback.hom_ext
                · exact schemeStack_hom_subsingleton _ _ _
                · exact hπ₂⟩,
               full := ⟨by
                intro x y μ
                have htx : ((t.left.app ⟨op T⟩).toFunctor.obj x).down.as =
                    ((t.left.app ⟨op T⟩).toFunctor.obj y).down.as :=
                  Discrete.eq_of_hom μ.snd
                have hv₂eq : ((v₂.left.app ⟨op T⟩).toFunctor.obj x) =
                    ((v₂.left.app ⟨op T⟩).toFunctor.obj y) := by
                  apply ULift.ext
                  apply Discrete.ext
                  rw [← hcomp2 T x, ← hcomp2 T y, htx]
                have hv₁eq : ((v₁.left.app ⟨op T⟩).toFunctor.obj
                      ((π₂.left.app ⟨op T⟩).toFunctor.obj x)) =
                    ((v₁.left.app ⟨op T⟩).toFunctor.obj
                      ((π₂.left.app ⟨op T⟩).toFunctor.obj y)) := by
                  apply ULift.ext
                  apply Discrete.ext
                  rw [← hcomp1 T x, ← hcomp1 T y, htx]
                let n₁ := F₁.preimage ⟨eqToHom hv₁eq, μ.fst,
                  schemeStack_hom_subsingleton _ _ _⟩
                have hn₁snd : (π₁.left.app ⟨op T⟩).toFunctor.map n₁ = μ.fst :=
                  congrArg CategoricalPullback.Hom.snd (F₁.map_preimage _)
                let m := F₂.preimage ⟨eqToHom hv₂eq, n₁,
                  schemeStack_hom_subsingleton _ _ _⟩
                have hm₂ : (π₂.left.app ⟨op T⟩).toFunctor.map m = n₁ :=
                  congrArg CategoricalPullback.Hom.snd (F₂.map_preimage _)
                refine ⟨m, ?_⟩
                apply CategoricalPullback.hom_ext
                · show (π₁.left.app ⟨op T⟩).toFunctor.map
                      ((π₂.left.app ⟨op T⟩).toFunctor.map m) = μ.fst
                  rw [hm₂]
                  exact hn₁snd
                · exact schemeStack_hom_subsingleton _ _ _⟩,
               essSurj := ⟨by
                intro z
                have hze : ((D.toBase.app ⟨op T⟩).toFunctor.obj z.fst).down.as =
                    ((((schemeStackMap (pullback.fst Y.hom Y.hom)).vcomp
                      (schemeStackMap Y.hom)).app ⟨op T⟩).toFunctor.obj z.snd).down.as :=
                  Discrete.eq_of_hom z.iso.hom
                have hze2 : ((((schemeStackMap (pullback.fst Y.hom Y.hom)).vcomp
                        (schemeStackMap Y.hom)).app (.mk (op T))).toFunctor.obj
                      z.snd).down.as =
                    (z.snd.down.as ≫ pullback.fst Y.hom Y.hom) ≫ Y.hom := by
                  show (((schemeStackMap Y.hom).app (.mk (op T))).toFunctor.obj
                      (((schemeStackMap (pullback.fst Y.hom Y.hom)).app (.mk (op T))).toFunctor.obj
                        z.snd)).down.as = _
                  rw [hpt, hpt]
                set y₁ := ((schemeStackMap (pullback.fst Y.hom Y.hom)).app
                  (.mk (op T))).toFunctor.obj z.snd with hy₁def
                have hy₁ : y₁.down.as = z.snd.down.as ≫ pullback.fst Y.hom Y.hom := by
                  rw [hy₁def]
                  exact hpt _ _ _
                set y₂ := ((schemeStackMap (pullback.snd Y.hom Y.hom)).app
                  (.mk (op T))).toFunctor.obj z.snd with hy₂def
                have hy₂ : y₂.down.as = z.snd.down.as ≫ pullback.snd Y.hom Y.hom := by
                  rw [hy₂def]
                  exact hpt _ _ _
                have h1 : (((schemeStackMap Y.hom).app (.mk (op T))).toFunctor.obj y₁).down.as =
                    ((D.toBase.app (.mk (op T))).toFunctor.obj z.fst).down.as := by
                  rw [hpt, hy₁, Category.assoc, hze, hze2, Category.assoc]
                obtain ⟨b₁, ⟨e₁⟩⟩ := Functor.EssSurj.mem_essImage F₁
                  ⟨y₁, z.fst, eqToIso (ULift.ext (Discrete.ext h1))⟩
                have hv₁ : ((v₁.left.app ⟨op T⟩).toFunctor.obj b₁).down.as =
                    z.snd.down.as ≫ pullback.fst Y.hom Y.hom := by
                  have hcc : ((v₁.left.app ⟨op T⟩).toFunctor.obj b₁).down.as =
                      y₁.down.as :=
                    Discrete.eq_of_hom
                      ((CategoricalPullback.π₁ ((schemeStackMap Y.hom).app ⟨op T⟩).toFunctor
                        (D.toBase.app ⟨op T⟩).toFunctor).map e₁.hom)
                  rw [hy₁] at hcc
                  exact hcc
                have hπ₁iso : ((π₁.left.app ⟨op T⟩).toFunctor.obj b₁) ≅ z.fst :=
                  (CategoricalPullback.π₂ ((schemeStackMap Y.hom).app ⟨op T⟩).toFunctor
                    (D.toBase.app ⟨op T⟩).toFunctor).mapIso e₁
                have h2 : (((schemeStackMap Y.hom).app (.mk (op T))).toFunctor.obj y₂).down.as =
                    ((B₁.toBase.app (.mk (op T))).toFunctor.obj b₁).down.as := by
                  rw [hpt, hy₂, Category.assoc]
                  show z.snd.down.as ≫ (pullback.snd Y.hom Y.hom ≫ Y.hom) = _
                  rw [← pullback.condition, ← Category.assoc, ← hv₁, ← hstr,
                    v₁.str_app]
                  rfl
                obtain ⟨b₂, ⟨e₂⟩⟩ := Functor.EssSurj.mem_essImage F₂
                  ⟨y₂, b₁, eqToIso (ULift.ext (Discrete.ext h2))⟩
                have hv₂ : ((v₂.left.app ⟨op T⟩).toFunctor.obj b₂).down.as =
                    z.snd.down.as ≫ pullback.snd Y.hom Y.hom := by
                  have hcc : ((v₂.left.app ⟨op T⟩).toFunctor.obj b₂).down.as =
                      y₂.down.as :=
                    Discrete.eq_of_hom
                      ((CategoricalPullback.π₁ ((schemeStackMap Y.hom).app ⟨op T⟩).toFunctor
                        (B₁.toBase.app ⟨op T⟩).toFunctor).map e₂.hom)
                  rw [hy₂] at hcc
                  exact hcc
                have hπ₂iso : ((π₂.left.app ⟨op T⟩).toFunctor.obj b₂) ≅ b₁ :=
                  (CategoricalPullback.π₂ ((schemeStackMap Y.hom).app ⟨op T⟩).toFunctor
                    (B₁.toBase.app ⟨op T⟩).toFunctor).mapIso e₂
                have htb : ((t.left.app ⟨op T⟩).toFunctor.obj b₂).down.as =
                    z.snd.down.as := by
                  apply pullback.hom_ext
                  · rw [hcomp1 T b₂, ← hv₁]
                    exact Discrete.eq_of_hom
                      ((v₁.left.app ⟨op T⟩).toFunctor.mapIso hπ₂iso).hom
                  · rw [hcomp2 T b₂, hv₂]
                refine ⟨b₂, ⟨?_⟩⟩
                exact CategoricalPullback.mkIso
                  (CategoryTheory.Functor.mapIso (π₁.left.app ⟨op T⟩).toFunctor hπ₂iso ≪≫
                    hπ₁iso)
                  (eqToIso (ULift.ext (Discrete.ext htb)))
                  (schemeStack_hom_subsingleton _ _ _)⟩ }
  have hcanon' : IsTwoCartesian (StackOver.twoFibreProductFst t i).left
      (StackOver.twoFibreProductSnd t i).left t.left i.left := hcanon
  have hbot : schemeStackMap Y.hom =
      i.left.vcomp ((schemeStackMap (pullback.fst Y.hom Y.hom)).vcomp
        (schemeStackMap Y.hom)) := by
    rw [hi, ← HodgeAtoms.Stack.schemeStackMap_comp_eq,
      ← HodgeAtoms.Stack.schemeStackMap_comp_eq, ← Category.assoc, pullback.lift_fst,
      Category.id_comp]
  exact isTwoCartesian_swap (isTwoCartesian_paste_left houter hcanon' rfl hbot)

end HodgeAtoms.Stack
