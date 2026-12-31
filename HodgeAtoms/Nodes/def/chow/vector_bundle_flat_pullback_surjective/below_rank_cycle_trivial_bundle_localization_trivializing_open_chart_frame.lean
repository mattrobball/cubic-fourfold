module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.frame_open_cover
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Sites.Big.Unit
import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

open CategoryTheory.Limits Opposite
open scoped MonoidalCategory
attribute [local instance] CategoryTheory.uliftCategory

/-- Send a finite free module to the big site and restrict to any family of tests.
Additivity turns the finite coproduct into a product before passing to the big site. -/
private theorem chartBigFree {V : Scheme.{u}} {C : Type (u+1)} [Category.{u} C]
    (q : C ⥤ Over V) (M : V.Modules) (I : Type u) [Finite I] (r : ℕ)
    (hcard : Nat.card I = r) (e : M ≅ (FiniteLocallyFreeSheaf.free V I).obj) :
    Nonempty ((PresheafOfModules.pushforward₀ q _).obj M.bigPresheaf ≅
      ∏ᶜ fun _ : ULift.{u} (Fin r) =>
        PresheafOfModules.unit (q.op ⋙ V.bigRingCatSheaf.obj)) := by
  classical
  let F := V.bigPresheafFunctor ⋙ PresheafOfModules.pushforward₀ q _
  have hF : F.Additive := by
    constructor
    intro X Y f g
    apply PresheafOfModules.hom_ext
    intro T
    let t := (q.obj T.unop).hom
    exact congrArg (fun k => k.val.app (op ⊤))
      ((Scheme.Modules.pullback t).map_add (f := f) (g := g))
  let A : I → V.Modules := fun _ => 𝟙_ V.Modules
  let ef : M ≅ ∐ A := e ≪≫ eqToIso (FiniteLocallyFreeSheaf.free_obj V I)
  let ep : M ≅ ∏ᶜ A :=
    ef ≪≫ (biproduct.isoCoproduct A).symm ≪≫ biproduct.isoProduct A
  let B := PresheafOfModules.unit (q.op ⋙ V.bigRingCatSheaf.obj)
  let eu : F.obj (𝟙_ V.Modules) ≅ B :=
    (PresheafOfModules.pushforward₀ q _).mapIso
      ((SheafOfModules.forget _).mapIso V.bigSheafUnitIso)
  let ε : I ≃ ULift.{u} (Fin r) := (Finite.equivFinOfCardEq hcard).trans Equiv.ulift.symm
  let ec : (∏ᶜ fun i => F.obj (A i)) ≅ ∏ᶜ fun _ : I => B :=
    Pi.mapIso (fun _ => eu)
  exact ⟨F.mapIso ep ≪≫ PreservesProduct.iso F A ≪≫ ec ≪≫ Pi.reindex ε (fun _ => B)⟩

/-- Restrict a Cartesian module on the stack of U to W through V. Each test over W
maps to the identity test of U, and the intervening map to V records the chosen frame. -/
private theorem chartRestrictFrame {W V U : Scheme.{u}} (i : W ⟶ V) (j : V ⟶ U)
    (D : StackFiniteLocallyFreeModule (schemeStack U)) (I : Type u) [Finite I] (r : ℕ)
    (hcard : Nat.card I = r)
    (e : (FiniteLocallyFreeSheaf.pullback j).obj
        (D.pullback ⟨U, ULift.up (Discrete.mk (𝟙 U))⟩) ≅ FiniteLocallyFreeSheaf.free V I) :
    Nonempty ((stackFiniteLocallyFree_pullback (schemeStackMap (i ≫ j)) D).carrier ≅
      ∏ᶜ fun _ : ULift.{u} (Fin r) => SheafOfModules.unit
        (TauCeti.SheafOfModules.ringCatSheaf
          (StackBigFlatSite.structureSheaf (schemeStack W).toSchPseudofunctor
            (schemeStack W).isGroupoid))) := by
  let C := (schemeStack W).toSchPseudofunctor.CoGrothendieck
  let z : (schemeStack U).toSchPseudofunctor.CoGrothendieck :=
    ⟨U, ULift.up (Discrete.mk (𝟙 U))⟩
  let t (x : C) : x.base ⟶ W := x.fiber.down.as
  have ht {x y : C} (f : x ⟶ y) : f.base ≫ t y = t x :=
    (Discrete.eq_of_hom f.fiber).symm
  let q : C ⥤ Over V :=
    { obj x := Over.mk (t x ≫ i)
      map {x y} f := Over.homMk f.base ((Category.assoc f.base (t y) i).symm.trans
        (congrArg (· ≫ i) (ht f)))
      map_id _ := by ext1; rfl
      map_comp _ _ := by ext1; rfl }
  let m := Pseudofunctor.CoGrothendieck.map (schemeStackMap (i ≫ j))
  let a (x : C) : m.obj x ⟶ z :=
    { base := (t x ≫ i) ≫ j
      fiber := by
        apply Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj U)
        have h : ((schemeStackMap (i ≫ j)).app ⟨op x.base⟩).toFunctor.obj x.fiber =
            ULift.up (Discrete.mk (t x ≫ i ≫ j)) := by
          rw [schemeStackMap_def]
          rfl
        exact (congrArg (fun b => b.down.as) h).trans
          ((Category.assoc (t x) i j).symm.trans (Category.comp_id _).symm) }
  have ha {x y : C} (f : x ⟶ y) : m.map f ≫ a y = a x := by
    exact Pseudofunctor.CoGrothendieck.Hom.ext _ _
      (Over.w ((q ⋙ Over.map j).map f))
      (Discrete.hom_eq (X := (m.obj x).fiber.down)
        (Y := (((schemeStack U).toSchPseudofunctor.map
          (m.map f ≫ a y).base.op.toLoc).toFunctor.obj z.fiber).down))
  let L : C ⥤ Over z :=
    { obj x := Over.mk (a x)
      map f := Over.homMk (m.map f) (ha f)
      map_id x := by ext1; exact m.map_id x
      map_comp f g := by ext1; exact m.map_comp f g }
  let M : U.Modules := (D.pullback z).obj
  let N : V.Modules := (Scheme.Modules.pullback j).obj M
  let eN : N ≅ (FiniteLocallyFreeSheaf.free V I).obj :=
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j (D.pullback z))).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree V).ι.mapIso e
  let R := TauCeti.SheafOfModules.ringCatSheaf
    (StackBigFlatSite.structureSheaf (schemeStack W).toSchPseudofunctor (schemeStack W).isGroupoid)
  let P : PresheafOfModules.{u} R.obj := (PresheafOfModules.pushforward₀ q _).obj N.bigPresheaf
  let e₁ : (stackFiniteLocallyFree_pullback (schemeStackMap (i ≫ j)) D).carrier.val ≅
      (PresheafOfModules.pushforward₀ (q ⋙ Over.map j) _).obj M.bigPresheaf :=
    eqToIso (stackFiniteLocallyFree_pullback_carrier_val _ _) ≪≫
      (PresheafOfModules.pushforward₀ L _).mapIso (D.pullbackIso z)
  let e₂ : (PresheafOfModules.pushforward₀ (q ⋙ Over.map j) _).obj M.bigPresheaf ≅ P :=
    PresheafOfModules.isoMk
      (fun X => (Scheme.Modules.bigSectionsPullbackEquiv j M (q.obj X.unop)).toModuleIso)
      (fun _ _ f => by
        ext s
        exact Scheme.Modules.bigSectionsPullbackEquiv_bigSectionsRestrict j M (q.map f.unop) s)
  obtain ⟨e₃⟩ := chartBigFree q N I r hcard eN
  let B : ULift.{u} (Fin r) → SheafOfModules.{u} R := fun _ => SheafOfModules.unit R
  exact ⟨(SheafOfModules.forget R).preimageIso
    (e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ (PreservesProduct.iso (SheafOfModules.forget R) B).symm)⟩

/-- Étale chart with a frame: on a nonempty affine étale atlas `U` of a
separated finite-type Deligne–Mumford stack `Y` over a field, the pullback
of a constant-rank finite locally free module `E` to the atlas scheme is
free on some nonempty affine open `W`, and the resulting chart
`W → Y` is étale and locally quasi-finite representable with a frame of
the pulled-back module. -/
@[blueprint "vector_bundle_below_rank_cycle_trivial_bundle.localization.trivializing_open.chart_frame"]
theorem vectorBundleBelowRankCycleLocalizationTrivializingOpenChartFrame
    {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (r : ℕ) (E : StackFiniteLocallyFreeModule Y.X)
    (hr : ∀ (x : Pseudofunctor.CoGrothendieck Y.X.toSchPseudofunctor) (t : x.base),
      (E.pullback x).rank t = r)
    (U : Over (Spec (CommRingCat.of K)))
    (p : StackOver.Hom ⟨schemeStack U.left, schemeStackMap U.hom⟩ Y)
    (hUaff : IsAffine U.left) (hUft : LocallyOfFiniteType U.hom)
    (hEt : IsRepresentableWith (HoldsViaSome @Etale) p.left)
    (hNe : Nonempty U.left) :
    ∃ (W : Over (Spec (CommRingCat.of K)))
      (c : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map W.hom))) Y),
      Nonempty W.left ∧ IsAffine W.left ∧ LocallyOfFiniteType W.hom ∧
      IsRepresentableWith (HoldsViaSome @Etale) c.left ∧
      IsRepresentableWith (HoldsViaSome @LocallyQuasiFinite) c.left ∧
      Nonempty ((stackFiniteLocallyFree_pullback c.left E).carrier ≅
        CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
          (fun _ : ULift.{u} (Fin r) => _root_.SheafOfModules.unit
            (TauCeti.SheafOfModules.ringCatSheaf
              (StackBigFlatSite.structureSheaf
                (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map W.hom))).X.toSchPseudofunctor
                (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map W.hom))).X.isGroupoid))))) := by
  classical
  -- The argument only needs a nonempty étale chart locally of finite type over K.
  clear hY hUaff
  let b : schemeStack U.left ⟶ Y.X := p.left
  let D := stackFiniteLocallyFree_pullback b E
  let x : (schemeStack U.left).toSchPseudofunctor.CoGrothendieck :=
    ⟨U.left, ULift.up (Discrete.mk (𝟙 U.left))⟩
  have hRank : FiniteLocallyFreeSheaf.isConstantRank U.left r (D.pullback x) :=
    (FiniteLocallyFreeSheaf.isConstantRank_iff (D.pullback x) r).2 (by
      intro t
      exact (congrArg (fun M : FiniteLocallyFreeSheaf U.left => M.rank t)
        (stackFiniteLocallyFree_pullback_pullback b E x)).trans
          (hr ((Pseudofunctor.CoGrothendieck.map b).obj x) t))
  obtain ⟨𝒰, h𝒰⟩ := frame_open_cover (D.pullback x) r hRank
  obtain ⟨u⟩ := hNe
  obtain ⟨j, w, -⟩ := 𝒰.exists_eq u
  obtain ⟨I, hI, hcard, hframe⟩ := h𝒰 j
  obtain ⟨V, ⟨A, hA, rfl⟩, hwA, -⟩ :=
    (𝒰.X j).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w) isOpen_univ
  let W : Over (Spec (CommRingCat.of K)) := Over.mk (Scheme.Opens.ι (X := 𝒰.X j) A ≫ 𝒰.f j ≫ U.hom)
  have hWne : Nonempty W.left := ⟨⟨w, hwA⟩⟩
  have hWaff : IsAffine W.left := hA
  have hfj : IsOpenImmersion (𝒰.f j) := 𝒰.map_prop j
  have hWft : LocallyOfFiniteType W.hom := by
    have h₁ : LocallyOfFiniteType (Scheme.Opens.ι (X := 𝒰.X j) A) :=
      locallyOfFiniteType_of_isOpenImmersion _
    have h₂ : LocallyOfFiniteType (𝒰.f j) := locallyOfFiniteType_of_isOpenImmersion _
    have h₃ : LocallyOfFiniteType (𝒰.f j ≫ U.hom) :=
      @locallyOfFiniteType_comp _ _ _ (𝒰.f j) U.hom h₂ hUft
    exact @locallyOfFiniteType_comp _ _ _ (Scheme.Opens.ι (X := 𝒰.X j) A)
      (𝒰.f j ≫ U.hom) h₁ h₃
  let i := Scheme.Opens.ι (X := 𝒰.X j) A
  let f : W.left ⟶ U.left := i ≫ 𝒰.f j
  have hf : IsOpenImmersion f := IsOpenImmersion.comp i (𝒰.f j)
  let d : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map W.hom)))
      ⟨schemeStack U.left, schemeStackMap U.hom⟩ :=
    Over.homMk (schemeStackMap f) (by
      have hw : f ≫ U.hom = W.hom := Category.assoc i (𝒰.f j) U.hom
      exact (schemeStackMap_comp_eq f U.hom).symm.trans
        ((congrArg schemeStackMap hw).trans (schemeStackMap_def W.hom)))
  let c : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map W.hom))) Y :=
    Over.homMk (d.left ≫ p.left)
      ((Category.assoc d.left p.left Y.toOver.hom).trans
        ((congrArg (d.left ≫ ·) (Over.w p)).trans (Over.w d)))
  have hc : IsRepresentableWith (HoldsViaSome @Etale) c.left :=
    compositionRepresentableEtale _ p.left (schemeStackMap_openImmersion_representableEtale f) hEt
  refine ⟨W, c, hWne, hWaff, hWft, hc, ?_, ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := (isRepresentableWith_iff _).mp hc
    refine (isRepresentableWith_iff _).mpr ⟨h₁, h₂, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := h₃ T t
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists _).mp hR
    refine ⟨R, (holdsViaSome_iff_exists _).mpr ⟨π, ?_⟩⟩
    have he : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact LocallyQuasiFinite.of_formallyUnramified (yoneda.preimage (π.a ≫ R.toBase))
  · obtain ⟨e⟩ := hframe
    obtain ⟨e'⟩ := chartRestrictFrame i (𝒰.f j) D I r hcard e
    exact ⟨(stackFiniteLocallyFree_pullbackCompIso (schemeStackMap f) p.left E).symm ≪≫ e'⟩

end HodgeAtoms.Stack
