module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import Mathlib.CategoryTheory.Sites.Continuous
public import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_full
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.stacks_086U_bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.FormalSpace.FormalSchemeSpectrumComparisonIso
import StacksFrontier.AlgebraicGeometry.Spaces.TopologicalInvariance.SpacesEtaleEssSurj
import StacksFrontier.AlgebraicGeometry.Spaces.TopologicalInvariance.SmallEtale
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleTopologicalInvariance
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.UniversallyInjective.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.UniversalHomeomorphismRepresentable
import StacksFrontier.AlgebraicGeometry.Spaces.UniversalHomeomorphismFpqcLocalAtTarget
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteCriteria
import StacksFrontier.AlgebraicGeometry.UniversalHomeomorphismLocal.Basic

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

local notation "Charts" => (fun X : AlgSpace =>
  InducedCategory (AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)))
    (SchemeChartEtaleObjectData.object (X := StackInGroupoids.toSchPseudofunctor (ofAlgSpace X))))

/-- First geometric step for Stacks 05ZG: base-changing a scheme-chart etale object
`W` of `X` along a universal homeomorphism `j : X₀ ⟶ X` of algebraic spaces gives a
scheme-chart etale object `U` of `X₀`, with a Cartesian comparison map to `W` which is
again a universal homeomorphism as a morphism of presheaves. -/
private theorem stacks05ZG_chartPullback {X₀ X : AlgSpace.{u}} (j : X₀ ⟶ X)
    (hj : MorphismProperty.presheaf
      @TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism j.hom)
    (W : Charts X) :
    ∃ (U : Charts X₀) (c : U.object.V ⟶ W.object.V),
      IsPullback c.hom (homOfStrongTrans U.object.v) (homOfStrongTrans W.object.v) j.hom ∧
      MorphismProperty.presheaf
        @TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism c.hom := by
  -- The presheaf pullback space and its two projections.
  let vW : W.object.V.obj ⟶ X.obj := homOfStrongTrans W.object.v
  let Ppre : SchemePresheaf.{u} := pullback j.hom vW
  have hPalg : IsAlgebraicSpace Ppre :=
    isAlgebraicSpace_pullback _ _ X₀.property W.object.V.property X.property
  let Palg : AlgSpace.{u} := ⟨Ppre, hPalg⟩
  have hP : IsPullback (pullback.fst j.hom vW) (pullback.snd j.hom vW) j.hom vW :=
    IsPullback.of_hasPullback _ _
  -- `homOfStrongTrans` of a presheaf-induced transformation is the presheaf map.
  have hhom : ∀ {A B : SchemePresheaf.{u}} (α : A ⟶ B),
      homOfStrongTrans (ofPresheafHom α) = α := by
    intro A B α
    ext c x
    rfl
  -- The first projection is etale: base change of the etale chart `W.object.v`.
  have hisEt : IsRepresentableWith (HoldsViaSome @Etale)
      (ofPresheafHom (pullback.fst j.hom vW) :
        (ofAlgSpace Palg).toSchPseudofunctor.StrongTrans
          (ofAlgSpace X₀).toSchPseudofunctor) := by
    let m : StackInGroupoids.Hom (ofAlgSpace Palg) (ofAlgSpace X₀) :=
      ofPresheafHom (pullback.fst j.hom vW)
    show IsRepresentableWith (HoldsViaSome @Etale) m
    obtain ⟨_, _, hW⟩ := W.object.isEtale
    refine ⟨fun T => isGroupoid _ T, fun T => isGroupoid _ T, ?_⟩
    intro T t
    let k : yoneda.obj T ⟶ X₀.obj := homOfStrongTrans t
    let tY : (schemeStack T).toSchPseudofunctor.StrongTrans
        (ofAlgSpace X).toSchPseudofunctor :=
      ofPresheafHom (k ≫ j.hom)
    obtain ⟨R, hR⟩ := hW T tY
    obtain ⟨r, hr⟩ := R.exists_isPullback
    have hr' : IsPullback r R.toBase vW (k ≫ j.hom) := hr
    let l : R.space ⟶ Ppre := hP.lift (R.toBase ≫ k) r hr'.w.symm
    have hSnd : l ≫ pullback.snd j.hom vW = r := hP.lift_snd _ _ _
    have hLeft : IsPullback l R.toBase (pullback.fst j.hom vW) k := by
      apply IsPullback.of_right (h₁₂ := pullback.snd j.hom vW) (v₁₃ := vW)
        (h₂₂ := j.hom)
      · rw [hSnd]
        exact hr'
      · exact hP.lift_fst _ _ _
      · exact hP.flip
    have hLeft' : IsPullback l R.toBase
        (homOfStrongTrans m)
        (homOfStrongTrans t) := hLeft
    obtain ⟨R', e, he⟩ := exists_spaceRep_toBase_eq (m := m) (t := t)
      R.isAlgebraicSpace hLeft'
    refine ⟨R', ?_⟩
    have transfer {Q₁ Q₂ : SchemePresheaf.{u}} (e : Q₁ = Q₂) (q : Q₂ ⟶ yoneda.obj T) :
        HoldsViaSome @Etale (eqToHom e ≫ q) ↔ HoldsViaSome @Etale q := by
      subst Q₂
      simp
    rw [he]
    exact (transfer e _).mpr hR
  -- Representability by a scheme, from `hj` along the chart of `W`.
  let eWpres : yoneda.obj W.U ≅ W.object.V.obj :=
    AlgSpace.toPresheaf.mapIso W.chart.symm
  let gW : yoneda.obj W.U ⟶ X.obj := eWpres.hom ≫ vW
  obtain ⟨B, sndB, fstB, hB⟩ := hj.1 gW
  have hB' : IsPullback fstB (yoneda.map sndB ≫ eWpres.hom) j.hom vW := by
    apply hB.of_iso (Iso.refl _) (Iso.refl _) eWpres (Iso.refl _)
    · simp
    · simp
    · simp
    · simp [gW]
  let iP : Ppre ≅ yoneda.obj B := hP.isoIsPullback _ _ hB'
  let eP : Palg ≅ AlgSpace.ofScheme.obj B := ObjectProperty.isoMk _ iP
  let Uobj : AlgebraicSpaceEtaleObject (ofAlgSpace X₀).toSchPseudofunctor :=
    ⟨Palg, ofPresheafHom (pullback.fst j.hom vW), hisEt⟩
  let U : Charts X₀ := ⟨Uobj, B, eP⟩
  let c : Palg ⟶ W.object.V := ObjectProperty.homMk (pullback.snd j.hom vW)
  have hfirst : IsPullback c.hom (homOfStrongTrans U.object.v)
      (homOfStrongTrans W.object.v) j.hom := hP.flip
  refine ⟨U, c, hfirst, ?_⟩
  haveI : (MorphismProperty.presheaf
      @TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hfirst.flip hj

open scoped Bicategory Pseudofunctor.StrongTrans in
/-- The pullback functor on scheme-chart etale objects along a universal
homeomorphism `j : X₀ ⟶ X`: it sends a chart `W` of `X` to the chosen Cartesian
chart over `X₀` from `stacks05ZG_chartPullback`, with comparison map to `W`. -/
private theorem stacks05ZG_chartPullbackFunctor {X₀ X : AlgSpace.{u}} (j : X₀ ⟶ X)
    (hj : MorphismProperty.presheaf
      @TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism j.hom) :
    let underlying (Z : AlgSpace.{u}) : Charts Z ⥤ AlgSpace.{u} :=
      { obj := fun A => A.object.V
        map := fun i => i.hom.φ
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    ∃ (P : Charts X ⥤ Charts X₀) (c : P ⋙ underlying X₀ ⟶ underlying X),
      ∀ W, IsPullback (c.app W).hom (homOfStrongTrans (P.obj W).object.v)
        (homOfStrongTrans W.object.v) j.hom ∧
        MorphismProperty.presheaf
          @TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism (c.app W).hom := by
  choose U c hc using fun W => stacks05ZG_chartPullback j hj W
  have hpull : ∀ W, IsPullback (c W).hom (homOfStrongTrans (U W).object.v)
      (homOfStrongTrans W.object.v) j.hom := fun W => (hc W).1
  have hhc : ∀ W, MorphismProperty.presheaf
      @TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism (c W).hom :=
    fun W => (hc W).2
  -- A chart morphism preserves the structure maps, as presheaf maps.
  have hf : ∀ {W W' : Charts X} (f : W ⟶ W'),
      homOfStrongTrans W.object.v =
        f.hom.φ.hom ≫ homOfStrongTrans W'.object.v := by
    intro W W' f
    have h1 := homOfStrongTrans_functorial.2.2 f.hom.iso
    have h2 := homOfStrongTrans_functorial.2.1
      (Pseudofunctor.ofPresheafMap f.hom.φ.hom) W'.object.v
    have h3 : homOfStrongTrans (Pseudofunctor.ofPresheafMap f.hom.φ.hom) =
        f.hom.φ.hom := by
      ext s x
      rfl
    exact h1.trans (h2.trans (congrArg (· ≫ homOfStrongTrans W'.object.v) h3))
  -- The induced presheaf map between chosen pullback charts.
  let ψ : ∀ {W W' : Charts X} (f : W ⟶ W'), (U W).object.V.obj ⟶ (U W').object.V.obj :=
    fun {W W'} f => (hpull W').lift ((c W).hom ≫ f.hom.φ.hom)
      (homOfStrongTrans (U W).object.v) (by
        calc ((c W).hom ≫ f.hom.φ.hom) ≫ homOfStrongTrans W'.object.v
            = (c W).hom ≫ homOfStrongTrans W.object.v := by
              rw [Category.assoc, ← hf f]
          _ = homOfStrongTrans (U W).object.v ≫ j.hom := (hpull W).w)
  have hψfst : ∀ {W W' : Charts X} (f : W ⟶ W'),
      ψ f ≫ (c W').hom = (c W).hom ≫ f.hom.φ.hom :=
    fun f => (hpull _).lift_fst _ _ _
  have hψsnd : ∀ {W W' : Charts X} (f : W ⟶ W'),
      ψ f ≫ homOfStrongTrans (U W').object.v =
        homOfStrongTrans (U W).object.v :=
    fun f => (hpull _).lift_snd _ _ _
  -- The chart 2-cell for the induced map, from equality of presheaf maps.
  have hiso : ∀ {W W' : Charts X} (f : W ⟶ W'),
      @Iso ((ofAlgSpace (U W).object.V).toSchPseudofunctor ⟶
        (ofAlgSpace X₀).toSchPseudofunctor) _ (U W).object.v
        (Pseudofunctor.ofPresheafMap (ψ f) ≫
          ((U W').object.v :
            (ofAlgSpace (U W').object.V).toSchPseudofunctor ⟶
              (ofAlgSpace X₀).toSchPseudofunctor)) := by
    intro W W' f
    apply eqToIso
    apply strongTrans_eq_of_pt
    intro T x
    have hpt : (homOfStrongTrans (U W).object.v).app (Opposite.op T)
        (Pseudofunctor.ofPresheaf.objEquiv (Opposite.op T) x) =
      (homOfStrongTrans (U W').object.v).app (Opposite.op T)
        ((ψ f).app (Opposite.op T) (Pseudofunctor.ofPresheaf.objEquiv (Opposite.op T) x)) := by
      rw [← hψsnd f]
      rfl
    exact hpt
  -- Two chart homs with the same underlying algebraic-space map are equal:
  -- the 2-cell lands in a discrete fibre, so it is forced.
  have hetaleExt : ∀ {A B : AlgebraicSpaceEtaleObject
      (ofAlgSpace X₀).toSchPseudofunctor} {a b : EtaleSiteHom A B},
      a.φ = b.φ → a = b := by
    intro A B a b hφ
    cases a with | mk φ₁ iso₁ =>
    cases b with | mk φ₂ iso₂ =>
    have hφ' : φ₁ = φ₂ := hφ
    subst hφ'
    congr 1
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext
    ext x
    exact Subsingleton.elim _ _
  -- The induced algebraic-space map between chosen pullback charts.
  let φP : ∀ {W W' : Charts X} (f : W ⟶ W'), (U W).object.V ⟶ (U W').object.V :=
    fun {W W'} f => ObjectProperty.homMk (ψ f)
  have hφPhom : ∀ {W W' : Charts X} (f : W ⟶ W'), (φP f).hom = ψ f :=
    fun f => rfl
  let P : Charts X ⥤ Charts X₀ :=
    { obj := U
      map := fun {W W'} f => InducedCategory.homMk ⟨φP f, hiso f⟩
      map_id := by
        intro W
        apply InducedCategory.hom_ext
        apply hetaleExt
        show φP (𝟙 W) = 𝟙 (U W).object.V
        apply ObjectProperty.hom_ext
        simp only [hφPhom, ObjectProperty.FullSubcategory.id_hom]
        apply (hpull W).hom_ext
        · have hidφ : (𝟙 W : W ⟶ W).hom.φ.hom = 𝟙 W.object.V.obj := rfl
          rw [hψfst (𝟙 W), hidφ]
          simp
        · rw [hψsnd (𝟙 W)]
          simp
      map_comp := by
        intro W W' W'' f g
        apply InducedCategory.hom_ext
        apply hetaleExt
        show φP (f ≫ g) = φP f ≫ φP g
        apply ObjectProperty.hom_ext
        simp only [hφPhom, ObjectProperty.FullSubcategory.comp_hom]
        have hcompφ : ((f ≫ g).hom.φ).hom = f.hom.φ.hom ≫ g.hom.φ.hom := rfl
        apply (hpull W'').hom_ext
        · calc ψ (f ≫ g) ≫ (c W'').hom
              = (c W).hom ≫ f.hom.φ.hom ≫ g.hom.φ.hom := by
                rw [hψfst (f ≫ g), hcompφ]
            _ = ((c W).hom ≫ f.hom.φ.hom) ≫ g.hom.φ.hom :=
                (Category.assoc _ _ _).symm
            _ = (ψ f ≫ (c W').hom) ≫ g.hom.φ.hom := by rw [hψfst f]
            _ = ψ f ≫ (c W').hom ≫ g.hom.φ.hom := Category.assoc _ _ _
            _ = ψ f ≫ (ψ g ≫ (c W'').hom) := by rw [hψfst g]
            _ = (ψ f ≫ ψ g) ≫ (c W'').hom := (Category.assoc _ _ _).symm
        · calc ψ (f ≫ g) ≫ homOfStrongTrans (U W'').object.v
              = homOfStrongTrans (U W).object.v := hψsnd _
            _ = ψ f ≫ homOfStrongTrans (U W').object.v := (hψsnd f).symm
            _ = ψ f ≫ (ψ g ≫ homOfStrongTrans (U W'').object.v) := by
                rw [hψsnd g]
            _ = (ψ f ≫ ψ g) ≫ homOfStrongTrans (U W'').object.v :=
                (Category.assoc _ _ _).symm }
  intro underlying
  let cNat : P ⋙ underlying X₀ ⟶ underlying X :=
    { app := fun W => c W
      naturality := by
        intro W W' f
        show φP f ≫ c W' = c W ≫ f.hom.φ
        apply ObjectProperty.hom_ext
        simp only [ObjectProperty.FullSubcategory.comp_hom, hφPhom]
        exact hψfst f }
  exact ⟨P, cNat, fun W => ⟨hpull W, hhc W⟩⟩

open Stacks.AlgebraicGeometry in
open scoped Bicategory Pseudofunctor.StrongTrans in
/-- The general topological invariance of the etale site for algebraic spaces (Stacks 05ZG):
a universal homeomorphism of algebraic spaces (integral, universally injective, surjective on
every scheme base change) gives equivalent categories of scheme-chart etale objects, with natural
structure maps and Cartesian comparison squares. -/
@[blueprint "stacks_05ZG_general"]
theorem exists_stacks_05ZG_general
    {X₀ X : AlgSpace.{u}} (j : X₀ ⟶ X)
    (hj : MorphismProperty.presheaf
      @TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism j.hom) :
    let underlying (Z : AlgSpace.{u}) : Charts Z ⥤ AlgSpace.{u} :=
      { obj := fun A => A.object.V
        map := fun i => i.hom.φ
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    ∃ (e : Charts X₀ ≌ Charts X)
      (v : underlying X₀ ⟶ (Functor.const _).obj X₀)
      (v' : underlying X ⟶ (Functor.const _).obj X)
      (c : underlying X₀ ⟶ e.functor ⋙ underlying X),
      (∀ U, (v.app U).hom = homOfStrongTrans U.object.v) ∧
      (∀ W, (v'.app W).hom = homOfStrongTrans W.object.v) ∧
      ∀ U, IsPullback (c.app U) (v.app U) (v'.app (e.functor.obj U)) j := by
  obtain ⟨P, cP, hP⟩ := stacks05ZG_chartPullbackFunctor j hj
  -- A chart morphism preserves the structure maps, as presheaf maps.
  have hf : ∀ {Z : AlgSpace.{u}} {W W' : Charts Z} (f : W ⟶ W'),
      homOfStrongTrans W.object.v =
        f.hom.φ.hom ≫ homOfStrongTrans W'.object.v := by
    intro Z W W' f
    have h1 := homOfStrongTrans_functorial.2.2 f.hom.iso
    have h2 := homOfStrongTrans_functorial.2.1
      (Pseudofunctor.ofPresheafMap f.hom.φ.hom) W'.object.v
    have h3 : homOfStrongTrans (Pseudofunctor.ofPresheafMap f.hom.φ.hom) =
        f.hom.φ.hom := by
      ext s x
      rfl
    exact h1.trans (h2.trans (congrArg (· ≫ homOfStrongTrans W'.object.v) h3))
  -- Two chart homs with the same underlying algebraic-space map are equal.
  have hetaleExt : ∀ {Z : AlgSpace.{u}}
      {A B : AlgebraicSpaceEtaleObject (ofAlgSpace Z).toSchPseudofunctor}
      {a b : EtaleSiteHom A B}, a.φ = b.φ → a = b := by
    intro Z A B a b hφ
    cases a with | mk φ₁ iso₁ =>
    cases b with | mk φ₂ iso₂ =>
    have hφ' : φ₁ = φ₂ := hφ
    subst hφ'
    congr 1
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext
    ext x
    exact Subsingleton.elim _ _
  -- Structure maps to the terminal scheme: unique.
  let hterm : IsTerminal (yoneda.obj (⊤_ Scheme.{u})) :=
    terminalIsTerminal.isTerminalObj yoneda _
  let qOf : ∀ (F : SchemePresheaf.{u}), F ⟶ yoneda.obj (⊤_ Scheme.{u}) :=
    fun F => hterm.from F
  have hqUnique : ∀ (F : SchemePresheaf.{u})
      (q : F ⟶ yoneda.obj (⊤_ Scheme.{u})), q = qOf F :=
    fun F q => hterm.hom_ext q _
  obtain ⟨U0at, a0at, ha0at⟩ := X₀.property.exists_etaleAtlas
  obtain ⟨Uat, aat, haat⟩ := X.property.exists_etaleAtlas
  let π₀ : EtalePresentation X₀.obj := ⟨U0at, a0at, ha0at⟩
  let π : EtalePresentation X.obj := ⟨Uat, aat, haat⟩
  let fric : ∀ (B : BigFppfSite.{u}) (hB : B.Contains (⊤_ Scheme.{u})),
      (StacksBridge.spaceRestriction B (⊤_ Scheme.{u}) hB X₀.obj (qOf X₀.obj)).toFunctor ⟶
      (StacksBridge.spaceRestriction B (⊤_ Scheme.{u}) hB X.obj (qOf X.obj)).toFunctor :=
    fun B hB => StacksBridge.spaceRestrictionMap j.hom (hqUnique _ _)
  let algB : ∀ (Z : AlgSpace.{u}) (B : BigFppfSite.{u})
      (hB : B.Contains (⊤_ Scheme.{u})) (πZ : EtalePresentation Z.obj),
      B.Contains πZ.U → AlgebraicSpaces B (⊤_ Scheme.{u}) hB :=
    fun Z B hB πZ hπZ =>
      ⟨(StacksBridge.spaceRestriction B (⊤_ Scheme.{u}) hB Z.obj (qOf Z.obj)).toFunctor,
        StacksBridge.isAlgebraicSpace_spaceRestriction B (⊤_ Scheme.{u}) hB Z.obj Z.property
          (qOf Z.obj) πZ hπZ⟩
  let fB : ∀ (B : BigFppfSite.{u}) (hB : B.Contains (⊤_ Scheme.{u}))
      (hπ0 : B.Contains π₀.U) (hπ : B.Contains π.U),
      algB X₀ B hB π₀ hπ0 ⟶ algB X B hB π hπ :=
    fun B hB _hπ0 _hπ => ObjectProperty.homMk (fric B hB)
  have hSize : ∀ (B : BigFppfSite.{u}) (_ : B.Contains π₀.U)
      {T S' : Scheme.{u}} (_ : B.Contains T) (sndB : S' ⟶ T)
      {fstB : yoneda.obj S' ⟶ X₀.obj} {g : yoneda.obj T ⟶ X.obj},
      IsPullback fstB (yoneda.map sndB) j.hom g → B.Contains S' := by
    intro B hπ0 T S' hT sndB fstB g hpbB
    -- `S'` lies in `B`: pull it back along the atlas of `X₀` (which lies in `B`),
    -- bound the result by a mono into a scheme pullback in `B`, then descend
    -- the size bound along the flat surjective atlas pullback map.
    let rep0 := ha0at.relativelyRepresentable
    let T0 := rep0.pullback fstB
    let fstT0 := rep0.fst' fstB
    let sndT0 := rep0.snd fstB
    have hpbT0 : IsPullback (yoneda.map fstT0) (yoneda.map sndT0) a0at fstB := by
      rw [show yoneda.map fstT0 = rep0.fst fstB from rep0.map_fst' fstB]
      exact rep0.isPullback fstB
    have : Etale sndT0 := ha0at.etale_snd fstB
    have : Surjective sndT0 := ha0at.surjective_snd fstB
    have hmonoT0 : Mono (pullback.lift fstT0 (sndT0 ≫ sndB)
        (terminal.hom_ext _ _)) := ⟨fun {T} k k' hk => by
      have hfst : k ≫ fstT0 = k' ≫ fstT0 := by
        have h1 := congrArg (fun φ : T ⟶ _ => φ ≫
          pullback.fst (terminal.from U0at) (terminal.from _)) hk
        simpa using h1
      have hsnd : k ≫ sndT0 ≫ sndB = k' ≫ sndT0 ≫ sndB := by
        have h2 := congrArg (fun φ : T ⟶ _ => φ ≫
          pullback.snd (terminal.from U0at) (terminal.from _)) hk
        simpa using h2
      have hsnd' : k ≫ sndT0 = k' ≫ sndT0 := by
        apply yoneda.map_injective
        apply hpbB.hom_ext
        · rw [yoneda.map_comp, yoneda.map_comp, Category.assoc, Category.assoc,
            ← hpbT0.w, ← Category.assoc, ← Category.assoc,
            ← yoneda.map_comp, ← yoneda.map_comp, hfst]
        · simp only [← yoneda.map_comp, Category.assoc, hsnd]
      apply yoneda.map_injective
      apply hpbT0.hom_ext
      · rw [← yoneda.map_comp, ← yoneda.map_comp, hfst]
      · rw [← yoneda.map_comp, ← yoneda.map_comp, hsnd']⟩
    have hT0 : B.Contains T0 :=
      @BigFppfSite.contains_of_mono B T0 _
        (pullback.lift fstT0 (sndT0 ≫ sndB) (terminal.hom_ext _ _)) hmonoT0
        (Scheme.size_pullback_lt _ _ hπ0 hT)
    exact
      Scheme.size_lt_of_flat_of_surjective_of_isStrongPrelimit
        B.cutoff_isStrongPrelimit sndT0 hT0
  -- Each represented base change of the restricted map is a universal homeomorphism.
  have hRep : ∀ (B : BigFppfSite.{u}) (hB : B.Contains (⊤_ Scheme.{u}))
      (hπ0 : B.Contains π₀.U) (hπ : B.Contains π.U),
      (MorphismProperty.inverseImage
        (@Stacks.AlgebraicGeometry.UniversalHomeomorphism.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB)).presheaf
          (fB B hB hπ0 hπ).hom := by
    intro B hB hπ0 hπ
    let : (MorphismProperty.inverseImage
        (@Stacks.AlgebraicGeometry.UniversalHomeomorphism.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB)).RespectsIso :=
      MorphismProperty.RespectsIso.inverseImage _ _
    refine MorphismProperty.relative.of_exists (fun Z g => ?_)
    let x : (StacksBridge.spaceRestriction B (⊤_ Scheme.{u}) hB X.obj (qOf X.obj)).toFunctor.obj
        (Opposite.op Z) := yonedaEquiv g
    let gall : yoneda.obj ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).obj Z) ⟶ X.obj :=
      yonedaEquiv.symm x.1
    let S' := hj.rep.pullback gall
    let sndB := hj.rep.snd gall
    let fstB := hj.rep.fst gall
    have hpbB : IsPullback fstB (yoneda.map sndB) j.hom gall :=
      hj.rep.isPullback gall
    have hsndUI : TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism sndB :=
      hj.property_snd gall
    have := hsndUI
    have hW : B.Contains S' := hSize B hπ0 Z.left.property sndB hpbB
    let WB : BigFppfOver B (⊤_ Scheme.{u}) hB :=
      siteObject B (⊤_ Scheme.{u}) hB hW (terminal.from S')
    let p : WB ⟶ Z := Over.homMk (ObjectProperty.homMk sndB) (by
      apply B.inclusion.map_injective
      exact terminal.hom_ext _ _)
    let x0sec : X₀.obj.obj (Opposite.op S') := yonedaEquiv fstB
    let qsec : (StacksBridge.spaceRestriction B (⊤_ Scheme.{u}) hB X₀.obj
        (qOf X₀.obj)).toFunctor.obj (Opposite.op WB) := ⟨x0sec, by
        rw [StacksBridge.mem_spaceRestriction_iff]
        exact terminal.hom_ext _ _⟩
    let q : yoneda.obj WB ⟶
        (StacksBridge.spaceRestriction B (⊤_ Scheme.{u}) hB X₀.obj (qOf X₀.obj)).toFunctor :=
      yonedaEquiv.symm qsec
    have hqval : ∀ (Y : (BigFppfOver B (⊤_ Scheme.{u}) hB)ᵒᵖ)
        (α : (yoneda.obj WB).obj Y),
        (q.app Y α).1 = X₀.obj.map
          ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).map α).op (yonedaEquiv fstB) :=
      fun Y α => rfl
    have hgval : ∀ (Y : (BigFppfOver B (⊤_ Scheme.{u}) hB)ᵒᵖ)
        (v : (yoneda.obj Z).obj Y),
        (g.app Y v).1 = X.obj.map
          ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).map v).op x.1 := by
      intro Y v
      have hg : g = yonedaEquiv.symm x := (Equiv.symm_apply_apply yonedaEquiv g).symm
      rw [hg]
      rfl
    have hfricval : ∀ (Y : (BigFppfOver B (⊤_ Scheme.{u}) hB)ᵒᵖ)
        (u : (StacksBridge.spaceRestriction B (⊤_ Scheme.{u}) hB X₀.obj
          (qOf X₀.obj)).toFunctor.obj Y),
        (((fric B hB).app Y) u).1 = j.hom.app _ u.1 :=
      fun Y u => StacksBridge.spaceRestrictionMap_app _ _ _ _
    refine ⟨WB, q, p, ?_, ?_⟩
    · -- pullback in B-presheaves, checked pointwise
      apply IsPullback.of_forall_isPullback_app
      intro Y
      refine (Types.isPullback_iff _ _ _ _).mpr ⟨?_, ?_, ?_⟩
      · ext α
        have hα : (BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).map (α ≫ p) =
            (BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).map α ≫ sndB := rfl
        have hw : j.hom.app _ (yonedaEquiv fstB) =
            X.obj.map sndB.op x.1 := by
          rw [← yonedaEquiv_comp, hpbB.w, ← yonedaEquiv_naturality]
          congr 1
          exact Equiv.apply_symm_apply _ _
        apply Subtype.ext
        show (((fric B hB).app Y) (q.app Y α)).1 =
          (g.app Y (α ≫ p)).1
        rw [hfricval, hqval, hgval, hα]
        calc j.hom.app _ (X₀.obj.map
              ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).map α).op
              (yonedaEquiv fstB))
            = X.obj.map ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).map α).op
              (j.hom.app _ (yonedaEquiv fstB)) :=
              NatTrans.naturality_apply _ _ _
          _ = X.obj.map ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).map α).op
              (X.obj.map sndB.op x.1) := congrArg _ hw
          _ = X.obj.map
              (((BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).map α) ≫ sndB).op x.1 := by
              rw [op_comp, Functor.map_comp, types_comp_apply]
      · intro α₁ α₂ ⟨h1, h2⟩
        have h1' : X₀.obj.map
            ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).map α₁).op (yonedaEquiv fstB) =
            X₀.obj.map
            ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).map α₂).op (yonedaEquiv fstB) := by
          rw [← hqval Y α₁, ← hqval Y α₂]
          exact congrArg Subtype.val h1
        have h2' : (BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).map α₁ ≫ sndB =
            (BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).map α₂ ≫ sndB := by
          have := congrArg (BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).map h2
          simpa [p] using this
        have hα : (BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).map α₁ =
            (BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).map α₂ := by
          apply yoneda.map_injective
          apply hpbB.hom_ext
          · apply yonedaEquiv.injective
            rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map,
              yonedaEquiv_yoneda_map, ← map_yonedaEquiv, ← map_yonedaEquiv]
            exact h1'
          · rw [← yoneda.map_comp, ← yoneda.map_comp, h2']
        apply Over.OverMorphism.ext
        apply B.inclusion.map_injective
        exact hα
      · intro u v huv
        have huv' : j.hom.app _ u.1 =
            X.obj.map ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).map v).op x.1 := by
          rw [← hfricval Y u, ← hgval Y v]
          exact congrArg Subtype.val huv
        obtain ⟨w, hw1, hw2⟩ := Types.exists_of_isPullback
          (hpbB.app (Opposite.op ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).obj Y.unop)))
          u.1 ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).map v) huv'
        let w' : B.inclusion.obj Y.unop.left ⟶ B.inclusion.obj WB.left := w
        let α : Y.unop ⟶ WB := Over.homMk (B.inclusion.preimage w') (by
          apply B.inclusion.map_injective
          exact terminal.hom_ext _ _)
        have hαmap : (BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).map α = w' :=
          B.inclusion.map_preimage w'
        have hw1' : X₀.obj.map w'.op (yonedaEquiv fstB) = u.1 := by
          rw [map_yonedaEquiv]
          exact hw1
        refine ⟨α, ?_, ?_⟩
        · apply Subtype.ext
          show (q.app Y α).1 = u.1
          rw [hqval, hαmap]
          exact hw1'
        · apply Over.OverMorphism.ext
          apply B.inclusion.map_injective
          show (BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).map (α ≫ p) =
            (BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).map v
          rw [Functor.map_comp, hαmap]
          show w' ≫ sndB = (BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB).map v
          exact hw2
    · exact (Stacks.AlgebraicGeometry.universalHomeomorphism_iff_integral_universallyInjective_surjective sndB).2
        ((TauCeti.AlgebraicGeometry.isUniversalHomeomorphism_iff_isIntegralHom_universallyInjective_surjective sndB).1 hsndUI)
  have hProps : ∀ (B : BigFppfSite.{u}) (hB : B.Contains (⊤_ Scheme.{u}))
      (hπ0 : B.Contains π₀.U) (hπ : B.Contains π.U),
      Space.IsIntegralHom B (⊤_ Scheme.{u}) hB (fB B hB hπ0 hπ).hom ∧
      Space.UniversallyInjective B (⊤_ Scheme.{u}) hB (fB B hB hπ0 hπ).hom ∧
      Space.IsSurjective B (⊤_ Scheme.{u}) hB (fB B hB hπ0 hπ).hom := by
    intro B hB hπ0 hπ
    let F := BigFppfOver.toScheme B (⊤_ Scheme.{u}) hB
    have hU := hRep B hB hπ0 hπ
    have hI : (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsIntegralHom.{u} : MorphismProperty Scheme.{u}) F).presheaf
        (fB B hB hπ0 hπ).hom := by
      refine MorphismProperty.relative_monotone (F := yoneda) ?_ _ hU
      intro A C f hf
      exact ((Stacks.AlgebraicGeometry.universalHomeomorphism_iff_integral_universallyInjective_surjective (F.map f)).1 hf).1
    have hUH : Space.UniversalHomeomorphism B (⊤_ Scheme.{u}) hB
        (fB B hB hπ0 hπ).hom :=
      Space.universalHomeomorphism_of_presheaf_universalHomeomorphism B _ hB
        (algB X₀ B hB π₀ hπ0).property (algB X B hB π hπ).property hU.rep hU
    have hIS := (Space.universalHomeomorphism_iff_isSurjective_and_universallyInjective_and_universallyOpen
      B _ hB (algB X B hB π hπ).property (fB B hB hπ0 hπ).hom).1 hUH
    exact ⟨Space.isIntegralHom_of_presheaf_isIntegralHom _ hI, hIS.2.1, hIS.1⟩
  let iChart {Z : AlgSpace.{u}} (A : Charts Z) : yoneda.obj A.U ≅ A.object.V.obj :=
    AlgSpace.toPresheaf.mapIso A.chart.symm
  let v {Z : AlgSpace.{u}} (A : Charts Z) : A.object.V.obj ⟶ Z.obj :=
    homOfStrongTrans A.object.v
  -- Test the chart against an arbitrary scheme. The two models for its fibre
  -- agree over the test scheme by the pullback universal property.
  have hEt : ∀ {Z : AlgSpace.{u}} (A : Charts Z),
      MorphismProperty.presheaf @Etale ((iChart A).hom ≫ v A) := by
    intro Z A
    let a := (iChart A).hom ≫ v A
    let r := Z.property.representableDiagonal.relativelyRepresentable a
    refine MorphismProperty.relative_of_snd r fun T t => ?_
    obtain ⟨R, hR⟩ := A.object.isEtale.2.2 T (ofPresheafHom t)
    obtain ⟨b, hb⟩ := R.exists_isPullback
    have hb' : IsPullback b R.toBase (v A) t := hb
    have hp : IsPullback (r.fst t ≫ (iChart A).hom) (yoneda.map (r.snd t)) (v A) t := by
      apply (r.isPullback t).of_iso (Iso.refl _) (iChart A) (Iso.refl _) (Iso.refl _)
      · simp
      · simp
      · simp [a]
      · simp
    let e := hp.isoIsPullback _ _ hb'
    have he : e.hom ≫ R.toBase = yoneda.map (r.snd t) := hp.isoIsPullback_hom_snd _ _ hb'
    apply (holdsViaSome_etale_iff_scheme_etale_component _).mp
    rw [← he]
    exact (holdsViaSome_comp_iso_iff_aux e _).mpr hR
  have hSmall : ∀ (B : BigFppfSite.{u}) (_ : B.Contains π₀.U)
      (W : Charts X), B.Contains W.U → B.Contains (P.obj W).U := by
    intro B hπ0 W hW
    let U := P.obj W
    let k := (iChart U).hom ≫ (cP.app W).hom ≫ (iChart W).inv
    apply hSize B hπ0 hW (yoneda.preimage k) (fstB := (iChart U).hom ≫ v U)
      (g := (iChart W).hom ≫ v W)
    rw [yoneda.map_preimage]
    apply (hP W).1.flip.of_iso (iChart U).symm (Iso.refl _) (iChart W).symm (Iso.refl _)
    · simp [U, v]
    · simp [k, U]
    · simp
    · simp [v]
  have hMk : ∀ {Z : AlgSpace.{u}} {A D : Charts Z}
      (k : A.object.V.obj ⟶ D.object.V.obj), k ≫ v D = v A →
        ∃ f : A ⟶ D, f.hom.φ.hom = k := by
    intro Z A D k hk
    refine ⟨InducedCategory.homMk ⟨ObjectProperty.homMk k, eqToIso ?_⟩, rfl⟩
    apply strongTrans_eq_of_pt
    intro T x
    have hpt : (v A).app (Opposite.op T)
        (Pseudofunctor.ofPresheaf.objEquiv (Opposite.op T) x) =
        (k ≫ v D).app (Opposite.op T)
        (Pseudofunctor.ofPresheaf.objEquiv (Opposite.op T) x) := by rw [hk]
    exact hpt
  -- Work inside any one site containing the two atlases. In particular, we
  -- need no single bound on the sizes of all the charts.
  have hSite : ∀ (B : BigFppfSite.{u}) (_ : B.Contains (⊤_ Scheme.{u}))
      (_ : B.Contains π₀.U) (_ : B.Contains π.U),
      (∀ (A D : Charts X), B.Contains A.U → B.Contains D.U →
        ∀ k : P.obj A ⟶ P.obj D, ∃! f : A ⟶ D, P.map f = k) ∧
      (∀ U : Charts X₀, B.Contains U.U → P.essImage U) := by
    intro B hB hπ0 hπ
    let S := ⊤_ Scheme.{u}
    let Q := BigFppfOver.toScheme B S hB
    let Y := algB X B hB π hπ
    let Y₀ := algB X₀ B hB π₀ hπ0
    let jB : Y₀ ⟶ Y := fB B hB hπ0 hπ
    obtain ⟨hInt, hInj, hSurj⟩ := hProps B hB hπ0 hπ
    let R : SchemePresheaf.{u} ⥤ ((BigFppfOver B S hB)ᵒᵖ ⥤ Type u) :=
      { obj := fun F => (StacksBridge.spaceRestriction B S hB F (qOf F)).toFunctor
        map := fun f => StacksBridge.spaceRestrictionMap f (hqUnique _ _)
        map_id := fun _ => StacksBridge.spaceRestrictionMap_id _
        map_comp := fun f g => (StacksBridge.spaceRestrictionMap_comp f g _ _ _).symm }
    let ι (F : SchemePresheaf.{u}) : R.obj F ⟶ Q.op ⋙ F :=
      (StacksBridge.spaceRestriction B S hB F (qOf F)).ι
    have hi : ∀ F, IsIso (ι F) := by
      intro F
      apply (NatTrans.isIso_iff_isIso_app _).mpr
      intro T
      apply (CategoryTheory.isIso_iff_bijective _).mpr
      refine ⟨fun _ _ h => Subtype.ext h, fun x => ⟨⟨x, ?_⟩, rfl⟩⟩
      rw [StacksBridge.mem_spaceRestriction_iff]
      exact terminal.hom_ext _ _
    have hiNat : ∀ {F G : SchemePresheaf.{u}} (f : F ⟶ G),
        R.map f ≫ ι G = ι F ≫ Functor.whiskerLeft Q.op f :=
      fun f => StacksBridge.spaceRestrictionMap_comp_ι f _
    have hRP : ∀ W : Charts X, IsPullback (R.map (cP.app W).hom)
        (R.map (v (P.obj W))) (R.map (v W)) jB.hom := by
      intro W
      have hp : IsPullback (Functor.whiskerLeft Q.op (cP.app W).hom)
          (Functor.whiskerLeft Q.op (v (P.obj W))) (Functor.whiskerLeft Q.op (v W))
          (Functor.whiskerLeft Q.op j.hom) :=
        IsPullback.of_forall_isPullback_app fun T => (hP W).1.app (Q.op.obj T)
      have hn {F G : SchemePresheaf.{u}} (f : F ⟶ G) :
          Functor.whiskerLeft Q.op f ≫ inv (ι G) = inv (ι F) ≫ R.map f := by
        apply (cancel_epi (ι F)).mp
        rw [← Category.assoc, ← hiNat, Category.assoc, IsIso.hom_inv_id,
          Category.comp_id, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
      exact hp.of_iso (asIso (ι _)).symm (asIso (ι _)).symm
        (asIso (ι _)).symm (asIso (ι _)).symm (hn _) (hn _) (hn _) (hn j.hom)
    -- Restriction of Yoneda on the terminal slice, evaluated on an
    -- arbitrary map from the scheme in question.
    have hYon : ∀ (V : BigFppfOver B S hB) (F : SchemePresheaf.{u}),
        ∃ e : yoneda.obj V ≅ R.obj (yoneda.obj (Q.obj V)),
          ∀ a : yoneda.obj (Q.obj V) ⟶ F,
            (yonedaEquiv (e.hom ≫ R.map a)).1 = yonedaEquiv a := by
      intro V F
      have hY : IsIso (yonedaMap Q V) := by
        apply (NatTrans.isIso_iff_isIso_app _).mpr
        intro T
        apply (CategoryTheory.isIso_iff_bijective _).mpr
        exact (BigFppfOver.fullyFaithfulToScheme B S hB terminalIsTerminal).map_bijective T.unop V
      let e : yoneda.obj V ≅ R.obj (yoneda.obj (Q.obj V)) :=
        asIso (yonedaMap Q V) ≪≫ (asIso (ι _)).symm
      refine ⟨e, fun a => ?_⟩
      have he : (e.hom ≫ R.map a) ≫ ι F = yonedaMap Q V ≫ Functor.whiskerLeft Q.op a := by
        rw [Category.assoc, hiNat, ← Category.assoc]
        simp [e]
      have h := congrArg (fun g : yoneda.obj V ⟶ Q.op ⋙ F => g.app (Opposite.op V) (𝟙 V)) he
      change _ = a.app _ (Q.map (𝟙 V)) at h
      rw [Q.map_id] at h
      exact h
    let EtB := MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) Q
    have hTo : ∀ {Z : AlgSpace.{u}} (A : Charts Z), B.Contains A.U →
        ∃ (D : Space.SmallEtale B S hB (R.obj Z.obj))
          (e : yoneda.obj D.obj.left ≅ R.obj A.object.V.obj),
          e.hom ≫ R.map (v A) = D.obj.hom := by
      intro Z A hA
      let V := siteObject B S hB hA (terminal.from A.U)
      obtain ⟨e, he⟩ := hYon V Z.obj
      let i := e ≪≫ R.mapIso (iChart A)
      let a := i.hom ≫ R.map (v A)
      have ha : (yonedaEquiv a).1 = yonedaEquiv ((iChart A).hom ≫ v A) := by
        dsimp only [a, i, Iso.trans_hom, Functor.mapIso_hom]
        rw [Category.assoc, ← R.map_comp]
        exact he _
      have het : EtB.presheaf a := by
        have : EtB.RespectsIso := MorphismProperty.RespectsIso.inverseImage _ _
        refine MorphismProperty.relative.of_exists (fun T g => ?_)
        let t : yoneda.obj (Q.obj T) ⟶ Z.obj := yonedaEquiv.symm (yonedaEquiv g).1
        let r := (hEt A).rep
        have hp : IsPullback (yoneda.map (r.fst' t)) (yoneda.map (r.snd t))
            (yonedaEquiv.symm (yonedaEquiv a).1) (yonedaEquiv.symm (yonedaEquiv g).1) := by
          rw [ha, Equiv.symm_apply_apply]
          exact r.isPullback' t
        obtain ⟨-, W, fst, snd, -, -, -, hprop, hpb⟩ :=
          StacksBridge.restrict_isPullback (yonedaEquiv a) (yonedaEquiv g) _ _ hp
        exact ⟨W, yoneda.map fst, snd, by simpa only [Equiv.symm_apply_apply] using hpb,
          hprop @Etale ((hEt A).property_snd t)⟩
      exact ⟨⟨CostructuredArrow.mk a, het⟩, i, rfl⟩
    have hFrom : ∀ D : Space.SmallEtale B S hB Y.obj,
        ∃ (A : Charts X) (_ : B.Contains A.U)
          (e : yoneda.obj D.obj.left ≅ R.obj A.object.V.obj),
          e.hom ≫ R.map (v A) = D.obj.hom := by
      intro D
      let φ : yoneda.obj D.obj.left ⟶ Q.op ⋙ X.obj := D.obj.hom ≫ ι X.obj
      have hφ : EtB.presheaf φ :=
        (MorphismProperty.cancel_right_of_respectsIso EtB.presheaf D.obj.hom (ι X.obj)).mpr D.property
      let a : yoneda.obj (Q.obj D.obj.left) ⟶ X.obj :=
        (yonedaEquiv (F := X.obj)).symm (yonedaEquiv (F := Q.op ⋙ X.obj) φ)
      have ha : MorphismProperty.presheaf @Etale a :=
        presheaf_etale_of_bigFppfOver_etale X.obj
          (representableDiagonal_iff_diag.mp X.property.representableDiagonal)
          π.U π.a π.isEtaleAtlas.etale π.isEtaleAtlas.surjective B hB hπ D.obj.left φ hφ
      let A : Charts X := ⟨⟨AlgSpace.ofScheme.obj (Q.obj D.obj.left), ofPresheafHom a,
        isRepresentableEtale_of_presheaf (W := X) a ha⟩, Q.obj D.obj.left, Iso.refl _⟩
      obtain ⟨e, he⟩ := hYon D.obj.left X.obj
      refine ⟨A, D.obj.left.left.property, e, ?_⟩
      apply yonedaEquiv.injective
      apply Subtype.ext
      have hv : v A = a := by ext T x; rfl
      rw [hv]
      exact (he a).trans ((yonedaEquiv (F := X.obj) (X := Q.obj D.obj.left)).apply_symm_apply
        (yonedaEquiv (F := Q.op ⋙ X.obj) φ))
    have hBij : ∀ {Z : AlgSpace.{u}} (A : Charts Z), B.Contains A.U →
        ∀ (G : AlgSpace.{u}) (g : R.obj A.object.V.obj ⟶ R.obj G.obj),
          ∃! f : A.object.V.obj ⟶ G.obj, R.map f = g := by
      intro Z A hA G g
      let p : EtalePresentation A.object.V.obj :=
        ⟨A.U, (iChart A).hom, EtaleAtlas.of_isIso _⟩
      obtain ⟨f, ⟨-, hf'⟩, hu⟩ := StacksBridge.existsUnique_hom_of_spaceRestriction B S hB
        A.object.V.property.isSheaf G.property.isSheaf (qOf _) (qOf _) p hA g
      refine ⟨f, ?_, fun k hk => hu k ⟨hqUnique _ _, ?_⟩⟩
      · ext T x
        apply Subtype.ext
        exact (StacksBridge.spaceRestrictionMap_app f (hqUnique _ _) T x).trans (hf' T x).symm
      · intro T x
        rw [← hk]
        exact StacksBridge.spaceRestrictionMap_app k _ T x
    have hFaith : ∀ {Z : AlgSpace.{u}} {A : Charts Z}, B.Contains A.U →
        ∀ {G : AlgSpace.{u}} {f g : A.object.V.obj ⟶ G.obj}, R.map f = R.map g → f = g :=
      fun {_ A} hA {G f g} h => (hBij A hA G (R.map g)).unique h rfl
    have hExt : ∀ {Z : AlgSpace.{u}} {A D : Charts Z}, B.Contains A.U →
        ∀ {f g : A ⟶ D}, R.map f.hom.φ.hom = R.map g.hom.φ.hom → f = g := by
      intro Z A D hA f g h
      apply InducedCategory.hom_ext
      apply hetaleExt
      apply ObjectProperty.hom_ext
      exact hFaith (A := A) hA (G := D.object.V) h
    have hLift : ∀ {Z : AlgSpace.{u}} {A D : Charts Z}, B.Contains A.U →
        ∀ k : R.obj A.object.V.obj ⟶ R.obj D.object.V.obj,
          k ≫ R.map (v D) = R.map (v A) → ∃ f : A ⟶ D, R.map f.hom.φ.hom = k := by
      intro Z A D hA k hk
      obtain ⟨g, hg, -⟩ := hBij A hA D.object.V k
      have hg' : g ≫ v D = v A := by
        apply hFaith (A := A) hA (G := Z)
        rw [R.map_comp, hg, hk]
      obtain ⟨f, hf'⟩ := hMk (A := A) (D := D) g hg'
      exact ⟨f, by rw [hf', hg]⟩
    let K := Space.spacesBaseChange B S hB jB
    let C := Space.comparisonFunctor B S hB Y
    let C₀ := Space.comparisonFunctor B S hB Y₀
    have hK : K.functor.IsEquivalence :=
      Space.isEquivalence_spacesBaseChange_of_isIntegralHom B S hB jB hInt hInj hSurj
    -- Compare any two choices of pullback by their two projections.
    have hCompare : ∀ (A : Charts X) (D : Space.SpacesEtale B S hB Y)
        (e : D.obj.left.obj ≅ R.obj A.object.V.obj),
        e.hom ≫ R.map (v A) = D.obj.hom.hom →
        ∃ i : (K.functor.obj D).obj.left.obj ≅ R.obj (P.obj A).object.V.obj,
          i.hom ≫ R.map (cP.app A).hom = (K.projection.app D).hom ≫ e.hom ∧
          i.hom ≫ R.map (v (P.obj A)) = (K.functor.obj D).obj.hom.hom := by
      intro A D e he
      have hp := AlgebraicSpaces.isPullback_hom B S hB (K.isPullback D)
      have hp' : IsPullback ((K.projection.app D).hom ≫ e.hom)
          (K.functor.obj D).obj.hom.hom (R.map (v A)) jB.hom := by
        apply hp.of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
        · simp
        · simp
        · simpa only [Iso.refl_hom, Category.comp_id] using he.symm
        · simp
      exact ⟨hp'.isoIsPullback _ _ (hRP A), hp'.isoIsPullback_hom_fst _ _ (hRP A),
        hp'.isoIsPullback_hom_snd _ _ (hRP A)⟩
    have hOver : ∀ {L : AlgebraicSpaces B S hB} {D E : Space.SpacesEtale B S hB L}
        (t : D ⟶ E), t.hom.left.hom ≫ E.obj.hom.hom = D.obj.hom.hom :=
      fun t => congrArg (fun z => z.hom) (Over.w t.hom)
    have hArrow : ∀ {L : AlgebraicSpaces B S hB} {D E : Space.SpacesEtale B S hB L}
        (t : D.obj.left.obj ⟶ E.obj.left.obj), t ≫ E.obj.hom.hom = D.obj.hom.hom →
          ∃ f : D ⟶ E, f.hom.left.hom = t := by
      intro L D E t ht
      exact ⟨ObjectProperty.homMk (Over.homMk
        (ObjectProperty.homMk t : D.obj.left ⟶ E.obj.left) (ObjectProperty.hom_ext _ ht)), rfl⟩
    constructor
    · intro A A' hA hA' k
      obtain ⟨V, e, he⟩ := hTo A hA
      obtain ⟨V', e', he'⟩ := hTo A' hA'
      let D := C.obj V
      let D' := C.obj V'
      change D.obj.left.obj ≅ R.obj A.object.V.obj at e
      change D'.obj.left.obj ≅ R.obj A'.object.V.obj at e'
      change e.hom ≫ R.map (v A) = D.obj.hom.hom at he
      change e'.hom ≫ R.map (v A') = D'.obj.hom.hom at he'
      obtain ⟨i, hi₁, hi₂⟩ := hCompare A D e he
      obtain ⟨i', hi₁', hi₂'⟩ := hCompare A' D' e' he'
      let t := i.hom ≫ R.map k.hom.φ.hom ≫ i'.inv
      have ht : t ≫ (K.functor.obj D').obj.hom.hom = (K.functor.obj D).obj.hom.hom := by
        dsimp only [t]
        rw [← hi₂', Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
          ← R.map_comp, ← hf k, hi₂]
      obtain ⟨b, hb⟩ := hArrow (D := K.functor.obj D) (E := K.functor.obj D') t ht
      obtain ⟨a, ha⟩ := K.functor.map_surjective b
      have ha' : (K.functor.map a).hom.left.hom = t := by rw [ha, hb]
      have nat : ∀ g : D ⟶ D', (K.functor.map g).hom.left.hom ≫ (K.projection.app D').hom =
          (K.projection.app D).hom ≫ g.hom.left.hom :=
        fun g => congrArg (fun z => z.hom) (K.projection.naturality g)
      have hc : ∀ (f : A ⟶ A') (g : D ⟶ D'),
          g.hom.left.hom ≫ e'.hom = e.hom ≫ R.map f.hom.φ.hom →
          (K.functor.map g).hom.left.hom ≫ i'.hom = i.hom ≫ R.map (P.map f).hom.φ.hom := by
        intro f g hg
        have hn : (P.map f).hom.φ.hom ≫ (cP.app A').hom = (cP.app A).hom ≫ f.hom.φ.hom :=
          congrArg (fun z => z.hom) (cP.naturality f)
        apply (hRP A').hom_ext
        · rw [Category.assoc, hi₁', ← Category.assoc, nat, Category.assoc, hg,
            Category.assoc, ← R.map_comp, hn, R.map_comp, ← Category.assoc i.hom, hi₁,
            Category.assoc]
        · rw [Category.assoc, hi₂', hOver, Category.assoc, ← R.map_comp, ← hf (P.map f), hi₂]
      let l := e.inv ≫ a.hom.left.hom ≫ e'.hom
      have hl : l ≫ R.map (v A') = R.map (v A) := by
        dsimp only [l]
        rw [Category.assoc, Category.assoc, he', hOver, ← he, Iso.inv_hom_id_assoc]
      obtain ⟨f, hfl⟩ := hLift (A := A) (D := A') hA l hl
      have hfg : a.hom.left.hom ≫ e'.hom = e.hom ≫ R.map f.hom.φ.hom := by
        rw [hfl]
        exact (e.hom_inv_id_assoc _).symm
      have hfk : P.map f = k := by
        apply hExt (hSmall B hπ0 A hA)
        apply (cancel_epi i.hom).mp
        rw [← hc f a hfg, ha']
        simp only [t, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      refine ⟨f, hfk, ?_⟩
      intro f' hf'
      let m := e.hom ≫ R.map f'.hom.φ.hom ≫ e'.inv
      have hm : m ≫ D'.obj.hom.hom = D.obj.hom.hom := by
        dsimp only [m]
        rw [← he', Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← R.map_comp,
          ← hf f', he]
      obtain ⟨a', ha''⟩ := hArrow (D := D) (E := D') m hm
      have hfg' : a'.hom.left.hom ≫ e'.hom = e.hom ≫ R.map f'.hom.φ.hom := by
        rw [ha'']
        simp only [m, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have haa : a' = a := by
        apply K.functor.map_injective
        apply ObjectProperty.hom_ext
        apply Over.OverMorphism.ext
        apply ObjectProperty.hom_ext
        apply (cancel_mono i'.hom).mp
        rw [hc f' a' hfg', hc f a hfg, hf', hfk]
      apply hExt hA
      apply (cancel_epi e.hom).mp
      rw [← hfg', ← hfg, haa]
    · intro U hU
      obtain ⟨V, e, he⟩ := hTo U hU
      let E := Space.smallEtalePullback B S hB jB hInt
      have hE : E.IsEquivalence :=
        Space.isEquivalence_smallEtalePullback B S hB jB hInt hInj hSurj
      obtain ⟨D, ⟨a⟩⟩ := Functor.EssSurj.mem_essImage E V
      obtain ⟨A, hA, i, hi'⟩ := hFrom D
      obtain ⟨p, -, hp⟩ := hCompare A (C.obj D) i hi'
      let t : K.functor.obj (C.obj D) ≅ C₀.obj V :=
        ((Space.smallEtalePullbackComparisonIso B S hB jB hInt).app D).symm ≪≫ C₀.mapIso a
      let d : (K.functor.obj (C.obj D)).obj.left.obj ≅ yoneda.obj V.obj.left :=
        ⟨t.hom.hom.left.hom, t.inv.hom.left.hom,
          congrArg (fun f => f.hom.left.hom) t.hom_inv_id,
          congrArg (fun f => f.hom.left.hom) t.inv_hom_id⟩
      let z : R.obj (P.obj A).object.V.obj ≅ R.obj U.object.V.obj := p.symm ≪≫ d ≪≫ e
      have hz : z.hom ≫ R.map (v U) = R.map (v (P.obj A)) := by
        have hd : d.hom ≫ V.obj.hom = (K.functor.obj (C.obj D)).obj.hom.hom := hOver t.hom
        change (p.inv ≫ d.hom ≫ e.hom) ≫ R.map (v U) = R.map (v (P.obj A))
        rw [Category.assoc, Category.assoc, he, hd, ← hp, Iso.inv_hom_id_assoc]
      have hz' : z.inv ≫ R.map (v (P.obj A)) = R.map (v U) := by
        rw [← hz, Iso.inv_hom_id_assoc]
      have hPA := hSmall B hπ0 A hA
      obtain ⟨f, hf'⟩ := hLift (A := P.obj A) (D := U) hPA z.hom hz
      obtain ⟨g, hg⟩ := hLift (A := U) (D := P.obj A) hU z.inv hz'
      refine ⟨A, ⟨⟨f, g, ?_, ?_⟩⟩⟩
      · apply hExt hPA
        change R.map (f.hom.φ.hom ≫ g.hom.φ.hom) = R.map (𝟙 _)
        rw [R.map_comp, hf', hg, Iso.hom_inv_id, R.map_id]
      · apply hExt hU
        change R.map (g.hom.φ.hom ≫ f.hom.φ.hom) = R.map (𝟙 _)
        rw [R.map_comp, hg, hf', Iso.inv_hom_id, R.map_id]
  have hSites : ∀ (T T' : Scheme.{u}), ∃ B : BigFppfSite.{u},
      B.Contains (⊤_ Scheme.{u}) ∧ B.Contains π₀.U ∧ B.Contains π.U ∧
        B.Contains T ∧ B.Contains T' := by
    intro T T'
    obtain ⟨B, h⟩ := BigFppfSite.exists_containing {⊤_ Scheme.{u}, π₀.U, π.U, T, T'}
    exact ⟨B, h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp)⟩
  have hFF : ∀ {A D : Charts X} (k : P.obj A ⟶ P.obj D), ∃! f : A ⟶ D, P.map f = k := by
    intro A D k
    obtain ⟨B, hB, h0, h, hA, hD⟩ := hSites A.U D.U
    exact (hSite B hB h0 h).1 A D hA hD k
  have hPequiv : P.IsEquivalence := by
    refine ⟨⟨fun {A D f g} e => (hFF (P.map g)).unique e rfl⟩,
      ⟨fun {_ _} k => (hFF k).exists⟩, ⟨?_⟩⟩
    intro U
    obtain ⟨B, hB, h0, h, hU, -⟩ := hSites U.U U.U
    exact (hSite B hB h0 h).2 U hU
  have := hPequiv
  let eP : Charts X ≌ Charts X₀ := P.asEquivalence
  let Q : Charts X₀ ⥤ Charts X := eP.inverse
  let underlying : ∀ Z : AlgSpace.{u}, Charts Z ⥤ AlgSpace.{u} := fun Z =>
    { obj := fun A => A.object.V
      map := fun i => i.hom.φ
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let vFor : ∀ Z : AlgSpace.{u}, underlying Z ⟶ (Functor.const _).obj Z := fun Z =>
    { app := fun A => ObjectProperty.homMk (homOfStrongTrans A.object.v)
      naturality := by
        intro A B i
        apply ObjectProperty.hom_ext
        show i.hom.φ.hom ≫ homOfStrongTrans B.object.v =
          homOfStrongTrans A.object.v
        exact (hf i).symm }
  let cFinal : underlying X₀ ⟶ Q ⋙ underlying X :=
    Functor.whiskerRight eP.counitIso.inv (underlying X₀) ≫
      Functor.whiskerLeft Q cP
  refine ⟨eP.symm, vFor X₀, vFor X, cFinal, fun U => rfl, fun W => rfl, fun U => ?_⟩
  -- app of cFinal
  have hcapp : cFinal.app U =
      (underlying X₀).map (eP.counitIso.inv.app U) ≫ cP.app (Q.obj U) := by
    simp [cFinal]
  -- the right square, in algebraic spaces, from the presheaf square
  have hright : IsPullback (cP.app (Q.obj U)) (vFor X₀ |>.app (P.obj (Q.obj U)))
      (vFor X |>.app (Q.obj U)) j := by
    have h := (hP (Q.obj U)).1
    refine IsPullback.mk' (by
      apply ObjectProperty.hom_ext
      exact h.w) ?_ ?_
    · intro T φ φ' h1 h2
      apply ObjectProperty.hom_ext
      apply h.hom_ext
      · have := congrArg (fun ψ : T ⟶ _ => ψ.hom) h1
        simpa using this
      · have := congrArg (fun ψ : T ⟶ _ => ψ.hom) h2
        exact this
    · intro T a b hab
      refine ⟨ObjectProperty.homMk (h.lift a.hom b.hom ?_), ?_, ?_⟩
      · have := congrArg (fun ψ : T ⟶ X => ψ.hom) hab
        exact this
      · apply ObjectProperty.hom_ext
        simp [h.lift_fst]
      · apply ObjectProperty.hom_ext
        exact h.lift_snd _ _ _
  -- the left square, in algebraic spaces: top map is an isomorphism over X₀
  have hleft : IsPullback ((underlying X₀).map (eP.counitIso.inv.app U))
      (vFor X₀ |>.app U) (vFor X₀ |>.app (P.obj (Q.obj U))) (𝟙 X₀) := by
    have hw : (underlying X₀).map (eP.counitIso.inv.app U) ≫
        (vFor X₀ |>.app (P.obj (Q.obj U))) = (vFor X₀ |>.app U) ≫ 𝟙 X₀ := by
      apply ObjectProperty.hom_ext
      show (eP.counitIso.inv.app U).hom.φ.hom ≫
          homOfStrongTrans (P.obj (Q.obj U)).object.v =
        homOfStrongTrans U.object.v
      exact (hf (eP.counitIso.inv.app U)).symm
    have : IsIso (eP.counitIso.inv.app U) := inferInstance
    have : IsIso ((underlying X₀).map (eP.counitIso.inv.app U)) :=
      Functor.map_isIso _ _
    refine IsPullback.mk' hw ?_ ?_
    · intro T φ φ' h1 _h2
      exact (cancel_mono ((underlying X₀).map (eP.counitIso.inv.app U))).mp h1
    · intro T a b hab
      have h2 : inv ((underlying X₀).map (eP.counitIso.inv.app U)) ≫
          (vFor X₀ |>.app U) = (vFor X₀ |>.app (P.obj (Q.obj U))) := by
        apply (cancel_epi ((underlying X₀).map (eP.counitIso.inv.app U))).mp
        rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
        exact (hw.trans (Category.comp_id _)).symm
      refine ⟨a ≫ inv ((underlying X₀).map (eP.counitIso.inv.app U)), ?_, ?_⟩
      · rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      · have hab' : a ≫ (vFor X₀ |>.app (P.obj (Q.obj U))) =
            b ≫ 𝟙 X₀ := hab
        rw [Category.assoc, h2, hab']
        exact Category.comp_id b
  have hpaste := hleft.paste_horiz hright
  rw [hcapp]
  simpa using hpaste

end HodgeAtoms.Stack
