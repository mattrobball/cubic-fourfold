module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
import TauCeti.AlgebraicGeometry.Sites.Big.SmallZariski
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_chart_map_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

open Opposite MonoidalClosed

set_option quotPrecheck false

local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject
  (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)

variable {S Y T : Scheme.{u}} (q : Y ⟶ S) (b : T ⟶ S)
    (J : T.Modules) (hJ : J.IsQuasicoherent)
    (X : AlgSpace.{u}) (bX : X ⟶ AlgSpace.ofScheme.obj S)
    (π : X ⟶ AlgSpace.ofScheme.obj T) (hπ : π ≫ AlgSpace.ofScheme.map b = bX)
    (f : X ⟶ AlgSpace.ofScheme.obj Y) (hf : f ≫ AlgSpace.ofScheme.map q = bX)

/-- The scheme map induced by a chart of a chart is étale. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections.0.HodgeAtoms.Stack.coefficientChartOver_etale"]
theorem coefficientChartOver_etale (U : Charts X) (W : Over U) :
    Etale (dmEtaleChartMap (Z := ofAlgSpace X) W.hom.hom) := by
  have hiso : ∀ {A B : AlgSpace.{u}} (i : A ≅ B), IsEtaleSpaceHom i.hom := by
    intro A B i
    refine isEtaleSpaceHom_of_isPullback i.hom (fun T t => ?_)
    refine ⟨yoneda.obj T, IsAlgebraicSpace.yoneda_obj T, t ≫ i.inv.hom,
      yoneda.map (𝟙 T), ?_, ?_⟩
    · exact IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩
    · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T)).2
        (inferInstance : Etale (𝟙 T))
  rw [schemeYoneda_morphism_isEtale_iff, dmEtaleChartMap_def, Functor.map_preimage]
  exact isEtaleSpaceHom_comp _ _ (hiso W.left.chart.symm)
    (isEtaleSpaceHom_comp _ _
      (etaleSiteHom_isEtale (ofAlgSpace X) (algebraicSpace_isDeligneMumford X) W.hom.hom)
      (hiso U.chart))

/-- A scheme map between chart schemes over a fixed chart lifts uniquely to a
morphism over that chart. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections.0.HodgeAtoms.Stack.coefficientChartOver_lift"]
theorem coefficientChartOver_lift (U : Charts X) {W' W : Over U}
    (k : W'.left.U ⟶ W.left.U)
    (hk : k ≫ dmEtaleChartMap (Z := ofAlgSpace X) W.hom.hom =
      dmEtaleChartMap (Z := ofAlgSpace X) W'.hom.hom) :
    ∃! l : W' ⟶ W, dmEtaleChartMap (Z := ofAlgSpace X) l.left.hom = k := by
  -- The underlying map of algebraic spaces obtained by conjugating `k` by the chart isos.
  set ψ : W'.left.object.V ⟶ W.left.object.V :=
    W'.left.chart.hom ≫ AlgSpace.ofScheme.map k ≫ W.left.chart.inv with hψdef
  have hmapψ : W'.left.chart.inv ≫ ψ ≫ W.left.chart.hom = AlgSpace.ofScheme.map k := by
    simp [hψdef]
  have hψφ : ψ ≫ W.hom.hom.φ = W'.hom.hom.φ := by
    apply (cancel_mono U.chart.hom).mp
    apply (cancel_epi W'.left.chart.inv).mp
    have hk2 := congrArg AlgSpace.ofScheme.map hk
    simp only [Functor.map_comp, dmEtaleChartMap_def, Functor.map_preimage,
      ← Category.assoc] at hk2
    simp only [hψdef, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    exact hk2
  -- 2-cells into `ofAlgSpace X` are subsingletons, so an étale-site hom is known by `φ`.
  have disc_eq : ∀ (b : Scheme.{u}ᵒᵖ)
      {x y : (ofAlgSpace X).toSchPseudofunctor.obj ⟨b⟩} (p q : x ⟶ y), p = q :=
    fun b {x y} p q => Subsingleton.elim (α := x.down ⟶ y.down) p q
  have hom_ext : ∀ {A B : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor}
      (a b : EtaleSiteHom A B), a.φ = b.φ → a = b := by
    intro A B a b hab
    exact EtaleSiteHom.ext_α hab (fun C x => by
      cases a; cases b
      dsimp at hab
      subst hab
      exact heq_of_eq (disc_eq C _ _))
  have key : ∀ {A B : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor}
      (f : EtaleSiteHom A B), homOfStrongTrans A.v = f.φ.hom ≫ homOfStrongTrans B.v := by
    intro A B f
    ext T x
    show (homOfStrongTrans A.v).app T x = (homOfStrongTrans B.v).app T (f.φ.hom.app T x)
    refine (homOfStrongTrans_app A.v T x).trans
      ((congrArg (Pseudofunctor.ofPresheaf.objEquiv T) ?_).trans
        (homOfStrongTrans_app B.v T (f.φ.hom.app T x)).symm)
    apply ULift.ext
    apply Discrete.ext
    exact Discrete.eq_of_hom (f.α T x).hom
  have hs' : homOfStrongTrans W'.left.object.v =
      W'.hom.hom.φ.hom ≫ homOfStrongTrans U.object.v := key W'.hom.hom
  have hs : homOfStrongTrans W.left.object.v =
      W.hom.hom.φ.hom ≫ homOfStrongTrans U.object.v := key W.hom.hom
  have htri : ψ.hom ≫ homOfStrongTrans W.left.object.v =
      homOfStrongTrans W'.left.object.v := by
    rw [hs', hs, ← Category.assoc, ← hψφ]
    rfl
  have hobj : ∀ (T : Scheme.{u}ᵒᵖ) (x : W'.left.object.V.obj.obj T),
      (W'.left.object.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) =
        (W.left.object.v.app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk (ψ.hom.app T x))) := by
    intro T x
    have hpoint : (homOfStrongTrans W'.left.object.v).app T x =
        (homOfStrongTrans W.left.object.v).app T (ψ.hom.app T x) :=
      (congrArg (fun g => g.app T x) htri).symm
    exact congrArg (fun y => ULift.up (Discrete.mk y)) hpoint
  let ψhom : W'.left.object ⟶ W.left.object :=
    EtaleSiteHom.ofComponents ψ (fun T x => eqToIso (hobj T x))
      (fun {_ T'} _ _ => disc_eq T' _ _)
  have hψhomφ : ψhom.φ = ψ := rfl
  let lleft : W'.left ⟶ W.left := InducedCategory.homMk ψhom
  have hcell : lleft ≫ W.hom = W'.hom := by
    apply InducedCategory.hom_ext
    apply hom_ext
    show ψ ≫ W.hom.hom.φ = W'.hom.hom.φ
    exact hψφ
  let l : W' ⟶ W := Over.homMk lleft hcell
  refine ⟨l, ?_, ?_⟩
  · show dmEtaleChartMap (Z := ofAlgSpace X) lleft.hom = k
    have hlφ : lleft.hom.φ = ψ := rfl
    rw [dmEtaleChartMap_def, hlφ, hmapψ]
    apply AlgSpace.ofScheme.map_injective
    rw [Functor.map_preimage]
  · intro l' hl'
    apply Over.OverMorphism.ext
    apply InducedCategory.hom_ext
    apply hom_ext
    have hφl : l'.left.hom.φ = ψ := by
      apply (cancel_mono W.left.chart.hom).mp
      apply (cancel_epi W'.left.chart.inv).mp
      have hk2 := congrArg AlgSpace.ofScheme.map hl'
      simp only [dmEtaleChartMap_def, Functor.map_preimage] at hk2
      rw [hmapψ]
      exact hk2
    exact hφl

/-- An étale scheme over a chart scheme is presented on the nose by a chart over
that chart: the identity chart on its source scheme, with the étale map conjugated
by the chart isomorphism. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections.0.HodgeAtoms.Stack.coefficientChartOver_strictPresentation"]
theorem coefficientChartOver_strictPresentation (U : Charts X)
    (T : Over U.U) (hT : Etale T.hom) :
    ∃ W : Over U, Over.mk (dmEtaleChartMap (Z := ofAlgSpace X) W.hom.hom) = T := by
  have hiso : ∀ {A B : AlgSpace.{u}} (i : A ≅ B), IsEtaleSpaceHom i.hom := by
    intro A B i
    refine isEtaleSpaceHom_of_isPullback i.hom (fun T t => ?_)
    refine ⟨yoneda.obj T, IsAlgebraicSpace.yoneda_obj T, t ≫ i.inv.hom,
      yoneda.map (𝟙 T), ?_, ?_⟩
    · exact IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩
    · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T)).2
        (inferInstance : Etale (𝟙 T))
  cases T with
  | mk L R f =>
    set ψ : AlgSpace.ofScheme.obj L ⟶ U.object.V :=
      AlgSpace.ofScheme.map f ≫ U.chart.inv with hψdef
    have hψet : IsEtaleSpaceHom ψ :=
      isEtaleSpaceHom_comp _ _
        ((schemeYoneda_morphism_isEtale_iff U.U L f).mp hT)
        (hiso U.chart.symm)
    have hψrep : IsRepresentableWith (HoldsViaSome @Etale)
        (HodgeAtoms.Stack.ofPresheafHom ψ.hom) :=
      (isEtaleSpaceHom_iff ψ).mp hψet
    let Wobj : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj L,
        (HodgeAtoms.Stack.ofPresheafHom ψ.hom).vcomp U.object.v,
        compositionRepresentableEtale _ _ hψrep U.object.isEtale⟩
    let Wchart : Charts X := ⟨Wobj, L, Iso.refl _⟩
    let harrow : Wchart ⟶ U := InducedCategory.homMk
      (EtaleSiteHom.ofComponents ψ (fun _ _ => Iso.refl _)
        (fun {_ _} _ _ => Subsingleton.elim _ _))
    have hφ : harrow.hom.φ = ψ := rfl
    have hchart : Wchart.chart = Iso.refl _ := rfl
    have hmap : dmEtaleChartMap (Z := ofAlgSpace X) harrow.hom = f := by
      apply AlgSpace.ofScheme.map_injective
      rw [dmEtaleChartMap_def, Functor.map_preimage, hφ, hchart, hψdef]
      simp only [Iso.refl_inv, Category.id_comp, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
      exact Category.id_comp _
    refine ⟨Over.mk harrow, ?_⟩
    show Over.mk (dmEtaleChartMap (Z := ofAlgSpace X) harrow.hom) = Over.mk f
    rw [hmap]

/-- Charts over a fixed chart are equivalent to schemes étale over its chart scheme. -/
private theorem coefficientChartOver_equiv (U : Charts X) :
    ∃ E : (Over U ≌ U.U.Etale),
      (∀ W : Over U, (E.functor.obj W).left = W.left.U ∧
        HEq (E.functor.obj W).hom
          (dmEtaleChartMap (Z := ofAlgSpace X) W.hom.hom)) ∧
      ∀ {W' W : Over U} (l : W' ⟶ W),
        HEq (E.functor.map l).left
          (dmEtaleChartMap (Z := ofAlgSpace X) l.left.hom) := by
  have hcomp : ∀ {A B C : Charts X} (f : A ⟶ B) (k : B ⟶ C),
      dmEtaleChartMap (Z := ofAlgSpace X) (f ≫ k).hom =
        dmEtaleChartMap (Z := ofAlgSpace X) f.hom ≫
          dmEtaleChartMap (Z := ofAlgSpace X) k.hom := by
    intro A B C f k
    have h := schemeChartMapComposition X (Opposite.op C) (Opposite.op B)
      (Opposite.op A) k.op f.op
    simpa using h
  have hid : ∀ A : Charts X,
      dmEtaleChartMap (Z := ofAlgSpace X) (𝟙 A.object) = 𝟙 A.U := by
    intro A
    apply AlgSpace.ofScheme.map_injective
    rw [dmEtaleChartMap_def, Functor.map_preimage]
    have hφid : EtaleSiteHom.φ (𝟙 A.object) = 𝟙 A.object.V := rfl
    rw [hφid]
    simp
  have htri : ∀ {W' W : Over U} (l : W' ⟶ W),
      dmEtaleChartMap (Z := ofAlgSpace X) l.left.hom ≫
          dmEtaleChartMap (Z := ofAlgSpace X) W.hom.hom =
        dmEtaleChartMap (Z := ofAlgSpace X) W'.hom.hom := by
    intro W' W l
    have hw : l.left ≫ W.hom = W'.hom := Over.w l
    have h := congrArg
      (fun g : W'.left ⟶ U => dmEtaleChartMap (Z := ofAlgSpace X) g.hom) hw
    rw [hcomp l.left W.hom] at h
    exact h
  let F : Over U ⥤ U.U.Etale :=
    { obj := fun W => @Scheme.Etale.mk U.U W.left.U
        (dmEtaleChartMap (Z := ofAlgSpace X) W.hom.hom)
        (coefficientChartOver_etale X U W)
      map := fun {W' W} l => MorphismProperty.Over.homMk
        (dmEtaleChartMap (Z := ofAlgSpace X) l.left.hom) (htri l) trivial
      map_id := by
        intro W
        apply MorphismProperty.Over.Hom.ext
        show dmEtaleChartMap (Z := ofAlgSpace X) (𝟙 W.left.object) = 𝟙 W.left.U
        exact hid W.left
      map_comp := by
        intro W' W W'' l m
        apply MorphismProperty.Over.Hom.ext
        show dmEtaleChartMap (Z := ofAlgSpace X) (l ≫ m).left.hom =
          dmEtaleChartMap (Z := ofAlgSpace X) l.left.hom ≫
            dmEtaleChartMap (Z := ofAlgSpace X) m.left.hom
        simp only [Over.comp_left]
        exact hcomp l.left m.left }
  have hfull : F.Full := by
    constructor
    intro W' W η
    have hηw : η.left ≫ dmEtaleChartMap (Z := ofAlgSpace X) W.hom.hom =
        dmEtaleChartMap (Z := ofAlgSpace X) W'.hom.hom :=
      MorphismProperty.Over.w η
    obtain ⟨l, hl, -⟩ := coefficientChartOver_lift X U η.left hηw
    refine ⟨l, ?_⟩
    apply MorphismProperty.Over.Hom.ext
    exact hl
  have hfaith : F.Faithful := by
    constructor
    intro W' W l₁ l₂ h
    have hleft : dmEtaleChartMap (Z := ofAlgSpace X) l₁.left.hom =
        dmEtaleChartMap (Z := ofAlgSpace X) l₂.left.hom :=
      congrArg (fun g => g.left) h
    exact (coefficientChartOver_lift X U
      (dmEtaleChartMap (Z := ofAlgSpace X) l₁.left.hom) (htri l₁)).unique
        rfl hleft.symm
  have hess : F.EssSurj := by
    constructor
    intro Y
    obtain ⟨W, hW⟩ := coefficientChartOver_strictPresentation X U
      (Over.mk Y.hom) Y.prop
    refine ⟨W, ⟨?_⟩⟩
    have hleft : W.left.U = Y.left := congrArg Over.left hW
    have hw : eqToHom hleft ≫ Y.hom =
        dmEtaleChartMap (Z := ofAlgSpace X) W.hom.hom := by
      have h2 := Over.w (eqToHom hW)
      rwa [Over.eqToHom_left] at h2
    exact MorphismProperty.Over.isoMk (eqToIso hleft) hw
  haveI : F.Full := hfull
  haveI : F.Faithful := hfaith
  haveI : F.EssSurj := hess
  haveI : F.IsEquivalence := ⟨hfaith, hfull, hess⟩
  refine ⟨F.asEquivalence, fun W => ⟨rfl, HEq.rfl⟩, fun l => HEq.rfl⟩

end HodgeAtoms.Stack
