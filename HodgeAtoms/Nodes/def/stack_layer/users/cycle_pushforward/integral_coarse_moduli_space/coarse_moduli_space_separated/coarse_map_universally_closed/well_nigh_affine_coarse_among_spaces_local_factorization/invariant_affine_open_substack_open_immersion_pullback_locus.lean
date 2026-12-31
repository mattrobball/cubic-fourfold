module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The locus of a test scheme `T` over `W'` where the point lands in the open substack cut
out by the saturated open `V0`: there is an open subscheme `U` of `T`, and a map `S → T`
factors through `U` exactly when every lift of the pulled-back point to `P`, over every
`S' → S`, factors through `V0 → P`. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_open_substack_open_immersion_pullback_locus"]
theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openSubstack_openImmersion_pullbackLocus
    (W' : StackInGroupoids.{u})
    (P : Scheme.{u}) (pW' : StackInGroupoids.Hom (schemeStack P) W')
    (hpW' : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack P).toSchPseudofunctor) (G := W'.toSchPseudofunctor) pW')
    (V0 : Scheme.{u}) (o : V0 ⟶ P) (ho : AlgebraicGeometry.IsOpenImmersion o)
    (hsat : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ P),
      Nonempty
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp pW').app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp pW').app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ V0, w ≫ o = u₁) ↔ ∃ w : T ⟶ V0, w ≫ o = u₂))
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W') :
    ∃ (U : Scheme.{u}) (ιU : U ⟶ T), AlgebraicGeometry.IsOpenImmersion ιU ∧
      ∀ (S : Scheme.{u}) (g : S ⟶ T),
        (∃ f : S ⟶ U, f ≫ ιU = g) ↔
          ∀ (S' : Scheme.{u}) (g' : S' ⟶ S) (u : S' ⟶ P),
            Nonempty
              (((W'.toSchPseudofunctor.map g'.op.toLoc).toFunctor.obj
                  ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g)))) ≅
                (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp pW').app
                  ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S')))) →
            ∃ w : S' ⟶ V0, w ≫ o = u := by
  classical
  haveI := ho
  obtain ⟨hgF, hgG, hrep⟩ := (isRepresentableWith_iff pW').mp hpW'
  obtain ⟨R, Q, e, p, hep, hflat, hlfp, hsurj⟩ := hrep T t
  haveI : AlgebraicGeometry.Flat p := hflat
  haveI : AlgebraicGeometry.LocallyOfFinitePresentation p := hlfp
  haveI : AlgebraicGeometry.Surjective p := hsurj
  let qP : Q ⟶ P := yoneda.preimage (e.hom ≫ R.toSource)
  have hqP_eq : e.hom ≫ R.toSource = yoneda.map qP :=
    (yoneda.map_preimage (e.hom ≫ R.toSource)).symm
  -- A `Q`-point gives an isomorphism in `W'` between the points of its two components.
  have hB : ∀ (L : Scheme.{u}) (h : L ⟶ Q),
      Nonempty
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (h ≫ qP))).vcomp pW').app
            ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 L))) ≅
          ((t.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (h ≫ p))))) := by
    intro L h
    let y : R.space.obj (op L) := e.hom.app (op L) h
    have hyP : R.toSource.app (op L) y = h ≫ qP := by
      have h2 := congrArg (fun ν => ν.app (op L) h) hqP_eq
      simpa [y] using h2
    have hyT : R.toBase.app (op L) y = h ≫ p := by
      have h2 := congrArg (fun ν => ν.app (op L) h) hep
      simpa [y] using h2
    have hfsteq : (R.objOf y).fst = ULift.up (Discrete.mk (h ≫ qP)) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj P) (op L)).injective
      show Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj P) (op L) (R.objOf y).fst = _
      have hfst : (R.objOf y).fst =
          ((R.equiv (op L)).obj (ULift.up (Discrete.mk y))).fst := by rw [R.objOf_eq]
      rw [hfst, ← R.toSource_app, hyP]
      rfl
    have hsandeq : (R.objOf y).snd = ULift.up (Discrete.mk (h ≫ p)) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op L)).injective
      show Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op L) (R.objOf y).snd = _
      rw [← R.toBase_app, hyT]
      rfl
    refine ⟨?_⟩
    have hiso := (R.objOf y).iso
    rw [hfsteq, hsandeq] at hiso
    exact hiso
  -- Conversely, compatible `P`- and `T`-points come from a `Q`-point.
  have hC : ∀ (L : Scheme.{u}) (u : L ⟶ P) (v : L ⟶ T),
      Nonempty
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp pW').app
            ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 L))) ≅
          ((t.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk v)))) →
      ∃ h : L ⟶ Q, h ≫ qP = u ∧ h ≫ p = v := by
    intro L u v ⟨θ⟩
    have θ' : ((pW'.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk u)) ≅
        ((t.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk v)))) := θ
    let c : Limits.CategoricalPullback (pW'.app ⟨op L⟩).toFunctor (t.app ⟨op L⟩).toFunctor :=
      { fst := ULift.up (Discrete.mk u), snd := ULift.up (Discrete.mk v), iso := θ' }
    let y : R.space.obj (op L) := R.pointOf c
    obtain ⟨ec⟩ : Nonempty (R.objOf y ≅ c) := by
      apply R.pointOf_eq_iff.mp
      rw [R.pointOf_objOf]
    have hfstobj : (R.objOf y).fst = ULift.up (Discrete.mk u) := by
      apply ULift.ext
      apply Discrete.ext
      exact Discrete.eq_of_hom ec.hom.fst
    have hsndobj : (R.objOf y).snd = ULift.up (Discrete.mk v) := by
      apply ULift.ext
      apply Discrete.ext
      exact Discrete.eq_of_hom ec.hom.snd
    have hyP : R.toSource.app (op L) y = u := by
      rw [R.toSource_app, ← R.objOf_eq, hfstobj]
      rfl
    have hyT : R.toBase.app (op L) y = v := by
      rw [R.toBase_app, hsndobj]
      rfl
    have hidy : e.hom.app (op L) (e.inv.app (op L) y) = y := by
      have h := congrArg (fun ν => ν.app (op L) y) e.inv_hom_id
      simpa using h
    refine ⟨e.inv.app (op L) y, ?_, ?_⟩
    · have h2 := congrArg (fun ν => ν.app (op L) (e.inv.app (op L) y)) hqP_eq
      have h3 : R.toSource.app (op L) (e.hom.app (op L) (e.inv.app (op L) y)) =
          (e.inv.app (op L) y) ≫ qP := by simpa using h2
      rw [hidy, hyP] at h3
      exact h3.symm
    · have h2 := congrArg (fun ν => ν.app (op L) (e.inv.app (op L) y)) hep
      have h3 : R.toBase.app (op L) (e.hom.app (op L) (e.inv.app (op L) y)) =
          (e.inv.app (op L) y) ≫ p := by simpa using h2
      rw [hidy, hyT] at h3
      exact h3.symm
  -- Pulling the `t`-point back along `g'` is the `t`-point of `g' ≫ g`.
  have hT : ∀ (S S' : Scheme.{u}) (g : S ⟶ T) (g' : S' ⟶ S),
      Nonempty
        (((W'.toSchPseudofunctor.map g'.op.toLoc).toFunctor.obj
            ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g)))) ≅
          ((t.app ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk (g' ≫ g))))) := by
    intro S S' g g'
    have hobj : (((schemeStack T).toSchPseudofunctor.map g'.op.toLoc).toFunctor.obj
        (ULift.up (Discrete.mk g))) = ULift.up (Discrete.mk (g' ≫ g)) := by
      apply ULift.ext
      apply Discrete.ext
      show ((yoneda.obj T).map g'.op g) = g' ≫ g
      simp
    have hnat := t.naturalityObjIso g'.op.toLoc (ULift.up (Discrete.mk g))
    rw [hobj] at hnat
    exact ⟨hnat.symm⟩
  -- The open `Q0 = Q ×_P V0` of `Q`, and its image open `U` in `T`.
  let Q0 : Scheme.{u} := Limits.pullback qP o
  let jQ : Q0 ⟶ Q := Limits.pullback.fst qP o
  let jV : Q0 ⟶ V0 := Limits.pullback.snd qP o
  have hj : jV ≫ o = jQ ≫ qP := by
    show Limits.pullback.snd qP o ≫ o = Limits.pullback.fst qP o ≫ qP
    exact Limits.pullback.condition.symm
  haveI : AlgebraicGeometry.IsOpenImmersion jQ := inferInstance
  let r : Q0 ⟶ T := jQ ≫ p
  have hrOpen : IsOpen (Set.range ⇑r) := r.isOpenMap.isOpen_range
  let Uo : T.Opens := ⟨Set.range ⇑r, hrOpen⟩
  let ιU : (Uo : Scheme.{u}) ⟶ T := Uo.ι
  have hιU : AlgebraicGeometry.IsOpenImmersion ιU := inferInstance
  let rU : Q0 ⟶ (Uo : Scheme.{u}) :=
    AlgebraicGeometry.IsOpenImmersion.lift ιU r (by
      have hιrange : Set.range ⇑ιU = Set.range ⇑r := Scheme.Opens.range_ι Uo
      exact hιrange.ge)
  have hrU : rU ≫ ιU = r := AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
  have hrUsurj : AlgebraicGeometry.Surjective rU := by
    refine ⟨fun y => ?_⟩
    have hy : ιU y ∈ Set.range ⇑r := by
      have h2 : ιU y ∈ (Uo : Set T) := y.2
      exact h2
    obtain ⟨q0, hq0⟩ := hy
    refine ⟨q0, ?_⟩
    apply ιU.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, hrU]
    exact hq0
  haveI : AlgebraicGeometry.Surjective rU := hrUsurj
  refine ⟨(Uo : Scheme.{u}), ιU, hιU, fun S g => ⟨?_, ?_⟩⟩
  · rintro ⟨f, hf⟩ S' g' u ⟨θ⟩
    obtain ⟨htpull⟩ := hT S S' g g'
    obtain ⟨hSh, hhP, hhT⟩ := hC S' u (g' ≫ g) ⟨θ.symm ≪≫ htpull⟩
    let PB : Scheme.{u} := Limits.pullback rU (g' ≫ f)
    let πQ0 : PB ⟶ Q0 := Limits.pullback.fst rU (g' ≫ f)
    let πS : PB ⟶ S' := Limits.pullback.snd rU (g' ≫ f)
    have hπcond : πQ0 ≫ rU = πS ≫ (g' ≫ f) := Limits.pullback.condition
    haveI : AlgebraicGeometry.Surjective πS := inferInstance
    let h2 : PB ⟶ Q := πQ0 ≫ jQ
    have hu2fac : ∃ w : PB ⟶ V0, w ≫ o = h2 ≫ qP :=
      ⟨πQ0 ≫ jV, by simp only [h2, Category.assoc, hj]⟩
    have hp_eq : h2 ≫ p = πS ≫ (hSh ≫ p) := by
      calc h2 ≫ p = πQ0 ≫ rU ≫ ιU := by rw [hrU]; rfl
        _ = πS ≫ (g' ≫ f) ≫ ιU := by simp only [← Category.assoc, hπcond]
        _ = πS ≫ (g' ≫ g) := by simp only [Category.assoc, hf]
        _ = πS ≫ (hSh ≫ p) := by rw [hhT]
    obtain ⟨iso_a⟩ := hB PB (πS ≫ hSh)
    obtain ⟨iso_b⟩ := hB PB h2
    have hiso : Nonempty
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (πS ≫ u))).vcomp pW').app
            ⟨op PB⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 PB))) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (h2 ≫ qP))).vcomp pW').app
            ⟨op PB⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 PB)))) := by
      refine ⟨?_⟩
      have eP : (πS ≫ hSh) ≫ qP = πS ≫ u := by rw [Category.assoc, hhP]
      have eT : (πS ≫ hSh) ≫ p = h2 ≫ p := by
        rw [Category.assoc, ← hp_eq, Category.assoc]
      rw [eP, eT] at iso_a
      exact iso_a ≪≫ iso_b.symm
    obtain ⟨wπ, hwπ⟩ := (hsat PB (πS ≫ u) (h2 ≫ qP) hiso).mpr hu2fac
    have hrange : Set.range ⇑(πS ≫ u) ⊆ Set.range ⇑o := by
      rintro _ ⟨x, rfl⟩
      refine ⟨wπ x, ?_⟩
      rw [← Scheme.Hom.comp_apply, hwπ]
    have hrangeu : Set.range ⇑u ⊆ Set.range ⇑o := by
      rintro _ ⟨s', rfl⟩
      obtain ⟨x, hx⟩ := AlgebraicGeometry.Surjective.surj (f := πS) s'
      have hux : u s' = (πS ≫ u) x := by rw [Scheme.Hom.comp_apply, hx]
      rw [hux]
      exact hrange ⟨x, rfl⟩
    exact ⟨AlgebraicGeometry.IsOpenImmersion.lift o u hrangeu,
      AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _⟩
  · intro hcond
    let PB : Scheme.{u} := Limits.pullback p g
    let πQ : PB ⟶ Q := Limits.pullback.fst p g
    let πS : PB ⟶ S := Limits.pullback.snd p g
    have hcondPB : πQ ≫ p = πS ≫ g := Limits.pullback.condition
    haveI : AlgebraicGeometry.Surjective πS := inferInstance
    obtain ⟨w, hw⟩ := hcond PB πS (πQ ≫ qP) (by
      obtain ⟨isoB⟩ := hB PB πQ
      obtain ⟨isoT⟩ := hT S PB g πS
      rw [hcondPB] at isoB
      exact ⟨isoT ≪≫ isoB.symm⟩)
    let l : PB ⟶ Q0 := Limits.pullback.lift πQ w hw.symm
    have hl : l ≫ jQ = πQ := Limits.pullback.lift_fst _ _ _
    have hrangeg : Set.range ⇑g ⊆ Set.range ⇑ιU := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨s, rfl⟩
      obtain ⟨x, hx⟩ := AlgebraicGeometry.Surjective.surj (f := πS) s
      have hmem : r (l x) ∈ Set.range ⇑r := ⟨l x, rfl⟩
      have heq : r (l x) = g s := by
        have h1 : (l ≫ jQ) x = πQ x := by rw [hl]
        have h2 : (πQ ≫ p) x = (πS ≫ g) x := by rw [hcondPB]
        simp only [Scheme.Hom.comp_apply] at h1 h2
        show p (jQ (l x)) = g s
        rw [h1, h2, hx]
      exact heq ▸ hmem
    exact ⟨AlgebraicGeometry.IsOpenImmersion.lift ιU g hrangeg,
      AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _⟩

end HodgeAtoms.Stack
