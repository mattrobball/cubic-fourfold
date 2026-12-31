module

public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_delignemumford
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.etale_local_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_etale_local_finite_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.chart_locally_of_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.representative_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.aut_fiber
import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

/-!
# The inertia of an object of an integral closed substack is a finite unramified scheme

The automorphisms of an object `y` of `W` over a scheme `T` are represented by a scheme `I`
finite, unramified and locally of finite presentation over `T`: automorphisms of the pullback of
`y` to a geometric point `g : Spec K ⟶ T` are the `K`-points of `I` over `g`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans


namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The inverse of the stack 2-Yoneda equivalence sends an object to the pullback strong
transformation, whose value at the point represented by `g` is the pullback along `g`. -/
@[blueprint "inertia_scheme.yonedaEquiv_inverse_obj"]
private theorem yonedaEquiv_inverse_obj (T S : Scheme.{u}) (Z : StackInGroupoids.{u})
    (y : Z.toSchPseudofunctor.obj ⟨op T⟩) (g : S ⟶ T) :
    (((StackInGroupoids.yonedaEquiv T Z).inverse.obj y).app ⟨op S⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩) =
      (Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y := by
  have hObjFun := congrArg (fun e => e.obj y)
    (StackInGroupoids.yonedaEquiv_inverse T Z)
  have hObj : (StackInGroupoids.yonedaEquiv T Z).inverse.obj y =
      CategoryTheory.Pseudofunctor.yonedaPullbackObj Z.toSchPseudofunctor T y := by
    simpa only [CategoryTheory.Pseudofunctor.yonedaPullback] using hObjFun
  rw [hObj]
  change ((CategoryTheory.Pseudofunctor.yonedaPullbackObj Z.toSchPseudofunctor T y).app
      ⟨op S⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩) =
    (Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y
  rw [CategoryTheory.Pseudofunctor.yonedaPullbackObj_app]
  simp [CategoryTheory.Pseudofunctor.yonedaPullbackApp]

/-- For an integral closed substack `W` of a stack `X` over `B` and an object `y` of `W` over a
scheme `T`, there are a scheme `I` and a finite, formally unramified morphism `p : I ⟶ T` locally
of finite presentation such that for every algebraically closed field `K` and every
`g : Spec K ⟶ T` the automorphisms of the pullback `g^* y` correspond bijectively to the
morphisms `σ : Spec K ⟶ I` with `σ ≫ p = g`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.inertia_scheme"]
theorem exists_inertia_scheme {B : Scheme.{u}} (X : StackOver B) (W : IntegralClosedSubstack X)
    (T : Scheme.{u}) (y : W.W.toStack.toSchPseudofunctor.obj ⟨op T⟩) :
    ∃ (I : Scheme.{u}) (p : I ⟶ T), IsFinite p ∧ FormallyUnramified p ∧
      LocallyOfFinitePresentation p ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ T),
        Nonempty (Aut ((W.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) ≃
          {σ : Spec (.of K) ⟶ I // σ ≫ p = g}) := by
  classical
  -- The 2-Yoneda map sends an object over `T` to a morphism from the scheme stack of `T`.
  let a : StackInGroupoids.Hom (schemeStack T) W.W.toStack :=
    (StackInGroupoids.yonedaEquiv T W.W.toStack).inverse.obj y
  have hWDM : dmFiniteTypeProperStacks.IsDeligneMumfordStack W.W.toStack := by
    simpa [dmFiniteTypeProperStacks] using closedSubstack_is_delignemumford X W
  have hWsep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X) :=
    closedSubstack_is_separated X W
  obtain ⟨R, _hR⟩ := (hWDM.isAlgebraicStack.diagonal T a).2.2 T a
  have hProp : IsProperHom R.isomToBase := hWsep.2 T a a rfl R
  obtain ⟨π, hUnr, hLFT⟩ := HodgeAtoms.Stack.unramified_diagonal_of_dm W.W.toStack hWDM T a a R
  have hAlgSpace : IsAlgebraicSpace R.isomSpace := by
    refine ⟨?_, ?_, ?_⟩
    · let F_sh : Sheaf Scheme.fppfTopology (Type u) :=
        ⟨R.space, R.isAlgebraicSpace.isSheaf⟩
      let T_sh : Sheaf Scheme.fppfTopology (Type u) :=
        ⟨yoneda.obj T, (IsAlgebraicSpace.yoneda_obj T).isSheaf⟩
      let D : WalkingParallelPair ⥤ Sheaf Scheme.fppfTopology (Type u) :=
        parallelPair (⟨R.toSource⟩ : F_sh ⟶ T_sh) (⟨R.toBase⟩ : F_sh ⟶ T_sh)
      let eD : parallelPair R.toSource R.toBase ≅
          D ⋙ sheafToPresheaf Scheme.fppfTopology (Type u) :=
        parallelPairIsoMk (Iso.refl _) (Iso.refl _) (by simp [D]) (by simp [D])
      exact Sheaf.isSheaf_of_isLimit D
        ((Cone.postcompose eD.hom).obj (limit.cone (parallelPair R.toSource R.toBase)))
        ((IsLimit.postcomposeHomEquiv eD _).symm (limit.isLimit _))
    · rw [representableDiagonal_iff]
      intro U g
      let m : R.isomSpace ⟶ R.space := equalizer.ι R.toSource R.toBase
      have hm_mono : Mono m := inferInstanceAs (Mono (equalizer.ι R.toSource R.toBase))
      have hm_rep : yoneda.relativelyRepresentable (g ≫ m) :=
        R.isAlgebraicSpace.representableDiagonal.relativelyRepresentable (g ≫ m)
      intro V h
      obtain ⟨P, snd, fst, hpb⟩ := hm_rep (h ≫ m)
      have hfac : fst ≫ g = yoneda.map snd ≫ h :=
        (cancel_mono m).1 (by rw [Category.assoc, Category.assoc]; exact hpb.w)
      refine ⟨P, snd, fst, IsPullback.of_isLimit
        (PullbackCone.isLimitAux' (PullbackCone.mk fst (yoneda.map snd) hfac) fun s => ?_)⟩
      have hms : s.fst ≫ g ≫ m = s.snd ≫ h ≫ m := by
        rw [← Category.assoc, s.condition, Category.assoc]
      refine ⟨hpb.lift s.fst s.snd hms, hpb.lift_fst _ _ _, hpb.lift_snd _ _ _, fun hl₁ hl₂ => ?_⟩
      exact hpb.hom_ext (hl₁.trans (hpb.lift_fst _ _ _).symm)
        (hl₂.trans (hpb.lift_snd _ _ _).symm)
    · exact ⟨π.U, π.a, π.isEtaleAtlas⟩
  have hLocal :=
    HodgeAtoms.Stack.FiniteInertiaOfSeparated.etale_local_finite_presentation
      hAlgSpace R.isomToBase hProp ⟨π, hUnr, hLFT⟩
  have hLocFinPres := hLocal
  have hLocFinScheme : ∀ x : T, ∃ (V : Scheme.{u}) (v : V ⟶ T),
      IsAffine V ∧ Etale v ∧ x ∈ Set.range v ∧
        ∃ (Z : Scheme.{u}) (f : Z ⟶ V)
          (iso : yoneda.obj Z ≅ pullback R.isomToBase (yoneda.map v)),
          IsFinite f ∧ iso.hom ≫ pullback.snd R.isomToBase (yoneda.map v) = yoneda.map f := by
    intro x
    obtain ⟨V, v, hV, hv, hx, hFinV⟩ := hLocFinPres x
    have hAlgV : IsAlgebraicSpace (pullback R.isomToBase (yoneda.map v)) := by
      refine ⟨?_, ?_, ?_⟩
      · let F_sh : Sheaf Scheme.fppfTopology (Type u) := ⟨R.isomSpace, hAlgSpace.isSheaf⟩
        let V_sh : Sheaf Scheme.fppfTopology (Type u) :=
          ⟨yoneda.obj V, (IsAlgebraicSpace.yoneda_obj V).isSheaf⟩
        let S_sh : Sheaf Scheme.fppfTopology (Type u) :=
          ⟨yoneda.obj T, (IsAlgebraicSpace.yoneda_obj T).isSheaf⟩
        let D : WalkingCospan ⥤ Sheaf Scheme.fppfTopology (Type u) :=
          cospan (⟨R.isomToBase⟩ : F_sh ⟶ S_sh) (⟨yoneda.map v⟩ : V_sh ⟶ S_sh)
        let eD : cospan R.isomToBase (yoneda.map v) ≅
            D ⋙ sheafToPresheaf Scheme.fppfTopology (Type u) :=
          cospanIsoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [D]) (by simp [D])
        exact Sheaf.isSheaf_of_isLimit D
          ((Cone.postcompose eD.hom).obj (limit.cone (cospan R.isomToBase (yoneda.map v))))
          ((IsLimit.postcomposeHomEquiv eD _).symm (limit.isLimit _))
      · rw [representableDiagonal_iff]
        intro U g W h
        let g₁ := g ≫ pullback.fst R.isomToBase (yoneda.map v)
        let h₁ := h ≫ pullback.fst R.isomToBase (yoneda.map v)
        let g₂ := yoneda.preimage (g ≫ pullback.snd R.isomToBase (yoneda.map v))
        let h₂ := yoneda.preimage (h ≫ pullback.snd R.isomToBase (yoneda.map v))
        obtain ⟨P₁, b₁, a₁_y, hpb₁⟩ :=
          hAlgSpace.representableDiagonal.relativelyRepresentable g₁ h₁
        let a₁ : P₁ ⟶ U := yoneda.preimage a₁_y
        have ha₁ : yoneda.map a₁ = a₁_y := yoneda.map_preimage a₁_y
        let P₂ := pullback g₂ h₂
        let φ₁ : P₁ ⟶ U ⨯ W := prod.lift a₁ b₁
        let φ₂ : P₂ ⟶ U ⨯ W := prod.lift (pullback.fst g₂ h₂) (pullback.snd g₂ h₂)
        let P := pullback φ₁ φ₂
        let pU : P ⟶ U := pullback.fst φ₁ φ₂ ≫ a₁
        let pW : P ⟶ W := pullback.fst φ₁ φ₂ ≫ b₁
        have hpU₂ : pU = pullback.snd φ₁ φ₂ ≫ pullback.fst g₂ h₂ := by
          have := congrArg (· ≫ prod.fst) (pullback.condition (f := φ₁) (g := φ₂))
          simpa [pU, φ₁, φ₂, Category.assoc] using this
        have hpW₂ : pW = pullback.snd φ₁ φ₂ ≫ pullback.snd g₂ h₂ := by
          have := congrArg (· ≫ prod.snd) (pullback.condition (f := φ₁) (g := φ₂))
          simpa [pW, φ₁, φ₂, Category.assoc] using this
        have hw : yoneda.map pU ≫ g = yoneda.map pW ≫ h := by
          apply pullback.hom_ext
          · simp only [pU, pW, Functor.map_comp, Category.assoc, ha₁]
            exact congrArg (yoneda.map (pullback.fst φ₁ φ₂) ≫ ·) hpb₁.w
          · rw [hpU₂, hpW₂]
            have hg₂ : g ≫ pullback.snd R.isomToBase (yoneda.map v) = yoneda.map g₂ :=
              (yoneda.map_preimage _).symm
            have hh₂ : h ≫ pullback.snd R.isomToBase (yoneda.map v) = yoneda.map h₂ :=
              (yoneda.map_preimage _).symm
            rw [Category.assoc, hg₂, Category.assoc, hh₂,
              ← Functor.map_comp, ← Functor.map_comp, Category.assoc, Category.assoc,
              pullback.condition]
        refine ⟨P, pW, yoneda.map pU, IsPullback.of_isLimit
          (PullbackCone.isLimitAux' (PullbackCone.mk (yoneda.map pU) (yoneda.map pW) hw) fun s => ?_)⟩
        have hs₁ : s.fst ≫ g₁ = s.snd ≫ h₁ := by
          simp only [g₁, h₁, ← Category.assoc, s.condition]
        have hs₂ : s.fst ≫ yoneda.map g₂ = s.snd ≫ yoneda.map h₂ := by
          have hg₂ : g ≫ pullback.snd R.isomToBase (yoneda.map v) = yoneda.map g₂ :=
            (yoneda.map_preimage _).symm
          have hh₂ : h ≫ pullback.snd R.isomToBase (yoneda.map v) = yoneda.map h₂ :=
            (yoneda.map_preimage _).symm
          rw [← hg₂, ← hh₂, ← Category.assoc, s.condition, Category.assoc]
        let l₁ : s.pt ⟶ yoneda.obj P₁ := hpb₁.lift s.fst s.snd hs₁
        let l₂ : s.pt ⟶ yoneda.obj P₂ :=
          pullback.lift s.fst s.snd hs₂ ≫ (Limits.PreservesPullback.iso yoneda g₂ h₂).inv
        have hl₁₂ : l₁ ≫ yoneda.map φ₁ = l₂ ≫ yoneda.map φ₂ := by
          apply (cancel_mono (Limits.PreservesLimitPair.iso yoneda U W).hom).1
          apply prod.hom_ext
          · simp only [Category.assoc, Limits.PreservesLimitPair.iso_hom, prodComparison_fst,
              ← CategoryTheory.Functor.map_comp, φ₁, φ₂, prod.lift_fst, l₁, l₂,
              Limits.PreservesPullback.iso_inv_fst, pullback.lift_fst, ha₁, hpb₁.lift_fst]
          · simp only [Category.assoc, Limits.PreservesLimitPair.iso_hom, prodComparison_snd,
              ← CategoryTheory.Functor.map_comp, φ₁, φ₂, prod.lift_snd, l₁, l₂,
              Limits.PreservesPullback.iso_inv_snd, pullback.lift_snd, hpb₁.lift_snd]
        let l : s.pt ⟶ yoneda.obj P :=
          pullback.lift l₁ l₂ hl₁₂ ≫ (Limits.PreservesPullback.iso yoneda φ₁ φ₂).inv
        refine ⟨l, ?_, ?_, ?_⟩
        · simp [l, pU, l₁, ha₁, hpb₁.lift_fst]
        · simp [l, pW, l₁, hpb₁.lift_snd]
        · intro m hm₁ hm₂
          apply (cancel_mono (Limits.PreservesPullback.iso yoneda φ₁ φ₂).hom).1
          apply pullback.hom_ext
          · apply hpb₁.hom_ext
            · simpa [l, pU, l₁, ha₁, Category.assoc] using hm₁
            · simpa [l, pW, l₁, Category.assoc] using hm₂
          · apply (cancel_mono (Limits.PreservesPullback.iso yoneda g₂ h₂).hom).1
            apply pullback.hom_ext
            · simpa [l, hpU₂, l₂, Category.assoc] using hm₁
            · simpa [l, hpW₂, l₂, Category.assoc] using hm₂
      · obtain ⟨πV, _⟩ := hFinV
        exact ⟨πV.U, πV.a, πV.isEtaleAtlas⟩
    have hSepV : IsSeparatedHom (pullback.snd R.isomToBase (yoneda.map v)) := by
      let q := R.isomToBase
      let s := yoneda.map v
      let p := pullback.snd q s
      let mapPP : pullback p p ⟶ pullback q q :=
        pullback.lift (pullback.fst p p ≫ pullback.fst q s)
          (pullback.snd p p ≫ pullback.fst q s) (by
            rw [Category.assoc, pullback.condition, Category.assoc, pullback.condition,
              ← Category.assoc, pullback.condition, Category.assoc])
      have hcomm_pb : pullback.fst q s ≫ pullback.diagonal q = pullback.diagonal p ≫ mapPP := by
        apply pullback.hom_ext
        · simp [mapPP, Category.assoc]
        · simp [mapPP, Category.assoc]
      have hpb : IsPullback (pullback.fst q s) (pullback.diagonal p) (pullback.diagonal q) mapPP := by
        refine IsPullback.of_isLimit
          (PullbackCone.isLimitAux' (PullbackCone.mk (pullback.fst q s) (pullback.diagonal p) hcomm_pb)
            fun c => ?_)
        have hc₁ : c.snd ≫ pullback.fst p p ≫ pullback.fst q s = c.fst := by
          have := congrArg (· ≫ pullback.fst q q) c.condition.symm
          simpa [mapPP, Category.assoc] using this
        have hc₂ : c.snd ≫ pullback.snd p p ≫ pullback.fst q s = c.fst := by
          have := congrArg (· ≫ pullback.snd q q) c.condition.symm
          simpa [mapPP, Category.assoc] using this
        refine ⟨c.snd ≫ pullback.fst p p, hc₁, ?_, ?_⟩
        · dsimp only [PullbackCone.mk_snd]
          apply pullback.hom_ext
          · simp [Category.assoc]
          · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
            apply pullback.hom_ext
            · simpa only [Category.assoc] using hc₁.trans hc₂.symm
            · simpa only [Category.assoc] using
                congrArg (c.snd ≫ ·) (pullback.condition (f := p) (g := p))
        · intro l _ hl₂
          dsimp only [PullbackCone.mk_snd] at hl₂
          have := congrArg (· ≫ pullback.fst p p) hl₂
          simpa [Category.assoc] using this
      have hq_sep : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{u}
          (pullback.diagonal q) := by
        simpa [IsSeparatedHom] using hProp.1
      refine ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hq_sep.rep, ?_⟩
      intro W P' g fst' snd' hpb'
      exact hq_sep.property (g ≫ mapPP) (fst' ≫ pullback.fst q s) snd'
        (hpb'.paste_horiz hpb)
    obtain ⟨Z, f, iso, hf, hcomm⟩ :=
      FiniteInertiaOfSeparated.finite_scheme_of_separated_finite_presentation
        hAlgV (pullback.snd R.isomToBase (yoneda.map v)) hSepV hFinV
    exact ⟨V, v, hV, hv, hx, Z, f, iso, hf, hcomm⟩
  obtain ⟨Z, f, iso, hf, hcomm⟩ :=
    FiniteInertiaOfSeparated.finite_scheme_of_etale_local_finite_scheme
      hAlgSpace R.isomToBase hLocFinScheme
  let I := Z
  let p := f
  have hfin : IsFinite p := hf
  have hq : R.isomToBase = iso.inv ≫ yoneda.map f := by
    rw [← hcomm, Iso.inv_hom_id_assoc]
  have hLFP := inertia_chart_locally_of_finite_presentation X W T a R π hWDM W.isFiniteType
  obtain ⟨hunr, hlfp⟩ := inertia_representative_properties
    R.isomToBase I p iso hcomm π hUnr hLFP
  have hfiber :
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ T),
        Nonempty (Aut ((W.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) ≃
          {σ : Spec (.of K) ⟶ I // σ ≫ p = g}) := by
    intro K _ _ g
    have hfiber := inertia_aut_fiber a R I p iso hcomm (Spec (.of K)) g
    have hpoint := yonedaEquiv_inverse_obj T (Spec (.of K)) W.W.toStack y g
    simp only [a] at hfiber
    rw [hpoint] at hfiber
    exact hfiber
  exact ⟨I, p, hfin, hunr, hlfp, hfiber⟩

end HodgeAtoms.Stack.IntegralSubstack
