module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.representable_immersion_of_fibres

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.AffineScheme

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.api
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.fixed_labels_def.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.of_slice_helpers
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.stage_loops
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.Concepts.ulift_discrete_hom_subsingleton

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

open HodgeAtoms.Nodes.def.stack_layer.slice_extension

/-- A strictly fixed scheme point yields a functor from fixed labels to scheme action labels
lying over the change of group labels. -/
private noncomputable def fixedLabelsToSchemeAction {S : Scheme.{u}}
    (G : Grp (Over S)) {H : (Over S)ᵒᵖ ⥤ GrpCat.{u}} (σ : H ⟶ yonedaGrp.obj G)
    (Q : Mod (Over S) G.X) {R : Over S} (bOver : R ⟶ Q.X)
    (hfix : letI := Q.mod; ∀ (L : Over S) (r : L ⟶ R) (g : L ⟶ G.X),
      g • (r ≫ bOver) = r ≫ bOver) :
    FixedLabels H R ⥤ Stack.SchemeActionLabels G Q :=
  let φ : FixedLabels H R ⥤ Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) :=
    Grothendieck.pre (deloopedPresheaf H) (Over.forget R).op ⋙
      Grothendieck.map (Functor.whiskerRight σ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))
  letI := Q.mod
  { obj := fun x => ⟨φ.obj x, ⟨⟨x.base.unop.hom ≫ bOver⟩⟩⟩
    map := fun {x y} m =>
      { base := φ.map m
        fiber := ⟨by
          change (show y.base.unop.left ⟶ G.X from (φ.map m).fiber) •
              (m.base.unop.left ≫ (x.base.unop.hom ≫ bOver)) =
            y.base.unop.hom ≫ bOver
          rw [← Category.assoc, Over.w m.base.unop]
          exact hfix y.base.unop.left y.base.unop.hom (φ.map m).fiber⟩ }
    map_id := fun x => by
      refine Grothendieck.ext _ _ (φ.map_id x) ?_
      exact uliftDiscrete_hom_subsingleton _ _
    map_comp := fun {x y z} m n => by
      refine Grothendieck.ext _ _ (φ.map_comp m n) ?_
      exact uliftDiscrete_hom_subsingleton _ _ }

/-- Evaluating a coherent equivariant map is compatible with pullback along a morphism of test
schemes, up to isomorphism in the groupoid fibre. -/
private theorem coherentEquivariantMap_at_pullback_iso {S : Scheme.{u}}
    (G : Grp (Over S)) {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (Q : Mod (Over S) G.X) (f : Stack.CoherentEquivariantMaps G A Q)
    {V U : Over S} (u : V ⟶ U) (s : U ⟶ Q.X)
    (hV : IsGroupoid (F.obj ⟨op V⟩)) :
    Nonempty ((F.map ⟨u.op⟩).toFunctor.obj (Stack.coherentEquivariantMap_at G A Q U s f) ≅
      Stack.coherentEquivariantMap_at G A Q V (u ≫ s) f) := by
  obtain ⟨act, hr⟩ := A
  subst hr
  let _ := Q.mod
  let qU := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
  let qV := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op V)
  let pU : Stack.SchemeActionLabels G Q := ⟨qU, ⟨⟨s⟩⟩⟩
  let pV : Stack.SchemeActionLabels G Q := ⟨qV, ⟨⟨u ≫ s⟩⟩⟩
  let arr : pU ⟶ pV :=
    { base := (yonedaGrp.obj G).singleObjSection.toFunctor.map u.op
      fiber := ⟨by
        change (1 : V ⟶ G.X) • (u ≫ s) = u ≫ s
        exact one_smul _ _⟩ }
  let xU := f.val.obj pU
  let xV := f.val.obj pV
  let aU := Stack.coherentEquivariantMap_at G ⟨act, rfl⟩ Q U s f
  let aV := Stack.coherentEquivariantMap_at G ⟨act, rfl⟩ Q V (u ≫ s) f
  have hcast : ∀ {C₁ C₂ : Cat.{u, u + 1}} (h : C₁ = C₂) (z : C₁),
      HEq ((eqToHom h).toFunctor.obj z) z := by
    intro C₁ C₂ h z
    subst h
    rfl
  have eU : xU.base = qU := Functor.congr_obj f.property pU
  have eV : xV.base = qV := Functor.congr_obj f.property pV
  have hxU : (⟨qU, aU⟩ : act.Grothendieck) = xU :=
    Pseudofunctor.Grothendieck.ext eU.symm (hcast _ _)
  have hxV : xV = (⟨qV, aV⟩ : act.Grothendieck) :=
    Pseudofunctor.Grothendieck.ext eV (hcast _ _).symm
  let ψ : (⟨qU, aU⟩ : act.Grothendieck) ⟶ ⟨qV, aV⟩ :=
    eqToHom hxU ≫ f.val.map arr ≫ eqToHom hxV
  have hbase : ψ.base = (yonedaGrp.obj G).singleObjSection.toFunctor.map u.op := by
    have hfp : f.val ⋙ Pseudofunctor.Grothendieck.forget act =
        Grothendieck.forget (Stack.schemeActionPoints G Q.X ⋙ Stack.discreteCat.{u, u}) :=
      f.property
    have hfγ := Functor.congr_hom hfp arr
    change (f.val.map arr).base = eqToHom _ ≫ arr.base ≫ eqToHom _ at hfγ
    have hconj := groth_conj_base hxU (f.val.map arr) hxV
    rw [hfγ] at hconj
    have hcc : ∀ {a b a' b' : Grothendieck (deloopedPresheaf (yonedaGrp.obj G))}
        (h1 : a = a') (h2 : a' = a) (h3 : b = b') (h4 : b' = b) (m : a ⟶ b),
        eqToHom h1 ≫ (eqToHom h2 ≫ m ≫ eqToHom h3) ≫ eqToHom h4 = m := by
      intro a b a' b' h1 h2 h3 h4 m
      subst h1 h3
      simp
    exact hconj.trans (hcc _ _ _ _ arr.base)
  let homU : (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp act).map
      ⟨u.op⟩).toFunctor.obj aU ⟶ aV :=
    eqToHom (by rw [hbase]; rfl) ≫ ψ.fiber
  have : IsIso homU := IsGroupoid.all_isIso homU
  exact ⟨asIso homU⟩

/-- A strictly fixed scheme point under a coherent equivariant map lifts to a homotopy fixed
object whose evaluation at the identity label equals the inclusion of `coherentEquivariantMap_at`. -/
private theorem exists_homotopyFixedFiber_of_fixed_point {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) F)
    (G : Grp (Over S)) {H : (Over S)ᵒᵖ ⥤ GrpCat.{u}}
    (σ : H ⟶ yonedaGrp.obj G) (ρ : yonedaGrp.obj G ⟶ yonedaGrp.obj T)
    (τ : H ⟶ yonedaGrp.obj T) (hστ : σ ≫ ρ = τ)
    (K : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) ⥤
      Grothendieck (deloopedPresheaf (yonedaGrp.obj T)))
    (hK : K = Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat)))
    (Q : Mod (Over S) G.X)
    (Ares : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hAres : Ares.action = K.toPseudofunctor.comp A.action)
    (f : Stack.CoherentEquivariantMaps G Ares Q)
    {R : Over S} (bOver : R ⟶ Q.X)
    (hfix : letI := Q.mod; ∀ (L : Over S) (r : L ⟶ R) (g : L ⟶ G.X),
      g • (r ≫ bOver) = r ≫ bOver) :
    ∃ y : HomotopyFixedFiber τ A R,
      (HomotopyFixedFiber.evaluate τ A R).obj y =
        (actionFiberInclusion A R).obj
          (Stack.coherentEquivariantMap_at G Ares Q R bOver f) := by
  obtain ⟨act, hr⟩ := A
  subst hr
  obtain ⟨act', hr'⟩ := Ares
  dsimp only at hAres
  subst hAres
  let A₀ : CoherentGroupPresheafAction (yonedaGrp.obj T)
      ((yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.comp act) := ⟨act, rfl⟩
  let J : FixedLabels H R ⥤ Stack.SchemeActionLabels G Q :=
    fixedLabelsToSchemeAction G σ Q bOver hfix
  let Lfun : FixedLabels H R ⥤ act.Grothendieck :=
    (J ⋙ f.val) ⋙ Stack.grothendieckPrecomp K act
  have hcomp_fg : ∀ {C D E : Type (u + 1)} [Category.{u} C] [Category.{u} D] [Category.{u} E]
      (K' : D ⥤ C) (act' : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
      (F' : E ⥤ (K'.toPseudofunctor.comp act').Grothendieck) (G' : E ⥤ D),
      F' ⋙ Pseudofunctor.Grothendieck.forget (K'.toPseudofunctor.comp act') = G' →
      (F' ⋙ Stack.grothendieckPrecomp K' act') ⋙ Pseudofunctor.Grothendieck.forget act' =
        G' ⋙ K' := by
    intro C D E _ _ _ K' act' F' G' hF'
    subst hF'
    rfl
  have hwhisk : ∀ {C₁ C₂ C₃ : Type (u + 1)} [Category.{u} C₁] [Category.{u} C₂] [Category.{u} C₃]
      {P : C₂ ⥤ C₃} {G₁ : C₁ ⥤ C₃}
      (e : ((Functor.whiskeringRight C₁ C₂ C₃).obj P).Fiber G₁),
      e.val ⋙ P = G₁ :=
    fun e => e.property
  have hJf : J ⋙ Grothendieck.forget (Stack.schemeActionPoints G Q.X ⋙ Stack.discreteCat.{u, u}) =
      Grothendieck.pre (deloopedPresheaf H) (Over.forget R).op ⋙
        Grothendieck.map (Functor.whiskerRight σ (forget₂ GrpCat MonCat ⋙ MonCat.toCat)) := rfl
  have hJff : (J ⋙ f.val) ⋙ Pseudofunctor.Grothendieck.forget (K.toPseudofunctor.comp act) =
      Grothendieck.pre (deloopedPresheaf H) (Over.forget R).op ⋙
        Grothendieck.map (Functor.whiskerRight σ (forget₂ GrpCat MonCat ⋙ MonCat.toCat)) := by
    rw [Functor.assoc, hwhisk f, hJf]
  have hLfun : Lfun ⋙ Pseudofunctor.Grothendieck.forget act = fixedLabelsToAction τ R := by
    refine (hcomp_fg K act (J ⋙ f.val) _ hJff).trans ?_
    rw [hK, Functor.assoc, ← Grothendieck.map_comp_eq, ← Functor.whiskerRight_comp, hστ,
      fixedLabelsToAction_def]
  refine ⟨HomotopyFixedFiber.mk τ A₀ R Lfun hLfun, ?_⟩
  have h1 : (HomotopyFixedFiber.evaluate τ A₀ R).obj (HomotopyFixedFiber.mk τ A₀ R Lfun hLfun) =
      Lfun.obj (fixedLabelIdentity H R) := by
    rw [HomotopyFixedFiber.evaluate_eq_inclusion_comp]
    change ((HomotopyFixedFiber.inclusion τ A₀ R).obj
      (HomotopyFixedFiber.mk τ A₀ R Lfun hLfun)).obj (fixedLabelIdentity H R) = _
    rw [HomotopyFixedFiber.inclusion_obj_mk]
  rw [h1]
  let qG := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op R)
  let p : Stack.SchemeActionLabels G Q := ⟨qG, ⟨⟨bOver⟩⟩⟩
  have hJ_id : J.obj (fixedLabelIdentity H R) = p := by
    rw [fixedLabelIdentity_def]
    show (⟨qG, ⟨⟨𝟙 R ≫ bOver⟩⟩⟩ : Stack.SchemeActionLabels G Q) = ⟨qG, ⟨⟨bOver⟩⟩⟩
    rw [Category.id_comp]
  have h2 : Lfun.obj (fixedLabelIdentity H R) =
      (Stack.grothendieckPrecomp K act).obj (f.val.obj p) := by
    change (Stack.grothendieckPrecomp K act).obj (f.val.obj (J.obj (fixedLabelIdentity H R))) = _
    rw [hJ_id]
  rw [h2]
  let x := f.val.obj p
  have e : x.base = qG := Functor.congr_obj f.property p
  have hKq : K.obj qG = (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op R) := by
    rw [hK]; rfl
  have hcast : ∀ {C₁ C₂ : Cat.{u, u + 1}} (h : C₁ = C₂) (z : C₁),
      HEq ((eqToHom h).toFunctor.obj z) z := by
    intro C₁ C₂ h z
    subst h
    rfl
  refine (Pseudofunctor.Grothendieck.ext ((congrArg K.obj e).trans hKq).symm ?_).symm
  dsimp only [actionFiberInclusion, Stack.coherentEquivariantMap_at, Functor.comp_obj,
    Stack.grothendieckPrecomp]
  exact (hcast _ _).trans (hcast _ _)


/-- An equivariant map takes a strictly fixed scheme point to a point admitting a lift to the corresponding fixed stage. -/
theorem torusFixedStage_chartTransport
    {S : Scheme.{u}} {T : Grp (Over S)}
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (D : TorusFixedDiagram X A) (i : TorusReparametrizations T)
    (U : Scheme.{u})
    (t : (Stack.schemeStack U).toSchPseudofunctor.StrongTrans
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor)
    (O : S.Opens) (W : Over O.toScheme)
      (M : ModObj i.source.X (Over.mk (W.hom ≫ O.ι)))
      (f : Stack.CoherentEquivariantMaps i.source (A.restrictGroup (i.presheafIso.inv ≫ i.overTarget))
        { X := Over.mk (W.hom ≫ O.ι), mod := M })
      (p : (Stack.schemeStack W.left).toSchPseudofunctor.StrongTrans
        (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor)
    (hp : Nonempty ((p.app ⟨op W.left⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv _).symm (𝟙 W.left)) ≅
        SliceExtension.mk (F := X.val) (W.hom ≫ O.ι)
          (Stack.coherentEquivariantMap_at i.source (A.restrictGroup (i.presheafIso.inv ≫ i.overTarget))
            { X := Over.mk (W.hom ≫ O.ι), mod := M } _ (𝟙 _) f)))
    (V : Scheme.{u}) (a : V ⟶ U) (b : V ⟶ W.left)
    (hab : Nonempty ((t.app ⟨op V⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv _).symm a) ≅
        (p.app ⟨op V⟩).toFunctor.obj ((Pseudofunctor.ofPresheaf.objEquiv _).symm b))) :
    letI := M
    let Φ (V : Scheme.{u}) (a : V ⟶ U) :=
      ∃ w : (Stack.twoFibreProductStack (D.stageToOriginalOver i).left t).toSchPseudofunctor.obj
          ⟨op V⟩,
        (Pseudofunctor.ofPresheaf.objEquiv (op V)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (D.stageToOriginalOver i).left t).app
            ⟨op V⟩).toFunctor.obj w) : V ⟶ U) = a
    (∀ (L : Over S) (r : L ⟶ Over.mk (b ≫ W.hom ≫ O.ι)) (g : L ⟶ i.source.X),
      g • (r ≫ (Over.homMk b : Over.mk (b ≫ W.hom ≫ O.ι) ⟶ Over.mk (W.hom ≫ O.ι))) =
        r ≫ (Over.homMk b : Over.mk (b ≫ W.hom ≫ O.ι) ⟶ Over.mk (W.hom ≫ O.ι))) → Φ V a := by
  dsimp only
  intro hfix
  let Q : Mod (Over S) i.source.X := { X := Over.mk (W.hom ≫ O.ι), mod := M }
  let ρ : yonedaGrp.obj i.source ⟶ yonedaGrp.obj T := i.presheafIso.inv ≫ i.overTarget
  let R : Over S := Over.mk (b ≫ W.hom ≫ O.ι)
  let bOver : R ⟶ Q.X := Over.homMk b rfl
  -- Step 1-3: Lift the fixed point to HomotopyFixedFiber and identify its evaluation.
  have hRestrictAction : ∀ {C : Type (u + 1)} [Category.{u} C] {G H : Cᵒᵖ ⥤ GrpCat.{u}}
      (ρ' : H ⟶ G) {F' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
      (A' : CoherentGroupPresheafAction G F'),
      (A'.restrictGroup ρ').action =
        (Grothendieck.map (Functor.whiskerRight ρ'
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp A'.action :=
    by intro _ _ _ _ _ _ _; rfl
  refine (exists_homotopyFixedFiber_of_fixed_point A i.source i.presheafIso.hom ρ i.overTarget
      (Iso.hom_inv_id_assoc i.presheafIso i.overTarget)
      (Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) rfl
      Q (A.restrictGroup ρ) (hRestrictAction ρ A) f bOver hfix).elim fun yFix hEval => ?_
  let xB : X.val.obj ⟨op R⟩ :=
    Stack.coherentEquivariantMap_at i.source (A.restrictGroup ρ) Q R bOver f
  let xW : X.val.obj ⟨op Q.X⟩ :=
    Stack.coherentEquivariantMap_at i.source (A.restrictGroup ρ) Q Q.X (𝟙 Q.X) f
  -- Step 4: Pass through D.fiber_eq, ShrinkHoms.equivalence, D.evaluate, and ofSliceMap_comparison.
  let _ : (HomotopyFixedFiber.evaluate i.overTarget A R).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 R
  let _ : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A R) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A R)
  let Y := D.diagram.obj ⟨i⟩
  let yStage : Y.val.obj ⟨op R⟩ :=
    (eqToHom (D.fiber_eq i R).symm).toFunctor.obj
      ((ShrinkHoms.equivalence.{u} (HomotopyFixedFiber i.overTarget A R)).functor.obj yFix)
  have hStageEval : ((D.forget.leg i).hom.app ⟨op R⟩).toFunctor.obj yStage = xB := by
    apply actionFiberInclusion_obj_injective A R
    have hev := Functor.congr_obj (D.evaluate i R)
      ((ShrinkHoms.equivalence.{u} (HomotopyFixedFiber i.overTarget A R)).functor.obj yFix)
    exact hev.trans hEval
  let α := (stackUnderlying (Scheme.fppfTopology.over S)).map (D.forget.leg i)
  let z : (D.stageOver i).X.toSchPseudofunctor.obj ⟨op V⟩ :=
    SliceExtension.mk (F := Y.val) (b ≫ W.hom ≫ O.ι) yStage
  refine (Stack.StackOver.ofSliceMap_comparison Y.property.1 X.property.1
      Y.property.2 X.property.2 α).elim fun eComp heComp => ?_
  have hObjEq_gen : ∀ (F₁ F₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
      (α' : F₁ ⟶ F₂) {V' : Scheme.{u}} (g' : V' ⟶ S)
      (y' : F₁.obj ⟨op (Over.mk g')⟩) (x' : F₂.obj ⟨op (Over.mk g')⟩),
      (α'.app ⟨op (Over.mk g')⟩).toFunctor.obj y' = x' →
      (Pseudofunctor.CoGrothendieck.map α').obj
          ((Stack.sliceExtensionTotalComparison F₁).obj ⟨V', SliceExtension.mk (F := F₁) g' y'⟩) =
        (Stack.sliceExtensionTotalComparison F₂).obj ⟨V', SliceExtension.mk (F := F₂) g' x'⟩ := by
    intro F₁ F₂ α' V' g' y' x' hyx
    subst hyx
    rfl
  have hObjEq : (Pseudofunctor.CoGrothendieck.map α).obj
      ((Stack.sliceExtensionTotalComparison Y.val).obj ⟨V, z⟩) =
      (Stack.sliceExtensionTotalComparison X.val).obj
        ⟨V, SliceExtension.mk (F := X.val) (b ≫ W.hom ≫ O.ι) xB⟩ :=
    hObjEq_gen Y.val X.val α (b ≫ W.hom ≫ O.ι) yStage xB hStageEval
  have hStageIso' : Nonempty
      ((((Stack.StackOver.ofSliceMap Y.property.1 X.property.1 Y.property.2 X.property.2 α).left.app
        ⟨op V⟩).toFunctor.obj z) ≅
        SliceExtension.mk (F := X.val) (b ≫ W.hom ≫ O.ι) xB) :=
    Stack.ofSlice_iso_fiber_of_total_eq Y.property.1 X.property.1 Y.property.2 X.property.2 α
      (Stack.StackOver.ofSliceMap Y.property.1 X.property.1 Y.property.2 X.property.2 α)
      eComp heComp z (b ≫ W.hom ≫ O.ι) xB hObjEq
  have hStageIso : Nonempty
      ((((D.stageToOriginalOver i).left.app ⟨op V⟩).toFunctor.obj z) ≅
        SliceExtension.mk (F := X.val) (b ≫ W.hom ≫ O.ι) xB) := by
    rw [D.stageToOriginalOver_eq i]
    exact hStageIso'
  refine hStageIso.elim fun isoStage => ?_
  refine (coherentEquivariantMap_at_pullback_iso i.source (A.restrictGroup ρ) Q f bOver (𝟙 Q.X)
      (X.property.1 (op R))).elim fun isoPull => ?_
  have isoPull' : (X.val.map ⟨bOver.op⟩).toFunctor.obj xW ≅ xB :=
    isoPull ≪≫ eqToIso (congrArg
      (fun s => Stack.coherentEquivariantMap_at i.source (A.restrictGroup ρ) Q R s f)
      (Category.comp_id bOver))
  let isoSlicePull : SliceExtension.mk (F := X.val) (b ≫ W.hom ≫ O.ι)
      ((X.val.map ⟨bOver.op⟩).toFunctor.obj xW) ≅
      SliceExtension.mk (F := X.val) (b ≫ W.hom ≫ O.ι) xB :=
    (Stack.inclFibre (F := X.val) V (b ≫ W.hom ≫ O.ι)).mapIso isoPull'
  refine hp.elim fun isoHp => ?_
  refine hab.elim fun isoHab => ?_
  have hPullMk_gen : ∀ (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
      {V' W' : Scheme.{u}} (b' : V' ⟶ W') (g' : W' ⟶ S) (x' : F.obj ⟨op (Over.mk g')⟩),
      ((sliceExtension F).map ⟨b'.op⟩).toFunctor.obj (SliceExtension.mk (F := F) g' x') =
        SliceExtension.mk (F := F) (b' ≫ g')
          ((F.map ⟨(Over.homMk b' rfl : Over.mk (b' ≫ g') ⟶ Over.mk g').op⟩).toFunctor.obj x') :=
    fun _ _ _ _ _ _ => rfl
  have hPullMk :
      ((Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor.map
        ⟨b.op⟩).toFunctor.obj (SliceExtension.mk (F := X.val) (W.hom ≫ O.ι) xW) =
      SliceExtension.mk (F := X.val) (b ≫ W.hom ≫ O.ι)
        ((X.val.map ⟨bOver.op⟩).toFunctor.obj xW) :=
    hPullMk_gen X.val b (W.hom ≫ O.ι) xW
  have hIdB :
      ((Stack.schemeStack W.left).toSchPseudofunctor.map ⟨b.op⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (op W.left)).symm (𝟙 W.left)) =
      (Pseudofunctor.ofPresheaf.objEquiv (op V)).symm b := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
    erw [Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj]
  let isoNat :
      ((Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor.map
        ⟨b.op⟩).toFunctor.obj
          ((p.app ⟨op W.left⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv (op W.left)).symm (𝟙 W.left))) ≅
      (p.app ⟨op V⟩).toFunctor.obj ((Pseudofunctor.ofPresheaf.objEquiv (op V)).symm b) :=
    (Cat.Hom.toNatIso (p.naturality ⟨b.op⟩).symm).app
        ((Pseudofunctor.ofPresheaf.objEquiv (op W.left)).symm (𝟙 W.left)) ≪≫
      eqToIso (congrArg (p.app ⟨op V⟩).toFunctor.obj hIdB)
  let isoFull :
      ((D.stageToOriginalOver i).left.app ⟨op V⟩).toFunctor.obj z ≅
      (t.app ⟨op V⟩).toFunctor.obj ((Pseudofunctor.ofPresheaf.objEquiv (op V)).symm a) :=
    isoStage ≪≫
      isoSlicePull.symm ≪≫
      eqToIso hPullMk.symm ≪≫
      (((Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor.map
        ⟨b.op⟩).toFunctor.mapIso isoHp).symm ≪≫
      isoNat ≪≫
      isoHab.symm
  refine ⟨⟨z, (Pseudofunctor.ofPresheaf.objEquiv (op V)).symm a, isoFull⟩, ?_⟩
  erw [TauCeti.Stack.twoFiberProduct.snd_app_toFunctor]
  exact (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj U) (op V)).apply_symm_apply a

end HodgeAtoms
