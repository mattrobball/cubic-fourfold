module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedFunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedPullbackIso
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.functorToPseudofunctor_comp_mapId_hom
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.functorToPseudofunctor_comp_mapComp_hom

/-!
# Equivariant curve-forgetting strong transformation witness

Constructs the equivariant forgetful strong transformation from the degree-`β` postcomposition
action on genus-zero `n`-marked stable maps to the trivial action on the prestable-curve stack,
together with its component and naturality comparison formulas against `degreeForgetfulMorphism`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The component functor at a Grothendieck label of the equivariant curve-forgetting strong
transformation: forget the target map, remember the marked curve family, and shrink hom-sets. -/
def stableMapLabelledCurveForgettingApp (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (a : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T)))) :
    letI := degreeStableMapProperty_isClosed Y n β
    (degreeStableMapCoherentAction Y T hT n β).action.obj a ⟶
      (trivialCoherentAction (yonedaGrp.obj T)
        (prestableCurveStack n (Spec (CommRingCat.of ℂ)))).action.obj a :=
  (((ObjectProperty.lift _
      ((show (degreeStableMapCoherentAction Y T hT n β).action.obj a ⥤
          (markedMapActionPseudofunctor (TargetPresheafAction.ofModObj T Y.over) n).obj a
         from ObjectProperty.ι _) ⋙
        (ObjectProperty.ι _ ⋙ PrestableMap.toCurve ⋙
          MarkedCurveFamily.ofPointedFunctor a.as.base.unop.left n).core)
    (fun F => MarkedCurveFamily.ofPointed_genusZero F.obj.of.property)) ⋙
    ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj
      ⟨(Over.forget (Spec (CommRingCat.of ℂ))).op.obj
        ((Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).obj a.as)⟩))).toCatHom

set_option backward.isDefEq.respectTransparency false in
/-- The naturality isomorphism along a Grothendieck arrow of the equivariant curve-forgetting
strong transformation, given by the pointed-family pullback comparison. -/
def stableMapLabelledCurveForgettingNaturality (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {a b : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T)))} (f : a ⟶ b) :
    letI := degreeStableMapProperty_isClosed Y n β
    (degreeStableMapCoherentAction Y T hT n β).action.map f ≫
        stableMapLabelledCurveForgettingApp Y T hT n β b ≅
      stableMapLabelledCurveForgettingApp Y T hT n β a ≫
        (trivialCoherentAction (yonedaGrp.obj T)
          (prestableCurveStack n (Spec (CommRingCat.of ℂ)))).action.map f :=
  Cat.Hom.isoMk (NatIso.ofComponents
    (fun X => (ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj
        ⟨(Over.forget (Spec (CommRingCat.of ℂ))).op.obj
          ((Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).obj b.as)⟩)).mapIso
      (ObjectProperty.isoMk _
        (Core.isoMk
          (MarkedCurveFamily.ofPointedPullbackIso f.as.base.unop.left
            X.obj.of.obj.curve))))
    (by
      intro X X' φ
      have hPullNat : ∀ {T₁ T₂ : Scheme.{0}} (a' : T₂ ⟶ T₁)
          {F G : PointedPrestableFamily T₁ n} (ψ : F ⟶ G),
          (MarkedCurveFamily.ofPointedFunctor T₂ n).map (PointedPrestableFamily.pullbackMap a' ψ) ≫
              (MarkedCurveFamily.ofPointedPullbackIso a' G).hom =
            (MarkedCurveFamily.ofPointedPullbackIso a' F).hom ≫
              (MarkedCurveFamily.pullbackFunctor a' n).map
                ((MarkedCurveFamily.ofPointedFunctor T₁ n).map ψ) := by
        intro T₁ T₂ a' F G ψ
        apply MarkedCurveFamily.hom_ext
        simp only [MarkedCurveFamily.comp_left_hom]
        change yoneda.map (PointedPrestableFamily.pullbackMap a' ψ).hom ≫
            (PreservesPullback.iso yoneda G.toBase a').hom =
          (PreservesPullback.iso yoneda F.toBase a').hom ≫
            pullback.map (yoneda.map F.toBase) (yoneda.map a') (yoneda.map G.toBase)
              (yoneda.map a') (yoneda.map ψ.hom) (𝟙 _) (𝟙 _)
              (by simp only [Category.comp_id, ← yoneda.map_comp, ψ.hom_comp_toBase]) (by simp)
        apply pullback.hom_ext
        · simp only [Category.assoc, PreservesPullback.iso_hom_fst, pullback.map,
            pullback.lift_fst, PreservesPullback.iso_hom_fst_assoc,
            ← yoneda.map_comp, PointedPrestableFamily.pullbackMap_hom]
        · simp only [Category.assoc, PreservesPullback.iso_hom_snd, pullback.map,
            pullback.lift_snd, Category.comp_id, ← yoneda.map_comp,
            PointedPrestableFamily.pullbackMap_hom]
      apply (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
        ⟨(Over.forget (Spec (CommRingCat.of ℂ))).op.obj
          ((Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).obj b.as)⟩)).map_injective
      simp only [stableMapLabelledCurveForgettingApp, Functor.toCatHom_toFunctor, Functor.map_comp]
      dsimp only [trivialCoherentAction, Pseudofunctor.comp, Functor.toPseudofunctor,
        CategoryTheory.pseudofunctorOfIsLocallyDiscrete, PrelaxFunctor.comp,
        PrelaxFunctorStruct.comp, Prefunctor.comp, prestableCurveStack, markedCurveStack,
        Pseudofunctor.shrinkHoms]
      simp only [Functor.toCatHom_toFunctor, Functor.comp_map,
        Functor.mapIso_hom, shrinkHoms_inverse_map_functor_map]
      apply ObjectProperty.hom_ext
      apply Core.hom_ext
      change (MarkedCurveFamily.ofPointedFunctor _ _).map
          (((markedMapActPull (TargetPresheafAction.ofModObj T Y.over) n f.as).map φ.hom).iso.hom.hom.curve) ≫ _ = _
      have hCurve : ((markedMapActPull (TargetPresheafAction.ofModObj T Y.over) n f.as).map φ.hom).iso.hom.hom.curve =
          PointedPrestableFamily.pullbackMap f.as.base.unop.left φ.hom.iso.hom.hom.curve :=
        markedMapActPull_map_curve _ _ _ _
      rw [hCurve]
      exact hPullNat f.as.base.unop.left φ.hom.iso.hom.hom.curve))

set_option backward.isDefEq.respectTransparency false in
/-- The unit coherence law for the equivariant curve-forgetting strong transformation witness. -/
theorem stableMapLabelledCurveForgettingWitness_id (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (a : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T)))) :
    letI := degreeStableMapProperty_isClosed Y n β
    (stableMapLabelledCurveForgettingNaturality Y T hT n β (𝟙 a)).hom ≫
        stableMapLabelledCurveForgettingApp Y T hT n β a ◁
          ((trivialCoherentAction (yonedaGrp.obj T)
            (prestableCurveStack n (Spec (CommRingCat.of ℂ)))).action.mapId a).hom =
      ((degreeStableMapCoherentAction Y T hT n β).action.mapId a).hom ▷
          stableMapLabelledCurveForgettingApp Y T hT n β a ≫
        (λ_ (stableMapLabelledCurveForgettingApp Y T hT n β a)).hom ≫
        (ρ_ (stableMapLabelledCurveForgettingApp Y T hT n β a)).inv := by
  let := degreeStableMapProperty_isClosed Y n β
  apply Cat.Hom₂.ext
  ext X
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, eqToHom_refl, Category.comp_id,
    stableMapLabelledCurveForgettingNaturality, Cat.Hom.isoMk_hom,
    NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app]
  apply (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
    ⟨(Over.forget (Spec (CommRingCat.of ℂ))).op.obj
      ((Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).obj a.as)⟩)).map_injective
  have hBId : ((trivialCoherentAction (yonedaGrp.obj T)
        (prestableCurveStack n (Spec (CommRingCat.of ℂ)))).action.mapId a).hom =
      eqToHom (congrArg (prestableCurveStack n (Spec (CommRingCat.of ℂ))).map
        (congrArg Quiver.Hom.toLoc
          ((Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).map_id a.as))) ≫
      ((prestableCurveStack n (Spec (CommRingCat.of ℂ))).mapId
        ⟨(Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).obj a.as⟩).hom :=
    functorToPseudofunctor_comp_mapId_hom _ (prestableCurveStack n (Spec (CommRingCat.of ℂ))) a
  have hMId : ((prestableCurveStack n (Spec (CommRingCat.of ℂ))).mapId
        ⟨(Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).obj a.as⟩).hom =
      eqToHom (congrArg (Pseudofunctor.shrinkHoms (markedCurveFamilies n)).map
        (congrArg Quiver.Hom.toLoc ((Over.forget (Spec (CommRingCat.of ℂ))).op.map_id a.as.base))) ≫
      ((Pseudofunctor.shrinkHoms (markedCurveFamilies n)).mapId
        ⟨(Over.forget (Spec (CommRingCat.of ℂ))).op.obj a.as.base⟩).hom :=
    functorToPseudofunctor_comp_mapId_hom (Over.forget (Spec (CommRingCat.of ℂ))).op
      (markedCurveStack n) _
  rw [hBId, hMId]
  simp only [stableMapLabelledCurveForgettingApp, Functor.toCatHom_toFunctor, eqToHom_refl,
    Functor.map_comp, Functor.comp_map, Functor.mapIso_hom,
    shrinkHoms_inverse_map_functor_map, Cat.Hom.comp_toFunctor, Category.id_comp]
  iterate 3 (try erw [shrinkHoms_inverse_map_functor_map])
  apply ObjectProperty.hom_ext
  apply Core.hom_ext
  apply MarkedCurveFamily.hom_ext
  let C := X.obj.of.obj.curve
  let X₀ := MarkedCurveFamily.ofPointed C
  change ((MarkedCurveFamily.ofPointedPullbackIso (𝟙 _) C).hom ≫
      (MarkedCurveFamily.pullbackIdIso _ n).hom.app X₀).1.left.hom =
    yoneda.map (((markedMapActPullId (TargetPresheafAction.ofModObj T Y.over) n a.as).hom.app
      X.obj).iso.hom.hom.curve.hom)
  change (PreservesPullback.iso yoneda C.toBase (𝟙 _)).hom ≫
      pullback.fst (yoneda.map C.toBase) (yoneda.map (𝟙 _)) =
    yoneda.map (((markedMapActPullId (TargetPresheafAction.ofModObj T Y.over) n a.as).hom.app
      X.obj).iso.hom.hom.curve.hom)
  rw [PreservesPullback.iso_hom_fst]
  congr 1
  simp only [markedMapActPullId, NatIso.ofComponents_hom_app, Core.isoMk_hom_iso]
  erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
  exact (PointedPrestableFamily.pullbackIdIso_hom_hom C).symm

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the pointed-family pullback comparison with composition of base arrows on the
underlying presheaf morphisms. -/
theorem ofPointedPullback_comp {T₁ T₂ T₃ : Scheme.{0}} {n : ℕ}
    (a' : T₂ ⟶ T₁) (b' : T₃ ⟶ T₂) (C : PointedPrestableFamily T₁ n) :
    ((MarkedCurveFamily.ofPointedPullbackIso (b' ≫ a') C).hom ≫
        (MarkedCurveFamily.pullbackCompIso a' b' n).hom.app (MarkedCurveFamily.ofPointed C)).1.left.hom =
      (((MarkedCurveFamily.ofPointedFunctor T₃ n).map (C.pullbackCompIso a' b').inv) ≫
        (MarkedCurveFamily.ofPointedPullbackIso b' (C.pullback a')).hom ≫
        (MarkedCurveFamily.pullbackFunctor b' n).map
          (MarkedCurveFamily.ofPointedPullbackIso a' C).hom).1.left.hom := by
  let p := C.toBase
  let yp := yoneda.map p
  let ya := yoneda.map a'
  let yb := yoneda.map b'
  let yab := yoneda.map (b' ≫ a')
  change (PreservesPullback.iso yoneda p (b' ≫ a')).hom ≫
      pullback.lift
        (pullback.lift (pullback.fst yp yab) (pullback.snd yp yab ≫ yb)
          (by
            rw [pullback.condition]
            exact (congrArg (pullback.snd yp yab ≫ ·) (yoneda.map_comp b' a')).trans
              (Category.assoc _ _ _).symm))
        (pullback.snd yp yab) (pullback.lift_snd _ _ _) =
    yoneda.map (C.pullbackCompIso a' b').inv.hom ≫
      (PreservesPullback.iso yoneda (pullback.snd p a') b').hom ≫
      pullback.map (yoneda.map (pullback.snd p a')) yb (pullback.snd yp ya) yb
        (PreservesPullback.iso yoneda p a').hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, PreservesPullback.iso_hom_snd]) (by simp)
  rw [PointedPrestableFamily.pullbackCompIso_inv_hom]
  dsimp only [p, yp, ya, yb, yab]
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.map, pullback.lift_fst,
        PreservesPullback.iso_hom_fst_assoc, PreservesPullback.iso_hom_fst,
        ← yoneda.map_comp, pullbackLeftPullbackSndIso_inv_fst]
    · simp only [Category.assoc, pullback.map, pullback.lift_fst,
        pullback.lift_snd, PreservesPullback.iso_hom_snd, PreservesPullback.iso_hom_snd_assoc,
        PreservesPullback.iso_hom_fst_assoc, ← yoneda.map_comp,
        pullbackLeftPullbackSndIso_inv_fst_snd]
  · simp only [Category.assoc, pullback.map, pullback.lift_snd,
      PreservesPullback.iso_hom_snd, Category.comp_id, ← yoneda.map_comp,
      pullbackLeftPullbackSndIso_inv_snd_snd]

set_option backward.isDefEq.respectTransparency false in
/-- The composition coherence law for the equivariant curve-forgetting strong transformation
witness. -/
theorem stableMapLabelledCurveForgettingWitness_comp (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {a b c : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T)))}
    (f : a ⟶ b) (g : b ⟶ c) :
    letI := degreeStableMapProperty_isClosed Y n β
    (stableMapLabelledCurveForgettingNaturality Y T hT n β (f ≫ g)).hom ≫
        stableMapLabelledCurveForgettingApp Y T hT n β a ◁
          ((trivialCoherentAction (yonedaGrp.obj T)
            (prestableCurveStack n (Spec (CommRingCat.of ℂ)))).action.mapComp f g).hom =
      ((degreeStableMapCoherentAction Y T hT n β).action.mapComp f g).hom ▷
          stableMapLabelledCurveForgettingApp Y T hT n β c ≫
        (α_ _ _ _).hom ≫
        (degreeStableMapCoherentAction Y T hT n β).action.map f ◁
          (stableMapLabelledCurveForgettingNaturality Y T hT n β g).hom ≫
        (α_ _ _ _).inv ≫
        (stableMapLabelledCurveForgettingNaturality Y T hT n β f).hom ▷
          (trivialCoherentAction (yonedaGrp.obj T)
            (prestableCurveStack n (Spec (CommRingCat.of ℂ)))).action.map g ≫
        (α_ _ _ _).hom := by
  let := degreeStableMapProperty_isClosed Y n β
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext X
  apply (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
    ⟨(Over.forget (Spec (CommRingCat.of ℂ))).op.obj
      ((Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).obj c.as)⟩)).map_injective
  dsimp only [trivialCoherentAction]
  rw [functorToPseudofunctor_comp_mapComp_hom
    (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T)))
    (prestableCurveStack n (Spec (CommRingCat.of ℂ)))]
  dsimp only [prestableCurveStack]
  rw [functorToPseudofunctor_comp_mapComp_hom
    (Over.forget (Spec (CommRingCat.of ℂ))).op (markedCurveStack n)]
  simp only [stableMapLabelledCurveForgettingApp, stableMapLabelledCurveForgettingNaturality,
    Functor.toCatHom_toFunctor, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_app, Cat.associator_inv_app, eqToHom_refl,
    Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app,
    Functor.map_comp, Functor.comp_map, Functor.mapIso_hom,
    shrinkHoms_inverse_map_functor_map, Cat.Hom.comp_toFunctor,
    Category.id_comp, Category.comp_id]
  dsimp only [Grothendieck.forget_obj, Grothendieck.forget_map,
    trivialCoherentAction, Pseudofunctor.comp, Functor.toPseudofunctor,
    CategoryTheory.pseudofunctorOfIsLocallyDiscrete, PrelaxFunctor.comp,
    PrelaxFunctorStruct.comp, Prefunctor.comp, prestableCurveStack, markedCurveStack,
    Pseudofunctor.shrinkHoms]
  simp only [Functor.toCatHom_toFunctor, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
    NatIso.ofComponents_hom_app, Functor.comp_map, Functor.mapIso_hom,
    shrinkHoms_inverse_map_functor_map]
  apply ObjectProperty.hom_ext
  apply Core.hom_ext
  apply MarkedCurveFamily.hom_ext
  let C := X.obj.of.obj.curve
  let X₀ := MarkedCurveFamily.ofPointed C
  let a' := f.as.base.unop.left
  let b' := g.as.base.unop.left
  change ((MarkedCurveFamily.ofPointedPullbackIso (b' ≫ a') C).hom ≫
      (MarkedCurveFamily.pullbackCompIso a' b' n).hom.app X₀).1.left.hom =
    (((MarkedCurveFamily.ofPointedFunctor _ n).map
        (((markedMapActPullComp (TargetPresheafAction.ofModObj T Y.over) n f.as g.as).hom.app
          X.obj).iso.hom.hom.curve)) ≫
      (MarkedCurveFamily.ofPointedPullbackIso b' (C.pullback a')).hom ≫
      (MarkedCurveFamily.pullbackFunctor b' n).map
        (MarkedCurveFamily.ofPointedPullbackIso a' C).hom).1.left.hom
  have hCurve : ((markedMapActPullComp (TargetPresheafAction.ofModObj T Y.over) n f.as g.as).hom.app
      X.obj).iso.hom.hom.curve = (C.pullbackCompIso a' b').inv := by
    simp only [markedMapActPullComp, NatIso.ofComponents_hom_app, Core.isoMk_hom_iso]
    erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
    rfl
  rw [hCurve]
  exact ofPointedPullback_comp a' b' C

set_option backward.isDefEq.respectTransparency false in
/-- The equivariant forgetful strong transformation from the degree-`β` stable-map postcomposition
action to the trivial action on the prestable-curve stack. -/
def stableMapLabelledCurveForgettingWitness (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    (degreeStableMapCoherentAction Y T hT n β).action ⟶
      (trivialCoherentAction (yonedaGrp.obj T)
        (prestableCurveStack n (Spec (CommRingCat.of ℂ)))).action where
  app := stableMapLabelledCurveForgettingApp Y T hT n β
  naturality := stableMapLabelledCurveForgettingNaturality Y T hT n β
  naturality_naturality := by
    intro a b f g θ
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    obtain rfl : θ = 𝟙 f := Subsingleton.elim _ _
    simp
  naturality_id := stableMapLabelledCurveForgettingWitness_id Y T hT n β
  naturality_comp := stableMapLabelledCurveForgettingWitness_comp Y T hT n β

set_option backward.isDefEq.respectTransparency false in
/-- After transporting through `ULiftHom` and `markedCurveStackLiftToFamilies`, the component
functor of `stableMapLabelledCurveForgettingWitness` agrees with `degreeForgetfulMorphism`. -/
theorem stableMapLabelledCurveForgettingWitness_app_toFunctor
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (a : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T)))) :
    letI := degreeStableMapProperty_isClosed Y n β
    let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    let d₀ : (degreeStableMapCoherentAction Y T hT n β).action ⟶
        π.comp (prestableCurveStack n (Spec (CommRingCat.of ℂ))) :=
      stableMapLabelledCurveForgettingWitness Y T hT n β
    ((ULiftHom.down :
          ULiftHom.{1} ((degreeStableMapCoherentAction Y T hT n β).action.obj a) ⥤
            (degreeStableMapCoherentAction Y T hT n β).action.obj a) ⋙
        (d₀.app a).toFunctor ⋙
        (ULiftHom.up :
          (prestableCurveStack n (Spec (CommRingCat.of ℂ))).obj (π.obj a) ⥤
            ULiftHom.{1} ((prestableCurveStack n (Spec (CommRingCat.of ℂ))).obj (π.obj a))) ⋙
        ((markedCurveStackLiftToFamilies n (Spec (CommRingCat.of ℂ))).app (π.obj a)).toFunctor) ≍
      ((degreeForgetfulMorphism Y n β).app ⟨a.as.base⟩).toFunctor := by
  let := degreeStableMapProperty_isClosed Y n β
  refine heq_of_eq ?_
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
  simp only [Functor.comp_map, markedCurveStackLiftToFamilies, markedCurveStackLiftToFamiliesApp,
    Functor.toCatHom_toFunctor, ULiftHom.up_map_down, ULiftHom.down_map,
    stableMapLabelledCurveForgettingWitness, stableMapLabelledCurveForgettingApp,
    eqToHom_refl, Category.comp_id, Category.id_comp]
  let C := (markedCurveFamilies.{0} n).obj
    ⟨(Over.forget (Spec (CommRingCat.of ℂ))).op.obj
      ((Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).obj a.as)⟩
  change (ShrinkHoms.inverse C).map ((ShrinkHoms.functor C).map _) = _
  rw [shrinkHoms_inverse_map_functor_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- After applying `ShrinkHoms.inverse`, the forward naturality component of
`stableMapLabelledCurveForgettingWitness` agrees with that of `degreeForgetfulMorphism`. -/
theorem stableMapLabelledCurveForgettingWitness_naturality_app
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {a b : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T)))} (f : a ⟶ b)
    (ξ : ((degreeStableMapCoherentAction Y T hT n β).action.comp catULift.{1}).obj a) :
    letI := degreeStableMapProperty_isClosed Y n β
    let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    let d₀ : (degreeStableMapCoherentAction Y T hT n β).action ⟶
        π.comp (prestableCurveStack n (Spec (CommRingCat.of ℂ))) :=
      stableMapLabelledCurveForgettingWitness Y T hT n β
    let R : (prestableCurveStack n (Spec (CommRingCat.of ℂ))).obj (π.obj b) ⥤
        ((Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor.comp
          (markedCurveFamilies.{0} n)).obj (π.obj b) :=
      ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
        ⟨(Over.forget (Spec (CommRingCat.of ℂ))).op.obj (π.obj b).as⟩)
    R.map ((d₀.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{1, 1} ξ)) ≍
      ((degreeForgetfulMorphism Y n β).naturality (π.map f)).hom.toNatTrans.app ξ := by
  let := degreeStableMapProperty_isClosed Y n β
  refine heq_of_eq ?_
  change (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
        ⟨(Over.forget (Spec (CommRingCat.of ℂ))).op.obj
          ((Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).obj b.as)⟩)).map
      (((stableMapLabelledCurveForgettingWitness Y T hT n β).naturality f).hom.toNatTrans.app
        (ULiftHom.objDown.{1, 1} ξ)) =
    ((degreeForgetfulMorphism Y n β).naturality
      ((Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.map f)).hom.toNatTrans.app ξ
  simp only [stableMapLabelledCurveForgettingWitness, stableMapLabelledCurveForgettingNaturality,
    Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app,
    Functor.mapIso_hom, shrinkHoms_inverse_map_functor_map]
  rfl

end HodgeAtoms
