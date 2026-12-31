module
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapMixedProjectionTest
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.torusStableMapPostcompositionAction_2
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.stable_map_universal_square_mono_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot
public import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.natural.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapRelativeMixedDescent
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapEquivariantRankStabilization
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.zariskiSections_of_splitTorusTorsor
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapAbsoluteArrowWithProperty

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_natural
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapRelativeEquivariantInputs
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.equivariantRelativeArrows
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapAbsoluteSquareMarkedInclusion
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_source_choice.api
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open scoped MonoidalCategory MonObj
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Choose the theory, its property and its equivariant projection on a common universal square. -/
theorem bigJFixed_markedChoice 
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β)
    (hS : IsAlgebraicStack (schemeStack (Spec (.of ℂ))))
    (Q : let S := Spec (CommRingCat.of ℂ)
         let M := stableMapDMRealization Y n β
         let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
         let hM := (stableMapDMRealization_properties.{0} Y n β).2.2.2.1
         let hGX := groupSchemeActionProduct_isDeligneMumford T M hM
         let hGY := (groupSchemeActionProduct_isDeligneMumford T base
           (schemeStack_isDeligneMumford S)).isAlgebraicStack
         ∀ (a : DmStackGroupAction (G := T.X) base.X base.toBase)
           (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act.descendedAction a),
           EquivariantPerfectObstructionTheory (X := M) (Y := base) m hM hS hGX hGY
             (inferInstance : Flat T.X.hom) → Prop)
    (hin : stableMapRelativeEquivariantInputs Y T hT n β act hS Q) :
    let S := Spec (CommRingCat.of ℂ)
    let M := stableMapDMRealization Y n β
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hM := (stableMapDMRealization_properties.{0} Y n β).2.2.2.1
    let hGX := groupSchemeActionProduct_isDeligneMumford T M hM
    let hGY := (groupSchemeActionProduct_isDeligneMumford T base
      (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let transport {f f' : StackInGroupoids.Hom M.X (schemeStack S)}
        (eqn : f = f') (P : RelativeDmCotangentPresentation f) :
        (eqn ▸ P : RelativeDmCotangentPresentation f').cotangentObject hM hS =
          P.cotangentObject hM hS := by cases eqn; rfl
    let mark := fun {a : DmStackGroupAction (G := T.X) base.X base.toBase}
        {m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act.descendedAction a}
        (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m hM hS hGX hGY
          (inferInstance : Flat T.X.hom)) {_B _C : StackInGroupoids.{0}}
        (g : StackInGroupoids.Hom M.X _B) (q : StackInGroupoids.Hom _C _B) =>
      letI := degreeStableMapProperty_isClosed Y n β
      ∃ (D : StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3)
          M g q (TauCeti.Stack.twoFiberProduct.fst g q) (TauCeti.Stack.twoFiberProduct.snd g q)
          (twoFibreProductComm g q)
          (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β g q h F))
        (hf : M.toBase = g.vcomp D.b)
        (pF : RelativeDmCotangentPresentation M.toBase)
        (trans : StackCotangentTransitivityForComposite g D.b D.hM D.hB hS
          D.pot.presentation (hf ▸ pF))
        (abs : StableMapAbsoluteObstructionTheory g D.b M.toBase hf D.hM D.hB hS D.pot pF trans)
        (marked : E.underlying.presentation = pF)
        (j : E.E ≅ abs.homotopyFiber.fiber)
        (dE : EquivariantActionGroupoidDescent S (T).X hM act.descendedAction (DerivedCategory.Q.obj D.pot.resolution)
          hGX (smallEtaleHasDerivedCategory _) E.linearization.hTriple (smallEtaleHasDerivedCategory _)),
        HEq D.b (sliceToBase (prestableCurveStack n S)) ∧
        pF.base = schemeStackSmoothAtlas S ∧
        E.underlying.morphism ≫ eqToHom (congrArg (fun A : RelativeDmCotangentPresentation M.toBase =>
          A.cotangentObject hM hS) marked) = j.hom ≫ abs.morphism ≫ eqToHom (transport hf pF) ∧
        IsEquivariantDerivedHom hM act.descendedAction E.sourceDescent dE (j.hom ≫ abs.homotopyFiber.inclusion)
    ∃ (a : DmStackGroupAction (G := T.X) base.X base.toBase)
      (_ : a.smul = groupSchemeActionProjectionPseudofunctor T.X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act.descendedAction a)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m hM hS hGX hGY
        (inferInstance : Flat T.X.hom)),
      IsStableMapAbsoluteObstructionArrow Y n β (M := M) hM hS E.underlying ∧ Q a m E ∧
        stableMapUniversalSquareWith Y n β (some (fun {_ _} => mark E)) := by
  intro S M base hM hGX hGY transport mark
  let W := Σ a : DmStackGroupAction (G := T.X) base.X base.toBase,
    Σ m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act.descendedAction a,
    Σ pot : EquivariantPerfectObstructionTheory (X := M) (Y := base) m hM hS hGX hGY
      (inferInstance : Flat T.X.hom), PLift (a.smul = groupSchemeActionProjectionPseudofunctor T.X base ∧ Q a m pot)
  have h : ∃ w : W, stableMapUniversalSquareWith Y n β (some (fun {_ _} => mark w.2.2.1)) := by
    unfold stableMapRelativeEquivariantInputs at hin
    refine stableMapUniversalSquareWith_exists_extra_of_imp (α := W)
      (Q := fun w {_ _} => mark w.2.2.1) hin ?_
    intro B C g q hex
    obtain ⟨D, hb, hall⟩ := hex
    obtain ⟨hf, pF, hat, ⟨trans⟩⟩ := bigJFixed_marked_atlas Y n β hS g q D hb
    obtain ⟨a, ha, m, hT₃, dE, dL, hφ, hr, test⟩ := hall hf pF trans
    obtain ⟨abs, pot, marked, j, hj, hi⟩ :=
      stableMapAbsoluteSquareMarkedInclusion Y T hT n β act g D.b hf D.hM D.hB hS D.pot pF
        trans D.hB_dim a m hGX hGY (transport hf pF) hT₃ dE dL hφ hr
    exact ⟨⟨a, m, pot, ⟨ha, test abs pot marked j hj hi⟩⟩,
      D, hf, pF, trans, abs, marked, j, dE, hb, hat, hj, hi⟩
  obtain ⟨w, hw⟩ := h
  refine ⟨w.1, w.2.2.2.down.1, w.2.1, w.2.2.1, ?_, w.2.2.2.down.2, hw⟩
  suffices h : ∃ _ : Unit, IsStableMapAbsoluteObstructionArrow Y n β (M := M) hM hS w.2.2.1.underlying by
    obtain ⟨_, h⟩ := h
    exact h
  refine stableMapAbsoluteArrow_of_marking Y n β hM hS (fun _ : Unit => w.2.2.1.underlying) ?_
  refine stableMapUniversalSquareWith_mono_slice Y n β ?_ hw
  intro hBG hBS hCG hCS g q _ _ hex
  obtain ⟨D, hf, pF, trans, abs, marked, j, _, hb, _, hj, _⟩ := hex
  exact ⟨D, hf, pF, trans, abs, (), marked, j, hb, hj⟩

/-- Choose a natural obstruction theory of constant ranks retaining the equivariant projection on its original stable-map square. -/
theorem bigJFixed_markedNatural 
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (r : ℕ) (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S := Spec (CommRingCat.of ℂ)
    let T' := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let hT' : IsSplitTorusOver T' := ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    letI : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β ρ
    let M := X.toStackOver
    let act : DmStackGroupAction (G := T'.X) M.X M.toBase :=
      (torusStableMapPostcompositionAction Y T' hT' n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T' M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T' base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    ∃ (actS : DmStackGroupAction (G := T'.X) base.X base.toBase)
      (_hs : actS.smul = groupSchemeActionProjectionPseudofunctor T'.X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS (inferInstance : Flat T'.X.hom))
      (r₁ r₀ : ℕ), E.underlying.HasRanks r₁ r₀ ∧
        IsMarkedNaturalStableMapObstructionTheory Y T hT ρ n β E := by
  intro S T' hT' X M act base hS hGX hGS
  let : Smooth T'.X.hom := splitTorus_smooth (k := ℂ) r
  let : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
  obtain ⟨a, ha, m, E, hE, test, proj⟩ :=
    bigJFixed_marked_source_choice Y T hT r ρ n β
  obtain ⟨E', i, k, ranks, habs, e, marked, hi, he⟩ :=
    stableMapEquivariantRankStabilization Y T hT r ρ n β a ha m E hE
  refine ⟨a, ha, m, E', i, k, ranks, ?_, ?_⟩
  · exact stableMapNatural_of_absolute Y T hT r ρ n β a ha m E' i k ranks habs
      (fun j p => zariskiSections_of_splitTorusTorsor r j _ p)
      (test E' e marked hi he)
  · intro M₀ hM hG transport'
    refine stableMapUniversalSquareWith_mono_slice Y n β ?_ proj
    intro hBG hBS hCG hCS g q _ _ hex
    obtain ⟨D,hf,pF,trans,abs,mark,j,dE,hev,hm,hb,hat,hj,hproj⟩ := hex
    subst pF
    rw [eqToHom_refl, Category.comp_id] at hj
    refine ⟨D, hf, E.underlying.presentation, trans, abs, marked, e ≪≫ j, dE, hev, hm, hb, hat, ?_, ?_⟩
    · rw [he, hj, Iso.trans_hom, Category.assoc]
    · rw [Iso.trans_hom, Category.assoc]
      exact isEquivariantDerivedHom_comp _ _ hi hproj

end HodgeAtoms
