module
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
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapRelativeEquivariantInputs
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.post_source
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.action_cube
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.invariant_cotangent
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.faces
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.chosen_target
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked_post
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapRelativePostcompositionDescent.api
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance 2000] SheafOfModules.instAbelian
attribute [local irreducible] instCategoryDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option quotPrecheck false
local notation "Pt(" S ")" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)
/-- Equivariance of change of base for every compatible cotangent chart. -/
def IsEquivariantCotangentChange {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X B : StackOver S} (g : StackInGroupoids.Hom X.X B.X)
    {a : DmStackGroupAction (G := G) X.X X.toBase}
    {s : DmStackGroupAction (G := G) Pt(S).X Pt(S).toBase}
    (m : EquivariantDmStackMorphism X.X Pt(S).X X.toBase Pt(S).toBase X.toBase a s)
    (hg : X.toBase = g.vcomp B.toBase)
    (hX : IsDeligneMumford X.X) (hB : IsAlgebraicStack B.X) (hS : IsAlgebraicStack Pt(S).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hGS : IsAlgebraicStack (groupSchemeActionProduct G Pt(S)).X)
    (hf : Flat G.hom) (ht : IsDeligneMumford (tripDom (G := G) X.toBase))
    (L : RelativeDmCotangentPresentation g)
    (d : EquivariantActionGroupoidDescent S G hX a (L.cotangentObject hX hB)
        hGX (smallEtaleHasDerivedCategory _) ht (smallEtaleHasDerivedCategory _)) : Prop :=
      ∀ (F : RelativeDmCotangentPresentation X.toBase)
        (F' : RelativeDmCotangentPresentation m.onProduct)
        (et : (hg ▸ F : RelativeDmCotangentPresentation (g.vcomp B.toBase)).cotangentObject hX hS =
          F.cotangentObject hX hS)
        (c : RelativeDmCotangentPresentationMap (X := X.X) (S := Pt(S).X) (X' := X.X) (S' := B.X)
          (hg ▸ F : RelativeDmCotangentPresentation (g.vcomp B.toBase)) L (𝟙 X.X.toSchPseudofunctor) B.toBase (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp B.toBase))),
        IsEquivariantDerivedHom hX a
          (dmCotangentActionDescent (X := X) (Y := Pt(S)) m hX hS hGX hGS F F' hf ht) d
          (eqToHom et.symm ≫ relativeDmCotangentChangeBaseMap (f := g.vcomp B.toBase) (g := g) (A := (hg ▸ F : RelativeDmCotangentPresentation (g.vcomp B.toBase))) (G := L) B.toBase (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp B.toBase)) c hX hB hS)

/-- Compatible relative descents with their presentation by the linearized target,
the shifted nodal trace line and the two Cartesian direct image mates. -/
theorem stableMapMarkedPostcompositionArrows
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β)
    (hS : IsAlgebraicStack (schemeStack (Spec (.of ℂ)))) :
    stableMapUniversalSquareWith Y n β (some (fun {B C} g q =>
      letI := degreeStableMapProperty_isClosed Y n β
      let U := StackInGroupoids.twoFiberProduct g q
      let π : StackInGroupoids.Hom U (stableMapDMRealization Y n β).X :=
        TauCeti.Stack.twoFiberProduct.fst g q
      let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd g q
      ∃ D : StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3)
          (stableMapDMRealization Y n β) g q π ρ
          (twoFibreProductComm g q)
          (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β g q h F),
        HEq D.b (sliceToBase (prestableCurveStack n (Spec (.of ℂ)))) ∧
        @AbsoluteChartEvaluation Y n β (degreeStableMapProperty_isClosed Y n β)
          (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
          (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) B C g q D.b D.h D.F ∧
        ∀ (hf : (stableMapDMRealization Y n β).toBase = g.vcomp D.b),
          let S := Spec (CommRingCat.of ℂ)
          let M := stableMapDMRealization Y n β
          let base : StackOver S := ⟨schemeStack S, Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor⟩
          let hGX := groupSchemeActionProduct_isDeligneMumford T M D.hM
          let hGY := (groupSchemeActionProduct_isDeligneMumford T base
            (schemeStack_isDeligneMumford S)).isAlgebraicStack
          ∃ (baseAction : DmStackGroupAction (G := T.X) base.X base.toBase)
            (_trivial : (baseAction.smul : (groupSchemeActionProduct T.X base).X.toSchPseudofunctor ⟶
              base.X.toSchPseudofunctor) = groupSchemeActionProjectionPseudofunctor T.X base)
            (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase
              act.descendedAction baseAction),
            ∃ (ht : IsDeligneMumford (tripDom (G := T.X) M.toBase))
              (dE : EquivariantActionGroupoidDescent S T.X D.hM act.descendedAction
                (DerivedCategory.Q.obj D.pot.resolution) hGX (smallEtaleHasDerivedCategory _)
                ht (smallEtaleHasDerivedCategory _))
              (dL : EquivariantActionGroupoidDescent S T.X D.hM act.descendedAction
                (D.pot.presentation.cotangentObject D.hM D.hB) hGX (smallEtaleHasDerivedCategory _)
                ht (smallEtaleHasDerivedCategory _)),
              IsEquivariantDerivedHom D.hM act.descendedAction dE dL D.pot.morphism ∧
              IsEquivariantCotangentChange (X := M) (B := ⟨B,D.b⟩) g m hf D.hM D.hB hS
                hGX hGY inferInstance ht D.pot.presentation dL ∧
              ∃ (p : StackInGroupoids.Hom M.X B)
                (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
                  (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) g p)
                (hi : act.descendedAction.smul.vcomp p = (groupSchemeActionProjectionPseudofunctor T.X M).vcomp p)
                (K : TwoFiberProductActionPackage (M := M) (B := B) (C := C) g p q ψ act.descendedAction hi)
                (mF : EquivariantDmStackMorphism U (schemeStack Y.scheme) (π.vcomp M.toBase)
                  (schemeStackMap Y.structureMap) D.F K.action (schemeTargetAction T Y.over).choose),
                IsMarkedPostcompositionSource T hGX ht D K.projection mF dE)) := by
  have ha := stableMapRelativePOT_chosenTarget Y T hT n β act
  refine stableMapUniversalSquareWith_mono_slice Y n β ?_
    ha
  intro hBG hBS hCG hCS g q hg hq hex
  obtain ⟨D, hb, hval, p, ψ, hi, K, ⟨mF⟩⟩ := hex
  refine ⟨D, hb, hval, ?_⟩
  intro hf S M base hGX hGY
  let B := StackOver.ofSlice (prestableCurveStack n S) hBG hBS
  have eb : D.b = B.toBase := eq_of_heq hb
  obtain ⟨b, hb'⟩ := trivialDmActionOfSliceBase T
    ⟨prestableCurveStack n S, hBG, hBS⟩ D.b eb
  let B' : StackOver S := ⟨B.X, D.b⟩
  have hGB : IsAlgebraicStack (groupSchemeActionProduct T.X B').X :=
    twoFibreProduct_isAlgebraicStack (schemeOverStack T.X).toBase D.b
      (schemeStack_isDeligneMumford T.X.left).isAlgebraicStack hS D.hB
  have ht : IsDeligneMumford (tripDom (G := T.X) M.toBase) :=
    dmStackFibreProduct_isDeligneMumford (gSqToS (G := T.X)) M.toBase
      (gSq_isDeligneMumford T) (schemeStack_isDeligneMumford S) D.hM
  obtain ⟨s, hs, m, r, P, P', dL, _, he, hc⟩ :=
    equivariantCotangentForInvariant (X := M) (B := B') g p act.descendedAction b hb'
      ψ hf hi D.hM D.hB hS hGX hGB hGY inferInstance ht D.pot.presentation
  have hm := cotangentInvariantFaces (X := M) (B := B') r D.hM D.hB hGX hGB P P'
    inferInstance hb' hi ht ψ D.pot.presentation dL he
  refine ⟨s, hs, m, ?_⟩
  have hqb : q.vcomp D.b = D.h := hom_schemeStack_eq_of_iso (Classical.choice D.valid.2.1)
  obtain ⟨t, ht'⟩ := trivialDmActionOfSliceBase T
    ⟨(universalPrestableCurve n).over S, hCG, hCS⟩ D.h
    (hqb.symm.trans ((congrArg (fun i => q.vcomp i) eb).trans hq))
  have source := markedPostcompositionSource (M := M) T K D r t ht' mF hGX hGB ht P' dL
  obtain ⟨dE, hφ, hmark⟩ := source hm
  exact ⟨ht, dE, dL, hφ, hc,
    p, ψ, hi, K, mF, hmark⟩

end HodgeAtoms
