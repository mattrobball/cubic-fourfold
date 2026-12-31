module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.incidence_patch_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.incident_pair_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.evaluation_coordinate
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- Evaluation on the distinct-pair open lifts to the incidence scheme over the
family base, with coordinates given by the two marked sections. -/
theorem stableMap_incidentPair (V : SmoothProjectiveComplexVariety)
    (i : V.over.left ⟶ incidenceP5) (hi : i ≫ incidenceToBaseP5 = V.over.hom)
    (i₂ : (schemePower V.over 2).left ⟶ pullback incidenceToBaseP5 incidenceToBaseP5)
    (h₀ : i₂ ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5 =
      WidePullback.π (fun _ : Fin 2 => V.over.hom) 0 ≫ i)
    (h₁ : i₂ ≫ pullback.snd incidenceToBaseP5 incidenceToBaseP5 =
      WidePullback.π (fun _ : Fin 2 => V.over.hom) 1 ≫ i) :
    let UXX := i₂ ⁻¹ᵁ incidenceOpenP5
    ∀ (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over))
      (T : Scheme.{0})
      (u : (StackOver.twoFibreProduct (evaluationProductMorphism V 2 β)
        (StackOver.Hom.mk' (schemeStackMap UXX.ι) (fun _ a =>
          Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι (schemePower V.over 2).hom) :
          StackOver.Hom
            (schemeOverStack (Over.mk (UXX.ι ≫ (schemePower V.over 2).hom)))
            (schemeOverStack (schemePower V.over 2)))).X.toSchPseudofunctor.obj ⟨op T⟩),
      let S := u.fst.1.base
      let f := u.fst.1.fiber.obj.of.obj
      let a := pt (yoneda.obj UXX.toScheme) u.snd
      ∃ w : T ⟶ Inc, w ≫ openImmP5 = a ≫ UXX.ι ≫ i₂ ∧
        w ≫ structureInc = eqToHom u.fst.2.symm ≫ S.hom ∧
        w ≫ openImmP5 ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5 =
          eqToHom u.fst.2.symm ≫ f.curve.marking 0 ≫ f.map ≫ pullback.fst V.structureMap S.hom ≫ i ∧
        w ≫ openImmP5 ≫ pullback.snd incidenceToBaseP5 incidenceToBaseP5 =
          eqToHom u.fst.2.symm ≫ f.curve.marking 1 ≫ f.map ≫ pullback.fst V.structureMap S.hom ≫ i := by
  intro UXX β T u S f a
  let evu : T ⟶ (schemePower V.over 2).left :=
    pt (yoneda.obj (schemePower V.over 2).left)
      (((evaluationProductMorphism V 2 β).left.app ⟨op T⟩).toFunctor.obj u.fst)
  have hev_eq : evu = a ≫ UXX.ι :=
    HodgeAtoms.Stack.hom_eq (yoneda.obj (schemePower V.over 2).left) u.iso.hom
  obtain ⟨w, hw, hb⟩ := exists_incidentPairLift i₂ a evu hev_eq
  have coord (j : Fin 2) :
      evu ≫ WidePullback.π (fun _ : Fin 2 => V.over.hom) j =
        eqToHom u.fst.2.symm ≫ f.curve.marking j ≫ f.map ≫ pullback.fst V.structureMap S.hom :=
    stableMapEvaluation_coordinate V 2 β T u.fst j
  have append {A B C D E G : Scheme.{0}} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D)
      (d : D ⟶ E) (g : E ⟶ G) :
      (a ≫ b ≫ c ≫ d) ≫ g = a ≫ b ≫ c ≫ d ≫ g := by
    simp only [Category.assoc]
  have component (j : Fin 2) (p : pullback incidenceToBaseP5 incidenceToBaseP5 ⟶ incidenceP5)
      (hp : i₂ ≫ p = WidePullback.π (fun _ : Fin 2 => V.over.hom) j ≫ i) :
      evu ≫ i₂ ≫ p =
        eqToHom u.fst.2.symm ≫ f.curve.marking j ≫ f.map ≫ pullback.fst V.structureMap S.hom ≫ i := by
    let π : (schemePower V.over 2).left ⟶ V.over.left :=
      WidePullback.π (fun _ : Fin 2 => V.over.hom) j
    have hp' : i₂ ≫ p = π ≫ i := hp
    have hc : evu ≫ π = eqToHom u.fst.2.symm ≫ f.curve.marking j ≫ f.map ≫
        pullback.fst V.structureMap S.hom := coord j
    rw [hp', ← Category.assoc evu π i, hc]
    exact append (eqToHom u.fst.2.symm) (f.curve.marking j) f.map
      (pullback.fst V.structureMap S.hom) i
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · rw [hw, hev_eq, Category.assoc]
  · rw [hb, ← Category.assoc i₂, ← Category.assoc evu, component 0 _ h₀]
    refine (append (eqToHom u.fst.2.symm) (f.curve.marking 0) f.map
      (pullback.fst V.structureMap S.hom ≫ i) incidenceToBaseP5).trans ?_
    have hproj : (pullback.fst V.structureMap S.hom ≫ i) ≫ incidenceToBaseP5 =
        pullback.snd V.structureMap S.hom ≫ S.hom :=
      (Category.assoc _ i incidenceToBaseP5).trans
        ((congrArg (pullback.fst V.structureMap S.hom ≫ ·) hi).trans pullback.condition)
    refine congrArg (eqToHom u.fst.2.symm ≫ ·) ?_
    rw [hproj]
    exact (congrArg (f.curve.marking 0 ≫ ·)
      ((Category.assoc f.map (pullback.snd V.structureMap S.hom) S.hom).symm.trans
        (congrArg (· ≫ S.hom) f.w))).trans
      ((Category.assoc (f.curve.marking 0) f.curve.toBase S.hom).symm.trans
        ((congrArg (· ≫ S.hom) (f.curve.marking_comp_toBase 0)).trans (Category.id_comp _)))
  · rw [← Category.assoc, hw, Category.assoc]
    exact component 0 _ h₀
  · rw [← Category.assoc, hw, Category.assoc]
    exact component 1 _ h₁

end HodgeAtoms
