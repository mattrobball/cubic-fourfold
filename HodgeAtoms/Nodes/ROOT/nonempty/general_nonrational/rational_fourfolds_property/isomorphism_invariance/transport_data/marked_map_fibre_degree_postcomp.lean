module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_fibre_nodal_and_normalization_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.nodal_curve_homology_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso

noncomputable section

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

open HodgeAtoms.Stack

/-- L1: postcomposition with a target isomorphism carries the fibre degree by the induced
integral homology pushforward. -/
theorem markedMapFibreDegree_postcomp_iso
    {A B : Scheme.{0}} (fA : A ⟶ Spec (.of ℂ)) [IsProper fA]
    (fB : B ⟶ Spec (.of ℂ)) [IsProper fB]
    (φ : A ≅ B) (hφ : φ.hom ≫ fB = fA)
    (θ : pullback fA (𝟙 (Spec (.of ℂ))) ⟶ pullback fB (𝟙 (Spec (.of ℂ))))
    (hθ : θ ≫ pullback.snd fB (𝟙 (Spec (.of ℂ))) =
      pullback.snd fA (𝟙 (Spec (.of ℂ))))
    (hθfst : θ ≫ pullback.fst fB (𝟙 (Spec (.of ℂ))) =
      pullback.fst fA (𝟙 (Spec (.of ℂ))) ≫ φ.hom)
    (n : ℕ) (η : Stack.MarkedMapObject fA (𝟙 (Spec (.of ℂ))) n) :
    markedMapFibreDegree B fB n
        (⟨⟨(PrestableMap.postcompFunctor (n := n) θ hθ).obj η.of.obj,
          η.of.property⟩⟩ : Stack.MarkedMapObject fB (𝟙 (Spec (.of ℂ))) n) =
      IntegralKronecker.integralHomologyMap 2
        (complexAnalytification.map (Over.homMk φ.hom hφ : Over.mk fA ⟶ Over.mk fB))
        (markedMapFibreDegree A fA n η) := by
  classical
  let η' : Stack.MarkedMapObject fB (𝟙 (Spec (.of ℂ))) n :=
    ⟨⟨(PrestableMap.postcompFunctor (n := n) θ hθ).obj η.of.obj,
      η.of.property⟩⟩
  change markedMapFibreDegree B fB n η' =
    IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (Over.homMk φ.hom hφ : Over.mk fA ⟶ Over.mk fB))
      (markedMapFibreDegree A fA n η)
  let ξB : Stack.MarkedMapObject fB (𝟙 (Spec (.of ℂ))) n :=
    ⟨⟨{ curve := η.of.obj.curve, map := η'.of.obj.map, w := η'.of.obj.w },
      η.of.property⟩⟩
  have hξB_eq : ξB = η' := rfl
  rw [← hξB_eq]
  let C : Over (Spec (.of ℂ)) := Over.mk η.of.obj.curve.toBase
  let fA_over : C ⟶ Over.mk fA :=
    Over.homMk (η.of.obj.map ≫ pullback.fst fA (𝟙 (Spec (.of ℂ))))
      (by
        change (η.of.obj.map ≫ pullback.fst fA (𝟙 (Spec (.of ℂ)))) ≫ fA =
          η.of.obj.curve.toBase
        rw [Category.assoc, pullback.condition, Category.comp_id, η.of.obj.w])
  let fB_over : C ⟶ Over.mk fB :=
    Over.homMk (η'.of.obj.map ≫ pullback.fst fB (𝟙 (Spec (.of ℂ))))
      (by
        change (η'.of.obj.map ≫ pullback.fst fB (𝟙 (Spec (.of ℂ)))) ≫ fB =
          η.of.obj.curve.toBase
        rw [Category.assoc, pullback.condition, Category.comp_id, η'.of.obj.w]
        rfl)
  have hfBA : fB_over =
      fA_over ≫ (Over.homMk φ.hom hφ : Over.mk fA ⟶ Over.mk fB) := by
    apply Over.OverMorphism.ext
    change η'.of.obj.map ≫ pullback.fst fB (𝟙 (Spec (.of ℂ))) =
      (η.of.obj.map ≫ pullback.fst fA (𝟙 (Spec (.of ℂ)))) ≫ φ.hom
    have hmap : η'.of.obj.map = η.of.obj.map ≫ θ :=
      PrestableMap.postcompFunctor_obj_map θ hθ η.of.obj
    have h1 : η'.of.obj.map ≫ pullback.fst fB (𝟙 (Spec (.of ℂ))) =
        (η.of.obj.map ≫ θ) ≫ pullback.fst fB (𝟙 (Spec (.of ℂ))) :=
      congrArg (fun m => m ≫ pullback.fst fB (𝟙 (Spec (.of ℂ)))) hmap
    have h2 : (η.of.obj.map ≫ θ) ≫ pullback.fst fB (𝟙 (Spec (.of ℂ))) =
        (η.of.obj.map ≫ pullback.fst fA (𝟙 (Spec (.of ℂ)))) ≫ φ.hom := by
      rw [Category.assoc, hθfst, ← Category.assoc]
    exact h1.trans h2
  have hTopMap : complexAnalytification.map fB_over =
      complexAnalytification.map fA_over ≫
        complexAnalytification.map
          (Over.homMk φ.hom hφ : Over.mk fA ⟶ Over.mk fB) := by
    rw [← CategoryTheory.Functor.map_comp, hfBA]
  have hcomp_fun : IntegralKronecker.integralHomologyMap 2
        (complexAnalytification.map fB_over) =
      (IntegralKronecker.integralHomologyMap 2
        (complexAnalytification.map
          (Over.homMk φ.hom hφ : Over.mk fA ⟶ Over.mk fB))).comp
        (IntegralKronecker.integralHomologyMap 2
          (complexAnalytification.map fA_over)) := by
    rw [hTopMap, IntegralKronecker.integralHomologyMap_comp]
  let g : (∐ fun (Z : irreducibleComponents C.left) =>
      Spec (C.left.residueField Z.property.1.genericPoint)) ⟶ C.left :=
    Limits.Sigma.desc (fun Z => C.left.fromSpecResidueField Z.property.1.genericPoint)
  let instsA := Stack.markedMapFibreNodalAndNormalizationComponents ℂ fA n η
  let instsB := Stack.markedMapFibreNodalAndNormalizationComponents ℂ fB n ξB
  let hqcA : QuasiCompact g := instsA.2.2.2.2.1
  let hqsA : QuasiSeparated g := instsA.2.2.2.2.2.1
  letI : QuasiCompact g := hqcA
  letI : QuasiSeparated g := hqsA
  let N := Scheme.Hom.normalization g
  let ν : N ⟶ C.left := Scheme.Hom.fromNormalization g
  let hNoethA : AlgebraicGeometry.IsNoetherian N := instsA.2.2.2.2.2.2.1 hqcA hqsA
  let hqcB : QuasiCompact g := instsB.2.2.2.2.1
  let hqsB : QuasiSeparated g := instsB.2.2.2.2.2.1
  let hNoethB : AlgebraicGeometry.IsNoetherian N := instsB.2.2.2.2.2.2.1 hqcB hqsB
  letI : AlgebraicGeometry.IsNoetherian N := hNoethA
  let D (W : irreducibleComponents N) : Over (Spec (.of ℂ)) :=
    Over.mk ((N.irreducibleComponentι W.1 W.2 ≫ ν) ≫ η.of.obj.curve.toBase)
  let WA : ∀ W : irreducibleComponents N,
      SmoothOfRelativeDimension 1 (D W).hom ∧ IsProjective (D W).hom ∧
        ConnectedSpace (D W).left :=
    instsA.2.2.2.2.2.2.2 hqcA hqsA hNoethA
  let WB : ∀ W : irreducibleComponents N,
      SmoothOfRelativeDimension 1 (D W).hom ∧ IsProjective (D W).hom ∧
        ConnectedSpace (D W).left :=
    instsB.2.2.2.2.2.2.2 hqcB hqsB hNoethB
  rw [markedMapFibreDegree_eq_finsum_fundamental_choose B fB n ξB,
    markedMapFibreDegree_eq_finsum_fundamental_choose A fA n η]
  change IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map fB_over) _ =
    IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (Over.homMk φ.hom hφ : Over.mk fA ⟶ Over.mk fB))
      (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map fA_over) _)
  rw [nodalCurveFundamentalSum_proof_irrel (X := C.left) (b := η.of.obj.curve.toBase)
    (N := N) (ν := ν) (hN := hNoethA) (hW := WB) (hW' := WA)]
  rw [hcomp_fun]
  rfl

end HodgeAtoms
