module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.chart_refinement_fraction_exists.component_fraction
import HodgeAtoms.Nodes.«def».chow.chart_refinement_fraction_exists.fraction_glue
import HodgeAtoms.Nodes.«def».chow.chart_refinement_fraction_exists.component_maps
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.flat_pullback_cycles
public import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlasRepresents
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A unit of the function field has a representing pair of nonzerodivisors at every
point of the reduced support. -/
@[blueprint "chart_refinement_fraction_exists"]
theorem ordAtlas_fraction_exists {X : StackInGroupoids.{u}} (ξ : StackPoints X)
    (f : (functionField X ξ)ˣ)
    {U : Scheme.{u}} [IsLocallyNoetherian U]
    (p : StackInGroupoids.Hom (schemeStack U) X)
    (z : reducedClosedSubscheme (ordAtlasSupport ξ p)) :
    ∃ (c d : nonZeroDivisors ((reducedClosedSubscheme (ordAtlasSupport ξ p)).presheaf.stalk z)),
      ordAtlasRepresents p (f : functionField X ξ) z (c, d) := by
  classical
  let S := ordAtlasSupport ξ p
  let V := reducedClosedSubscheme S
  letI : IsLocallyNoetherian V :=
    LocallyOfFiniteType.isLocallyNoetherian (reducedClosedSubschemeι S)
  let A := V.presheaf.stalk z
  let I : Type _ := {q : Σ y : V, cycleComponent V y //
    closure {q.1} ∈ irreducibleComponents V ∧ cycleComponentι V q.1 q.2 = z}
  rcases chartRefinementComponentMaps (V := V) z with
    ⟨hFinite, φ, hφ, hdet, hsep⟩
  letI : Finite I := hFinite
  let iV : V ⟶ U := reducedClosedSubschemeι S
  let value : ∀ j : I, (cycleComponent V j.val.1).functionField := fun j =>
    let C := cycleComponent V j.val.1
    let K := C.functionField
    let t := (p.app (.mk (Opposite.op (Spec K)))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (Spec K ⟶ U)) from
        ⟨⟨C.fromSpecStalk (genericPoint C) ≫ cycleComponentι V j.val.1 ≫ iV⟩⟩)
    if StackPoints.ofScheme p (iV j.val.1) = ξ then
      if h : IsReduced (Spec K) ∧ ∀ a : Spec K, StackPoints.ofObj t a = ξ then
        (Scheme.ΓSpecIso K).hom ((f : functionField X ξ).1 ⟨⟨Spec K, t⟩, h⟩)
      else 0
    else 1
  have hlocal : ∀ j : I, ∃ a b : A,
      φ j b ≠ 0 ∧ value j * φ j b = φ j a := by
    intro j
    obtain ⟨a, b, hb, hv⟩ := chartRefinementComponentFraction (cycleComponentι V j.val.1) z
      j.val.2 j.property.2 (value j)
    refine ⟨a, b, ?_, ?_⟩
    · rw [hφ j b]
      exact hb
    · rw [hφ j a, hφ j b]
      exact hv
  have hvalue : ∀ j : I, value j ≠ 0 := by
    intro j
    let C := cycleComponent V j.val.1
    let K := C.functionField
    let aSpec : Spec K ⟶ U :=
      C.fromSpecStalk (genericPoint C) ≫ cycleComponentι V j.val.1 ≫ iV
    let t := (p.app (.mk (Opposite.op (Spec K)))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (Spec K ⟶ U)) from ⟨⟨aSpec⟩⟩)
    dsimp only [value]
    split_ifs with hξ hgood
    ·
      let u := (f : functionField X ξ).1 ⟨⟨Spec K, t⟩, hgood⟩
      let finv : functionField X ξ := (f⁻¹ : (functionField X ξ)ˣ)
      have hunit : (f : functionField X ξ) * finv = 1 := by
        exact congrArg (fun u : (functionField X ξ)ˣ => (u : functionField X ξ))
          (mul_inv_cancel f)
      have hmul : u * finv.1 ⟨⟨Spec K, t⟩, hgood⟩ = 1 := by
        have h := congrArg
          (fun g : functionField X ξ => g.1 ⟨⟨Spec K, t⟩, hgood⟩) hunit
        simpa [u] using h
      intro hx
      let F := CommRingCat.Hom.hom (Scheme.ΓSpecIso K).hom
      have hmulK : F u * F (finv.1 ⟨⟨Spec K, t⟩, hgood⟩) = 1 := by
        simpa [F] using congrArg F hmul
      rw [hx, zero_mul] at hmulK
      exact zero_ne_one hmulK
    · exfalso
      apply hgood
      constructor
      · infer_instance
      · intro a
        have hfield : IsField K := Field.toIsField K
        haveI : Subsingleton ↥(Spec K) := by
          change Subsingleton (PrimeSpectrum (↑K))
          exact (PrimeSpectrum.subsingleton_iff_isField_of_isReduced).2 hfield
        have ha : a = ⊤ := Subsingleton.elim _ _
        subst a
        let q : StackInGroupoids.Hom (schemeStack (Spec K)) X :=
          (CategoryTheory.Pseudofunctor.ofPresheafMap
            (yoneda.map aSpec)).vcomp p
        have hpre := StackPoints.ofScheme_precomp p aSpec (⊤ : Spec K)
        have hobj : StackPoints.ofScheme q ⊤ = StackPoints.ofObj t ⊤ :=
          StackPoints.ofScheme_eq_ofObj q ⊤
        have hclosed : (⊤ : Spec K) =
            IsLocalRing.closedPoint (C.presheaf.stalk (genericPoint C)) :=
          Subsingleton.elim _ _
        have hfrom : (C.fromSpecStalk (genericPoint C)) ⊤ = genericPoint C := by
          rw [hclosed]
          exact Scheme.fromSpecStalk_closedPoint
        have htop : aSpec ⊤ = iV j.val.1 := by
          change iV ((cycleComponentι V j.val.1)
            ((C.fromSpecStalk (genericPoint C)) ⊤)) = iV j.val.1
          rw [hfrom]
          exact congrArg iV (HodgeAtoms.Chow.cycleComponentι_genericPoint (Y := V) j.val.1)
        calc
          StackPoints.ofObj t ⊤ = StackPoints.ofScheme q ⊤ := hobj.symm
          _ = StackPoints.ofScheme p (aSpec ⊤) := hpre
          _ = StackPoints.ofScheme p (iV j.val.1) := congrArg (StackPoints.ofScheme p) htop
          _ = ξ := hξ
    · exact one_ne_zero
  obtain ⟨c, d, hrep⟩ := chartRefinementFractionGlue
    (fun j : I => (cycleComponent V j.val.1).functionField) φ hdet hsep value hvalue hlocal
  refine ⟨c, d, ?_⟩
  dsimp only [ordAtlasRepresents]
  intro y w hy
  intro h
  let j : I := ⟨⟨y, w⟩, ⟨hy, h⟩⟩
  have hj := hrep j
  rw [hφ j c.val, hφ j d.val] at hj
  simpa [j, value] using hj

end HodgeAtoms.Stack
