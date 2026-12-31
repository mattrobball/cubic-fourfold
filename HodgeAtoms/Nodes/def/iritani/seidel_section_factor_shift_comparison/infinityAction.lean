module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.action_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_flat_conormal_iso
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.conormal_iso
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.master_normal_data
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.infinityChart
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.fiberWeight
import StacksFrontier.AlgebraicGeometry.Pushout.FlatSectionsDescent
import StacksFrontier.AlgebraicGeometry.Smooth.LiftTorsor

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Pull back a weight equation on a chart along a commuting pair of maps. -/
theorem pullbackChartWeightEquation {X Y P Q : Scheme.{0}}
    (f : X ⟶ Y) (a q : Y ⟶ Q) (a' q' : X ⟶ P) (p : P ⟶ Q)
    (ha : f ≫ a = a' ≫ p) (hq : f ≫ q = q' ≫ p)
    (U : Q.Opens) (s : Γ(Q, U)) (w : Γ(Y, ⊤)) (hle : q ⁻¹ᵁ U ≤ a ⁻¹ᵁ U)
    (h : a.appLE U (q ⁻¹ᵁ U) hle s =
        Y.presheaf.map (q ⁻¹ᵁ U).leTop.op w * q.appLE U (q ⁻¹ᵁ U) le_rfl s) :
    ∃ hl : q' ⁻¹ᵁ (p ⁻¹ᵁ U) ≤ a' ⁻¹ᵁ (p ⁻¹ᵁ U),
      a'.appLE (p ⁻¹ᵁ U) (q' ⁻¹ᵁ (p ⁻¹ᵁ U)) hl (p.app U s) =
        X.presheaf.map (q' ⁻¹ᵁ (p ⁻¹ᵁ U)).leTop.op (f.appTop w) *
          q'.appLE (p ⁻¹ᵁ U) (q' ⁻¹ᵁ (p ⁻¹ᵁ U)) le_rfl (p.app U s) := by
  let V := q' ⁻¹ᵁ (p ⁻¹ᵁ U)
  have hf : V ≤ f ⁻¹ᵁ (q ⁻¹ᵁ U) := by
    change (q' ≫ p) ⁻¹ᵁ U ≤ (f ≫ q) ⁻¹ᵁ U
    rw [hq]
  have hl : V ≤ a' ⁻¹ᵁ (p ⁻¹ᵁ U) := by
    change V ≤ (a' ≫ p) ⁻¹ᵁ U
    rw [← ha]
    exact hf.trans (f.preimage_mono hle)
  have trans (b : Y ⟶ Q) (c : X ⟶ P) (he : f ≫ b = c ≫ p)
      (hb : q ⁻¹ᵁ U ≤ b ⁻¹ᵁ U) (hc : V ≤ c ⁻¹ᵁ (p ⁻¹ᵁ U)) :
      f.appLE _ V hf (b.appLE _ _ hb s) = c.appLE _ V hc (p.app U s) := by
    erw [← Scheme.Hom.appLE_eq_app p, ← ConcreteCategory.comp_apply (b.appLE _ _ _),
      Scheme.Hom.appLE_comp_appLE, ← ConcreteCategory.comp_apply (p.appLE _ _ _),
      Scheme.Hom.appLE_comp_appLE, Stacks.AlgebraicGeometry.Scheme.Hom.appLE_congr_hom he]
  have hw : f.appLE _ V hf (Y.presheaf.map (q ⁻¹ᵁ U).leTop.op w) =
      X.presheaf.map V.leTop.op (f.appTop w) := by
    erw [← ConcreteCategory.comp_apply (Y.presheaf.map (q ⁻¹ᵁ U).leTop.op),
      Scheme.Hom.map_appLE, ← Stacks.Smooth.appLE_top_top,
      ← ConcreteCategory.comp_apply (f.appLE ⊤ ⊤ le_top), Scheme.Hom.appLE_map]
  have key := congrArg (f.appLE _ V hf).hom h
  rw [map_mul, trans a a' ha hle hl, trans q q' hq le_rfl le_rfl, hw] at key
  exact ⟨hl, key⟩

/-- On a fixed source the inverse conormal comparison is a scalar if
the projection comparison is that scalar times the action comparison. -/
theorem fixedConormalInverse_of_weight {S : Scheme} {G : Over S} [GrpObj G]
    [Flat G.hom] {D W : Over S} [ModObj G W] (i : D ⟶ W)
    [IsClosedImmersion i.left] (w : Γ((G ⊗ D).left, ⊤)) :
    letI : ModObj G D := ModObj.trivialAction G D
    ∀ [IsModHom G i] [IsClosedImmersion (G ◁ i).left],
    let h := equivariantActionSquares (G := G) i
    Stack.conormalCartesianMap h.1 = Stack.conormalCartesianMap h.2.1 ≫
      globalSectionsSmul _ w →
    (equivariantConormalPullbackIso (G := G) i).inv = globalSectionsSmul _ w := by
  let : ModObj G D := ModObj.trivialAction G D
  intro hi hcl h hw
  have : Flat (ModObj.smul (M := G) (X := W)).left := h.2.2.2
  have : IsIso (Stack.conormalCartesianMap h.2.1) :=
    Stack.relativeAmbientDifferenceFlatConormalIso h.2.1
  have he := equivariantConormalPullbackIso_hom_comp (G := G) i h.2.1 h.1
  apply (cancel_mono (Stack.conormalCartesianMap h.2.1)).1
  rw [globalSectionsSmul_naturality, ← hw]
  exact (Iso.inv_comp_eq _).2 he.symm

attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
local notation "U₁" => Proj.basicOpen 𝒜 (MvPolynomial.X 1)
local notation "s₁" => Proj.awayToSection 𝒜 (MvPolynomial.X 1)
  (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X _ 1) 1
    (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
      (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)))
local notation "χ[" b "]" =>
  (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
    (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of
      (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1))

/-- The two torus characters in the infinity comparison are reciprocal. -/
theorem infinityCharacters_mul : χ[1] * χ[-1] = 1 := by
  rw [← map_mul, ← map_mul, MonoidAlgebra.single_mul_single, Finsupp.single_neg,
    ofAdd_neg, mul_inv_cancel, one_mul, ← MonoidAlgebra.one_def, map_one, map_one]

/-- A fixed fiber over infinity has inverse conormal comparison of
character one, for any equivariant map to the scaling projective line. -/
theorem infinityFiber_inverseConormal [Flat (T).hom] {D W : Over S} [ModObj T W]
    (i : D ⟶ W) [IsClosedImmersion i.left] (ψ : W ⟶ Pline)
    (sq : IsPullback i.left D.hom ψ.left (scalingActionEndpoint (B := S) (1 : Fin 2)).left)
    (hψ : (ModObj.smul (M := T) (X := W)).left ≫ ψ.left =
      (T ◁ ψ).left ≫ (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul.left) :
    letI : ModObj T D := ModObj.trivialAction T D
    ∀ [IsModHom T i], (equivariantConormalPullbackIso (G := T) i).inv =
      globalSectionsSmul _ ((fst T D).left.appTop χ[1]) := by
  let : ModObj T D := ModObj.trivialAction T D
  intro hi
  let j := (scalingActionEndpoint (B := S) (1 : Fin 2)).left
  have hj : j ≫ ProjectiveSpace.toBase (Fin 2) S = 𝟙 S :=
    Over.w (scalingActionEndpoint (B := S) (1 : Fin 2))
  have : IsSeparated (ProjectiveSpace.toBase (Fin 2) S) :=
    (inferInstance : IsProper (ProjectiveSpace.toBase (Fin 2) S)).1
  have : IsClosedImmersion j := Scheme.Hom.isClosedImmersion_of_comp_eq_id j hj
  obtain ⟨k, hk, hkU, hz, hrange, hr, hzero⟩ := projectiveInfinityChart
  have prod : IsPullback (ProjectiveSpace.toBase (Fin 2) S) π₂
      (terminal.from S) (terminal.from (Proj 𝒜)) := IsPullback.of_hasPullback _ _
  obtain ⟨v, g, hg, hgs, hv⟩ :=
    productSectionConormalGenerator prod hj k U₁ hrange s₁ hkU hr hz hzero
  let a := (ModObj.smul (M := T) (X := W)).left
  let q := (snd T W).left
  let b := (T ◁ ψ).left
  have hb : b ≫ (snd T Pline).left = q ≫ ψ.left :=
    congrArg CommaMorphism.left (whiskerLeft_snd T ψ)
  have hf : b ≫ (fst T Pline).left = (fst T W).left :=
    congrArg CommaMorphism.left (whiskerLeft_fst T ψ)
  obtain ⟨hl, he⟩ := projectiveInfinityCharacter
  obtain ⟨hl', he'⟩ := pullbackChartWeightEquation b
    ((projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul.left ≫ π₂)
    ((snd T Pline).left ≫ π₂) (a ≫ ψ.left) (q ≫ ψ.left) π₂
    (by erw [← Category.assoc, ← hψ]) (by erw [← Category.assoc, hb]) U₁ s₁ ((fst T Pline).left.appTop χ[-1]) hl he
  have hw : b.appTop ((fst T Pline).left.appTop χ[-1]) = (fst T W).left.appTop χ[-1] := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, hf]
  rw [hw] at he'
  have h := equivariantActionSquares (G := T) i
  have : IsClosedImmersion (T ◁ i).left := MorphismProperty.of_isPullback h.1.flip inferInstance
  have hact : IsPullback (T ◁ i).left (snd T D).left a i.left := h.2.1
  have hrel := conormalFiberSquare_weight sq hact h.1 _ g hg v hv
    ((fst T W).left.appTop χ[-1]) hl' (by
      have hgs' : (j.ker.sheafι.val.app (Opposite.op (π₂ ⁻¹ᵁ U₁))).hom g = (π₂).app U₁ s₁ := hgs
      rw [hgs']
      exact he')
  have hw' : (T ◁ i).left.appTop ((fst T W).left.appTop χ[-1]) =
      (fst T D).left.appTop χ[-1] := by
    have ht : (T ◁ i).left ≫ (fst T W).left = (fst T D).left :=
      congrArg CommaMorphism.left (whiskerLeft_fst T i)
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, ht]
  rw [hw'] at hrel
  refine fixedConormalInverse_of_weight i ((fst T D).left.appTop χ[1]) ?_
  change Stack.conormalCartesianMap h.1 = Stack.conormalCartesianMap hact ≫ _
  rw [hrel, Category.assoc, ← globalSectionsSmul_mul, ← map_mul, infinityCharacters_mul,
    map_one, globalSectionsSmul_one, Category.comp_id]

end HodgeAtoms
