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
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.lineWeight
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.infinityAction
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.fiberWeight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.time_section_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.projective_time_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- The conormal of an effective Cartier immersion is invertible. -/
theorem conormal_isInvertible_of_cartier {X Y : Scheme.{0}} (i : X ⟶ Y)
    [IsClosedImmersion i] (hi : i.ker.IsEffectiveCartier) :
    SheafOfModules.isInvertible X i.conormal.obj := by
  have h : SheafOfModules.isInvertible Y i.ker.sheaf := by
    rw [← hi.toInvertibleSheaf_obj]
    exact hi.toInvertibleSheaf.property
  exact TauCeti.SheafOfModules.IsInvertible.of_iso (R := X.ringCatSheaf)
    i.conormalObjIsoPullbackKer.symm

/-- On an integral fixed divisor a nonzero conormal map from a
semi-invariant equation determines the full conormal comparison,
even when the equation is not a generator everywhere. -/
theorem conormalDivisorSquare_weight {P W' D W B Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral D]
    {i : D ⟶ W} {j : P ⟶ W'} {z : B ⟶ Y}
    [IsClosedImmersion i] [IsClosedImmersion j] [IsClosedImmersion z]
    (hi : SheafOfModules.isInvertible D i.conormal.obj)
    {m : D ⟶ B} {f : W ⟶ Y} (c : i ≫ f = m ≫ z) (hc : Stack.conormalSquareMap c ≠ (0 : (Scheme.Modules.pullback m).obj z.conormal.obj ⟶ i.conormal.obj))
    {q : P ⟶ D} [Flat q] {aW qW : W' ⟶ W} [Flat qW]
    (sa : IsPullback j q aW i) (sp : IsPullback j q qW i)
    (U : Y.Opens) (g : Γ(z.ker.sheaf, U)) (hz : ⊤ ≤ z ⁻¹ᵁ U)
    (v : 𝟙_ B.Modules ≅ z.conormal.obj)
    (hv : v.hom.app ⊤ (1 : Γ(B, ⊤)) =
      Scheme.Modules.Hom.app z.conormalObjIsoPullbackKer.inv ⊤
        (z.pullbackSectionsLE z.ker.sheaf U ⊤ hz g))
    (w : Γ(W', ⊤)) (hle : (qW ≫ f) ⁻¹ᵁ U ≤ (aW ≫ f) ⁻¹ᵁ U)
    (hw : ((aW ≫ f).appLE U ((qW ≫ f) ⁻¹ᵁ U) hle).hom
        ((z.ker.sheafι.val.app (Opposite.op U)).hom g) =
      W'.presheaf.map ((qW ≫ f) ⁻¹ᵁ U).leTop.op w *
        ((qW ≫ f).appLE U ((qW ≫ f) ⁻¹ᵁ U) le_rfl).hom
          ((z.ker.sheafι.val.app (Opposite.op U)).hom g)) :
    Stack.conormalCartesianMap sa =
      Stack.conormalCartesianMap sp ≫ globalSectionsSmul j.conormal.obj (j.appTop w) := by
  have ca : j ≫ (aW ≫ f) = (q ≫ m) ≫ z := by
    rw [← Category.assoc, sa.w, Category.assoc, c, Category.assoc]
  have cp : j ≫ (qW ≫ f) = (q ≫ m) ≫ z := by
    rw [← Category.assoc, sp.w, Category.assoc, c, Category.assoc]
  have h := conormalSquareMap_weight ca cp U g hz v.hom hv w hle hw
  erw [Category.assoc] at h
  let u := (Scheme.Modules.pullback (q ≫ m)).mapIso v
  have h' := (cancel_epi u.hom).mp h
  have : SheafOfModules.isInvertible B z.conormal.obj :=
    TauCeti.SheafOfModules.IsInvertible.of_iso (R := B.ringCatSheaf) v
  let d := (Scheme.Modules.pullback q).map (Stack.conormalSquareMap c)
  have : Mono d := flatPullbackMono_of_nonzero_lineMap q _ hc
  have : IsIso (Stack.conormalCartesianMap sp) := Stack.relativeAmbientDifferenceFlatConormalIso sp
  apply (cancel_mono (inv (Stack.conormalCartesianMap sp))).mp
  apply lineEndomorphism_ext_of_mono d
  rw [← Category.assoc, ← Category.assoc d (_ ≫ _)]
  apply congrArg (fun t => t ≫ inv (Stack.conormalCartesianMap sp))
  dsimp only [d]
  rw [Stack.conormalCartesianMap_eq_conormalSquareMap sa,
    Stack.conormalCartesianMap_eq_conormalSquareMap sp,
    ← Category.assoc _ (Stack.conormalSquareMap sp.w),
    conormalSquareMap_pasting c sa.w ca, conormalSquareMap_pasting c sp.w cp,
    h', Category.assoc]

attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
local notation "U₀" => Proj.basicOpen 𝒜 (MvPolynomial.X 0)
local notation "t₀" => Proj.awayToSection 𝒜 (MvPolynomial.X 0)
  (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X _ 0) 1
    (MvPolynomial.X (R := ULift.{0} ℤ) (1 : Fin 2))
      (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (1 : Fin 2)))
local notation "χ[" b "]" =>
  (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
    (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of
      (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1))

/-- A fixed integral Cartier divisor over zero, met by a section of the
projection, has inverse conormal character minus one. -/
theorem specialDivisor_inverseConormal [Flat (T).hom] {D W : Over S} [ModObj T W]
    [AlgebraicGeometry.IsIntegral D.left] (i : D ⟶ W) [IsClosedImmersion i.left]
    (hi : i.left.ker.IsEffectiveCartier) (ψ : W ⟶ Pline)
    (c : i.left ≫ ψ.left = D.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left)
    (f : Pline ⟶ W) (x : 𝟙_ (Over S) ⟶ D) (hf : f ≫ ψ = 𝟙 Pline)
    (hx : scalingActionEndpoint (B := S) (0 : Fin 2) ≫ f = x ≫ i)
    (hψ : (ModObj.smul (M := T) (X := W)).left ≫ ψ.left =
      (T ◁ ψ).left ≫ (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul.left) :
    letI : ModObj T D := ModObj.trivialAction T D
    ∀ [IsModHom T i], (equivariantConormalPullbackIso (G := T) i).inv =
      globalSectionsSmul _ ((fst T D).left.appTop χ[-1]) := by
  let : ModObj T D := ModObj.trivialAction T D
  intro hom
  let j := (scalingActionEndpoint (B := S) (0 : Fin 2)).left
  have hj : j ≫ ProjectiveSpace.toBase (Fin 2) S = 𝟙 S :=
    Over.w (scalingActionEndpoint (B := S) (0 : Fin 2))
  have : IsSeparated (ProjectiveSpace.toBase (Fin 2) S) :=
    (inferInstance : IsProper (ProjectiveSpace.toBase (Fin 2) S)).1
  have : IsClosedImmersion j := Scheme.Hom.isClosedImmersion_of_comp_eq_id j hj
  obtain ⟨k, hk, hkU, hz, hrange, hr, hzero⟩ := projectiveTimeChart
  have prod : IsPullback (ProjectiveSpace.toBase (Fin 2) S) π₂
      (terminal.from S) (terminal.from (Proj 𝒜)) := IsPullback.of_hasPullback _ _
  obtain ⟨v, g, hg, hgs, hv⟩ :=
    productSectionConormalGenerator prod hj k U₀ hrange t₀ hkU hr hz hzero
  have hc := conormalSquareMap_ne_zero_of_section c f.left x.left (Over.w x)
    (congrArg CommaMorphism.left hf) (congrArg CommaMorphism.left hx) v
  obtain ⟨hl, he⟩ := timeSection_weight ψ hψ
  have h := equivariantActionSquares (G := T) i
  have : IsClosedImmersion (T ◁ i).left := MorphismProperty.of_isPullback h.1.flip inferInstance
  have : Flat (snd T W).left := h.2.2.1
  have : Flat (snd T D).left := MorphismProperty.of_isPullback h.1 inferInstance
  have hact : IsPullback (T ◁ i).left (snd T D).left
      (ModObj.smul (M := T) (X := W)).left i.left := h.2.1
  have hrel := conormalDivisorSquare_weight (conormal_isInvertible_of_cartier _ hi) c hc
    hact h.1 _ g hg v hv ((fst T W).left.appTop χ[1]) hl (by
      have hgs' : (j.ker.sheafι.val.app (Opposite.op (π₂ ⁻¹ᵁ U₀))).hom g = (π₂).app U₀ t₀ := hgs
      rw [hgs']
      exact he)
  have hw : (T ◁ i).left.appTop ((fst T W).left.appTop χ[1]) =
      (fst T D).left.appTop χ[1] := by
    have ht : (T ◁ i).left ≫ (fst T W).left = (fst T D).left :=
      congrArg CommaMorphism.left (whiskerLeft_fst T i)
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, ht]
  rw [hw] at hrel
  refine fixedConormalInverse_of_weight i ((fst T D).left.appTop χ[-1]) ?_
  change Stack.conormalCartesianMap h.1 = Stack.conormalCartesianMap hact ≫ _
  rw [hrel, Category.assoc, ← globalSectionsSmul_mul, ← map_mul, mul_comm χ[-1],
    infinityCharacters_mul, map_one, globalSectionsSmul_one, Category.comp_id]

end HodgeAtoms
