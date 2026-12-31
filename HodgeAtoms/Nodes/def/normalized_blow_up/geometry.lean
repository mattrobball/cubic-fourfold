module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».normalized_blow_up
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge
import HodgeAtoms.Nodes.«def».normalized_blow_up.api
import HodgeAtoms.Nodes.«def».normalized_blow_up.normal_action_lift
import HodgeAtoms.Nodes.«def».normalized_blow_up.normal_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.lift_action
import Hironaka.Scheme.BlowUp.Glue.BlowUp
import Hironaka.Scheme.BlowUp.Glue.Global
import Mathlib.AlgebraicGeometry.Noetherian
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.AlgebraicGeometry.Normalization.Normal

/-!
# Normalized blow-ups of varieties: finiteness, properness and group actions
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- The local rings of an integral scheme with integrally closed local rings are normal domains. -/
private theorem isNormal_of_isIntegrallyClosed_stalk {X : Scheme.{u}} [IsIntegral X]
    (h : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) : Stacks.AlgebraicGeometry.IsNormal X :=
  ⟨fun _ => inferInstance, h⟩

/-- The blow-up of an integral scheme along an ideal is integral if the ideal has a normalized
blow-up. -/
theorem IsNormalizedBlowUp.isIntegral_blowUp {X X' : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} {f : X' ⟶ X} (hf : IsNormalizedBlowUp I f) : IsIntegral I.blowUp := by
  obtain ⟨hint, -, ν, -⟩ := (isNormalizedBlowUp_iff I f).mp hf
  rcases hironakaIntegralSchemeBlowUpEmptyOrIntegral X I with hE | h
  · exact (hE.false (ν (genericPoint X'))).elim
  · exact h

/-- A normalized blow-up of an integral scheme locally of finite type over a field is proper. -/
theorem IsNormalizedBlowUp.isProper {K : Type u} [Field K] {X X' : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} {f : X' ⟶ X} (hf : IsNormalizedBlowUp I f)
    (x : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType x] : IsProper f := by
  have hblow := hf.isIntegral_blowUp
  obtain ⟨hint, hcl, ν, hν, hbir, hfac⟩ := (isNormalizedBlowUp_iff I f).mp hf
  have hnorm := isNormal_of_isIntegrallyClosed_stalk hcl
  have hnoeth : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian x
  have hπ : IsProper I.blowUpπ := Scheme.IdealSheafData.blowUp.isProper_π I
  have hfin : IsFinite ν := isFinite_of_isIntegralHom_of_isBirational ν hbir (I.blowUpπ ≫ x)
  rw [← hfac]
  infer_instance

/-- The unit law of an action, written with the unit section of the group. -/
private theorem action_one_law {C : Type*} [Category C] [CartesianMonoidalCategory C] (G Z : C)
    [MonObj G] [ModObj G Z] : lift (toUnit Z ≫ η[G]) (𝟙 Z) ≫ γ[G, Z] = 𝟙 Z := by
  have h0 : (η[G] ▷ Z) ≫ γ[G, Z] = (λ_ Z).hom := ModObj.one_smul (M := G) Z
  have h1 : lift (toUnit Z ≫ η[G]) (𝟙 Z) = (λ_ Z).inv ≫ (η[G] ▷ Z) := by ext <;> simp
  rw [h1, Category.assoc, h0, Iso.inv_hom_id]

/-- The associativity law of an action, solved for the iterated action. -/
private theorem action_mul_law {C : Type*} [Category C] [CartesianMonoidalCategory C] (G Z : C)
    [MonObj G] [ModObj G Z] :
    (G ◁ γ[G, Z]) ≫ γ[G, Z] = (α_ G G Z).inv ≫ (μ[G] ▷ Z) ≫ γ[G, Z] := by
  have h0 : (μ[G] ▷ Z) ≫ γ[G, Z] = (α_ G G Z).hom ≫ (G ◁ γ[G, Z]) ≫ γ[G, Z] :=
    ModObj.mul_smul (M := G) Z
  rw [h0, Iso.inv_hom_id_assoc]

/-- An action from its unit and associativity laws. -/
@[implicit_reducible]
private def modObjOfLaws {C : Type*} [Category C] [CartesianMonoidalCategory C] (G W : C)
    [MonObj G] (σ : G ⊗ W ⟶ W) (h1 : lift (toUnit W ≫ η[G]) (𝟙 W) ≫ σ = 𝟙 W)
    (h2 : (G ◁ σ) ≫ σ = (α_ G G W).inv ≫ (μ[G] ▷ W) ≫ σ) : ModObj G W where
  smul := σ
  one_smul := by
    change (η[G] ▷ W) ≫ σ = (λ_ W).hom
    have h3 : η[G] ▷ W = (λ_ W).hom ≫ lift (toUnit W ≫ η[G]) (𝟙 W) := by
      ext
      · rw [whiskerRight_fst, Category.assoc, lift_fst, ← Category.assoc]
        exact congrArg (· ≫ η[G]) (toUnit_unique _ _)
      · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id, leftUnitor_hom]
    rw [h3, Category.assoc, h1, Category.comp_id]
  mul_smul := by
    change (μ[G] ▷ W) ≫ σ = (α_ G G W).hom ≫ (G ◁ σ) ≫ σ
    rw [h2, Iso.hom_inv_id_assoc]

/-- Let `G` be a smooth group scheme with geometrically irreducible fibres over `S` acting on an
integral scheme `X` over `S`, let `I` be an ideal of `X` whose pullbacks along the action and
along the second projection `G × X → X` agree, and let `f : X' → X` be a normalized blow-up along
`I`. Then `G` acts on `X'` in such a way that `f` is equivariant. -/
theorem IsNormalizedBlowUp.exists_action {S X X' : Scheme.{u}} (G : Over S) [GrpObj G]
    [Smooth G.hom] [GeometricallyIrreducible G.hom] [IsIntegral X] (x : X ⟶ S)
    [ModObj G (Over.mk x)] {I : X.IdealSheafData} {f : X' ⟶ X} (hf : IsNormalizedBlowUp I f)
    (hinv : I.comap (γ[G, Over.mk x] : G ⊗ Over.mk x ⟶ Over.mk x).left =
      I.comap (snd G (Over.mk x)).left) :
    ∃ _ : ModObj G (Over.mk (f ≫ x)),
      IsModHom G (Over.homMk f rfl : Over.mk (f ≫ x) ⟶ Over.mk x) := by
  have hblow := hf.isIntegral_blowUp
  obtain ⟨hint, hcl, ν, hν, hbir, hfac⟩ := (isNormalizedBlowUp_iff I f).mp hf
  have hnorm := isNormal_of_isIntegrallyClosed_stalk hcl
  obtain ⟨σ, hσ, hσ1, hσm, -⟩ := exists_blowUp_action_lift x (I.blowUpπ ≫ x) G.hom I I.blowUpπ
    (Scheme.IdealSheafData.blowUp.isBlowUp I) rfl (γ[G, Over.mk x]) η[G] μ[G]
    (action_one_law G (Over.mk x)) (action_mul_law G (Over.mk x)) hinv
  let W : Over S := Over.mk (I.blowUpπ ≫ x)
  let π : W ⟶ Over.mk x := Over.homMk I.blowUpπ rfl
  let actW : ModObj G W := modObjOfLaws G W σ hσ1 hσm
  have hπ : IsModHom G π := ⟨hσ⟩
  let νo : Over.mk (f ≫ x) ⟶ W := Over.homMk ν (by
    change ν ≫ I.blowUpπ ≫ x = f ≫ x
    rw [← Category.assoc, hfac])
  have hνo : IsIntegralHom νo.left := hν
  have hX' : IsIntegral (Over.mk (f ≫ x)).left := hint
  have hXn : Stacks.AlgebraicGeometry.IsNormal (Over.mk (f ≫ x)).left := hnorm
  have hW : IsIntegral W.left := hblow
  obtain ⟨act, _, -⟩ := exists_normal_action_lift G (Over.mk (f ≫ x)) W νo hbir
  have hcomp : (Over.homMk f rfl : Over.mk (f ≫ x) ⟶ Over.mk x) = νo ≫ π :=
    Over.OverMorphism.ext hfac.symm
  refine ⟨act, ?_⟩
  rw [hcomp]
  infer_instance

/-- Finiteness of a normalization only depends on the morphism. -/
private theorem isFinite_fromNormalization_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} [QuasiCompact f]
    [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g] (h : f = g)
    (hf : IsFinite f.fromNormalization) : IsFinite g.fromNormalization := by
  subst h
  exact hf

/-- Let `X` be an integral separated scheme locally of finite type over a field and `I` an ideal
such that the blow-up of `X` along `I` is integral. Then the normalization of the blow-up in its
function field, with its morphism to `X`, is a normalized blow-up of `X` along `I`. -/
theorem isNormalizedBlowUp_normalization {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
    (x : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType x] [IsSeparated x]
    (I : X.IdealSheafData) [IsIntegral I.blowUp] :
    IsNormalizedBlowUp I
      ((I.blowUp.fromSpecStalk (genericPoint I.blowUp)).fromNormalization ≫ I.blowUpπ) := by
  have hnoeth : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian x
  have hπ : IsProper I.blowUpπ := Scheme.IdealSheafData.blowUp.isProper_π I
  set Y := I.blowUp
  let g := Y.fromSpecStalk (genericPoint Y)
  have haff : IsAffineHom g := by
    have h1 : IsAffineHom (g ≫ I.blowUpπ ≫ x) := inferInstance
    exact MorphismProperty.of_postcomp (W' := @IsSeparated) @IsAffineHom g (I.blowUpπ ≫ x) inferInstance h1
  have hfin : IsFinite g.fromNormalization := by
    let : Field Y.functionField := inferInstance
    refine isFinite_fromNormalization_congr ?_
      (TauCeti.AlgebraicGeometry.isFinite_fromNormalization_of_locallyOfFiniteType
        (I.blowUpπ ≫ x) Y.functionField)
    rw [Algebra.algebraMap_self]
    exact (congrArg (· ≫ g) (Spec.map_id _)).trans (Category.id_comp g)
  have hint : IsIntegral g.normalization := inferInstance
  have hnormal : TauCeti.AlgebraicGeometry.IsNormalScheme g.normalization := by
    have h1 : TauCeti.AlgebraicGeometry.IsNormalScheme
        (Spec (Y.presheaf.stalk (genericPoint Y))) :=
      TauCeti.AlgebraicGeometry.isNormalScheme_Spec (CommRingCat.of Y.functionField)
    have h2 : IsLocallyNoetherian (Spec (Y.presheaf.stalk (genericPoint Y))) :=
      inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of Y.functionField)))
    infer_instance
  have hbir : Stacks.AlgebraicGeometry.IsBirational g.fromNormalization := by
    obtain ⟨U, hU, hU', hiso⟩ := (inferInstance :
      TauCeti.AlgebraicGeometry.IsModification g.fromNormalization).exists_isIso_morphismRestrict
    refine Stacks.AlgebraicGeometry.isBirational_of_isIso_morphismRestrict _ U hiso ?_ ?_
    · intro y hy
      rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hy
      rw [hy]
      refine ((genericPoint_spec g.normalization).mem_open_set_iff
        (g.fromNormalization ⁻¹ᵁ U).isOpen).mpr ?_
      rw [Set.univ_inter]
      exact hU'.nonempty
    · intro y hy
      rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hy
      rw [hy]
      refine ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr ?_
      rw [Set.univ_inter]
      exact hU.nonempty
  exact (isNormalizedBlowUp_iff I _).mpr ⟨hint, hnormal.isIntegrallyClosed_stalk,
    g.fromNormalization, inferInstance, hbir, rfl⟩

end HodgeAtoms
