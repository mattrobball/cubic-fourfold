module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_action.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.projector_comp
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.monomial_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.separating_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_unit
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

variable {S : Scheme.{0}} (Q : FppfSliceStack S) (hM : IsDeligneMumford (OnBase Q).X)
  (W : D[(OnBase Q).X])
variable (e : EquivariantActionGroupoidDescent S ((splitTorusOver S (ULift.{0} (Fin 1)))).X hM (trivialDmStackGroupAction (splitTorusOver S (ULift.{0} (Fin 1))) Q)
  W (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{0} (Fin 1))) (OnBase Q) hM) (smallEtaleHasDerivedCategory _)
  (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{0} (Fin 1))) (OnBase Q) hM) (smallEtaleHasDerivedCategory _))
  (σ : StackInGroupoids.Hom (OnBase Q).X ((groupSchemeActionProduct ((splitTorusOver S (ULift.{0} (Fin 1)))).X (OnBase Q)).X))
  (c : (trivialActionDescentPullback 1 Q hM) ⋙ dmStackDerivedPullback σ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{0} (Fin 1))) (OnBase Q) hM) hM ≅ 𝟭 D[(OnBase Q).X])

/-- At a separating section, the difference from the scalar of any
chosen character vanishes on its weight and is invertible on the complement. -/
theorem bigJFixed_point_character
    (t : Over.mk (𝟙 S) ⟶ (splitTorusOver S (ULift.{0} (Fin 1))).X)
    (fst : σ.vcomp (actFst (G := (splitTorusOver S (ULift.{0} (Fin 1))).X) (OnBase Q).toBase) =
      (OnBase Q).toBase.vcomp (schemeStackMap t.left))
    (ht : ∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1), χ ≠ 1 →
      IsUnit ((Scheme.Γ.map t.left.op) (splitTorusMonomial S χ) - 1))
    (ψ : TauCeti.SplitTorus.characterGroup (Fin 1)) :
    let A := bigJFixed_pointAction Q hM W e σ c
    let E := derivedWeightProjector 1 Q hM W e ψ
    let d := A - derivedUnitAction (Z := (OnBase Q).X)
      (dmMonomialEndo ((OnBase Q).toBase.vcomp (schemeStackMap t.left)) ψ) W
    E ≫ d = 0 ∧ d ≫ E = 0 ∧ IsIso (d + E) := by
  intro A E d
  let z (χ : TauCeti.SplitTorus.characterGroup (Fin 1)) :=
    derivedUnitAction (Z := (OnBase Q).X)
      (dmMonomialEndo ((OnBase Q).toBase.vcomp (schemeStackMap t.left)) χ) W
  let F := dmStackDerivedPullback σ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{0} (Fin 1))) (OnBase Q) hM) hM
  let B := derivedWeightProjector 1 Q hM W e
  let a := (trivialActionDescentAut 1 Q hM W e).hom
  let m := fun χ : TauCeti.SplitTorus.characterGroup (Fin 1) =>
    derivedUnitAction (Z := ((groupSchemeActionProduct ((splitTorusOver S (ULift.{0} (Fin 1)))).X (OnBase Q)).X)) (splitTorusMonomialMultiplication (OnBase Q) χ) (((trivialActionDescentPullback 1 Q hM)).obj W)
  obtain ⟨orth,mono⟩ := derivedWeightProjector_comp_and_monomial 1 Q hM e
  have comm (χ) : ((trivialActionDescentPullback 1 Q hM)).map (B χ) ≫ a = m χ ≫ ((trivialActionDescentPullback 1 Q hM)).map (B χ) :=
    (mono χ).1.trans (derivedUnitAction_naturality _).symm
  have nat (χ) : (c.app W).hom ≫ B χ = F.map (((trivialActionDescentPullback 1 Q hM)).map (B χ)) ≫ (c.app W).hom :=
    (c.hom.naturality (B χ)).symm
  have act : A = (c.app W).inv ≫ F.map a ≫ (c.app W).hom :=
    bigJFixed_pointAction_eq Q hM W e σ c
  have left (χ) : B χ ≫ A = (c.app W).inv ≫ F.map (m χ) ≫ (c.app W).hom ≫ B χ := by
    apply (cancel_epi (c.app W).hom).mp
    rw [act, ← Category.assoc, nat, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id_assoc, ← Category.assoc, ← F.map_comp, comm, F.map_comp,
      Category.assoc]

  have value (χ) : (c.app W).inv ≫ F.map (m χ) ≫ (c.app W).hom = z χ := by
    dsimp only [F,m]
    rw [dmStackDerivedPullback_map_splitTorusMonomial (OnBase Q) _ hM σ χ _]
    rw [fst]
    exact (congrArg ((c.app W).inv ≫ ·)
      (derivedUnitAction_naturality (σ := dmMonomialEndo ((OnBase Q).toBase.vcomp (schemeStackMap t.left)) χ)
        (c.app W).hom)).trans ((c.app W).inv_hom_id_assoc (z χ))
  have le (χ) : B χ ≫ A = z χ ≫ B χ := by
    rw [left,← Category.assoc (F.map _),← Category.assoc,value]
  have central : A ≫ E = E ≫ A := by
    change A ≫ B ψ = B ψ ≫ A
    apply (cancel_epi (c.app W).hom).mp
    rw [act, ← Category.assoc (c.app W).hom (B ψ), nat, Category.assoc,
      Iso.hom_inv_id_assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      nat, ← Category.assoc, ← F.map_comp, (mono ψ).2, (mono ψ).1.symm, F.map_comp,
      Category.assoc]

  have commute (χ ρ) : z χ ≫ B ρ = B ρ ≫ z χ := derivedUnitAction_naturality _
  have zero : E ≫ d = 0 := by
    change B ψ ≫ (A - z ψ) = 0
    rw [Preadditive.comp_sub,le,commute,sub_self]
  refine ⟨zero, ?_, ?_⟩
  · change (A - z ψ) ≫ E = 0
    rw [Preadditive.sub_comp,central]
    exact sub_eq_zero.mpr (le ψ)
  let R := mkSplitTorusWeightSummandsObjData 1 Q hM W e
  let := dmSmallHasCoproducts (OnBase Q).X
  refine isIsoSigmaDiagonalPoint (I := ULift.{1} (TauCeti.SplitTorus.characterGroup (Fin 1)))
    _ (fun j => (R.split j.down).i) (fun j => (R.split j.down).r) R.directSum_isIso
    (fun j => (R.split j.down).retract) _ ?_
  rintro ⟨χ⟩
  dsimp only
  rw [R.split_r_i]
  change ∃ U : W ⟶ W, IsIso U ∧ B χ ≫ _ = U ≫ B χ ∧ B χ ≫ _ = B χ ≫ U
  by_cases ne : χ = ψ
  · subst χ
    have idem : E ≫ E = E := by simpa using orth ψ ψ
    refine ⟨𝟙 _, inferInstance, ?_, ?_⟩ <;>
      simp only [show B ψ = E from rfl, Preadditive.comp_add, zero, idem, zero_add,
        Category.id_comp, Category.comp_id]
  have vanish : B χ ≫ E = 0 := by simpa [Ne.symm ne] using orth χ ψ

  have iso : IsIso (z χ - z ψ) := bigJFixed_point_scalar (OnBase Q) hM t χ ψ
    (bigJFixed_separating_pair t ht χ ψ ne) W
  refine ⟨z χ - z ψ, iso, ?_, ?_⟩
  · rw [Preadditive.comp_add, vanish, add_zero]
    change B χ ≫ (A - z ψ) = _
    rw [Preadditive.comp_sub,Preadditive.sub_comp,le,commute ψ]
  · rw [Preadditive.comp_add, vanish, add_zero]
    change B χ ≫ (A - z ψ) = _
    rw [Preadditive.comp_sub,Preadditive.comp_sub,le,commute χ]

end HodgeAtoms.Stack
