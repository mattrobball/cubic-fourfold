module
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.projector_comp
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.monomial_one
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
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

/-- Evaluation of the descent automorphism along a section of the torus projection. -/
def bigJFixed_pointAction : W ⟶ W :=
  (c.app W).inv ≫ (dmStackDerivedPullback σ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{0} (Fin 1))) (OnBase Q) hM) hM).map (trivialActionDescentAut 1 Q hM W e).hom ≫
    (c.app W).hom

/-- The trivial character projector is fixed at every section. If each nontrivial
character differs from one by a unit there, every invariant arrow factors through it. -/
theorem bigJFixed_point_projector :
    let A := bigJFixed_pointAction Q hM W e σ c
    let E := derivedWeightProjector 1 Q hM W e 1
    E ≫ A = E ∧
    ((∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1), χ ≠ 1 →
      IsIso ((dmStackDerivedPullback σ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{0} (Fin 1))) (OnBase Q) hM) hM).map
        (derivedUnitAction (Z := ((groupSchemeActionProduct ((splitTorusOver S (ULift.{0} (Fin 1)))).X (OnBase Q)).X)) (splitTorusMonomialMultiplication (OnBase Q) χ) (((trivialActionDescentPullback 1 Q hM)).obj W)) -
        𝟙 _)) → ∀ {L : D[(OnBase Q).X]} (out : W ⟶ L), A ≫ out = out → E ≫ out = out) := by
  intro A E
  let F := dmStackDerivedPullback σ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{0} (Fin 1))) (OnBase Q) hM) hM
  let B := derivedWeightProjector 1 Q hM W e
  let a := (trivialActionDescentAut 1 Q hM W e).hom
  let m := fun χ : TauCeti.SplitTorus.characterGroup (Fin 1) =>
    derivedUnitAction (Z := ((groupSchemeActionProduct ((splitTorusOver S (ULift.{0} (Fin 1)))).X (OnBase Q)).X)) (splitTorusMonomialMultiplication (OnBase Q) χ) (((trivialActionDescentPullback 1 Q hM)).obj W)
  obtain ⟨orth,mono⟩ := derivedWeightProjector_comp_and_monomial 1 Q hM e
  have comm (χ) : ((trivialActionDescentPullback 1 Q hM)).map (B χ) ≫ a = m χ ≫ ((trivialActionDescentPullback 1 Q hM)).map (B χ) :=
    (mono χ).1.trans (derivedUnitAction_naturality _).symm
  have one : m 1 = 𝟙 _ := by
    have h : splitTorusMonomialMultiplication (OnBase Q)
        (1 : TauCeti.SplitTorus.characterGroup (Fin 1)) = 𝟙 _ := by
      simpa using splitTorusMonomialMultiplication_one (r := 1) (OnBase Q)
    unfold m
    rw [h, derivedUnitAction_id]
  have nat (χ) : (c.app W).hom ≫ B χ = F.map (((trivialActionDescentPullback 1 Q hM)).map (B χ)) ≫ (c.app W).hom :=
    (c.hom.naturality (B χ)).symm
  constructor
  · apply (cancel_epi (c.app W).hom).mp
    change (c.app W).hom ≫ B 1 ≫ (c.app W).inv ≫ F.map a ≫ (c.app W).hom =
      (c.app W).hom ≫ B 1
    rw [← Category.assoc,nat,Category.assoc,Iso.hom_inv_id_assoc,← Category.assoc,← F.map_comp,
      comm,one,Category.id_comp]
  intro unit L out ho
  let b := (c.app W).hom ≫ out
  have inv : F.map a ≫ b = b := by
    have h := congrArg ((c.app W).hom ≫ ·) ho
    change (c.app W).hom ≫ ((c.app W).inv ≫ F.map a ≫ (c.app W).hom) ≫ out = _ at h
    rwa [Category.assoc,Category.assoc,Iso.hom_inv_id_assoc] at h
  have vanish (χ) (ne : χ ≠ 1) : B χ ≫ out = 0 := by
    apply (cancel_epi (c.app W).hom).mp
    rw [← Category.assoc,nat,Category.assoc,Limits.comp_zero]
    change F.map (((trivialActionDescentPullback 1 Q hM)).map (B χ)) ≫ b = 0
    have : IsIso (F.map (m χ) - 𝟙 _) := unit χ ne
    apply (cancel_epi (F.map (m χ) - 𝟙 _)).mp
    rw [Preadditive.sub_comp,Category.id_comp,← Category.assoc,← F.map_comp,← comm,
      F.map_comp,Category.assoc,inv,sub_self,Limits.comp_zero]
  let R := mkSplitTorusWeightSummandsObjData 1 Q hM W e
  let := dmSmallHasCoproducts (OnBase Q).X
  let t := Sigma.desc (fun χ : ULift.{1} (TauCeti.SplitTorus.characterGroup (Fin 1)) =>
    (R.split χ.down).i)
  have : IsIso t := R.directSum_isIso
  apply (cancel_epi t).mp
  apply Sigma.hom_ext
  rintro ⟨χ⟩
  unfold t
  rw [Sigma.ι_comp_desc_assoc,Sigma.ι_comp_desc_assoc]
  have h : (R.split χ).i ≫ B χ = (R.split χ).i := by
    unfold B
    rw [← R.split_r_i,Retract.retract_assoc]
  have step : B χ ≫ E ≫ out = B χ ≫ out := by
    change B χ ≫ B 1 ≫ out = _
    rw [← Category.assoc,show B χ ≫ B 1 = _ from orth χ 1]
    split
    · rfl
    · next ne => rw [Limits.zero_comp,vanish χ (Ne.symm ne)]
  exact by rw [← h,Category.assoc,Category.assoc,step]

end HodgeAtoms.Stack
