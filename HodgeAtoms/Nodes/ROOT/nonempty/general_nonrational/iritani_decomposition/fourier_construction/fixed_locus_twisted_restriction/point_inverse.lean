module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_action.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.projector_comp
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.monomial_one
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

theorem bigJFixed_conj_sub_id {C : Type*} [Category* C] [Preadditive C] {X Y : C} (p : X ≅ Y) (f : X ⟶ X) :
    p.inv ≫ (f - 𝟙 _) ≫ p.hom = (p.inv ≫ f ≫ p.hom) - 𝟙 _ := by
  rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Iso.inv_hom_id]

theorem isIsoSigmaDiagonalPoint {C : Type*} [Category* C] {I : Type*}
    {W : C} (V : I → C) [HasCoproduct V] (i : ∀ j, V j ⟶ W) (r : ∀ j, W ⟶ V j)
    (hi : IsIso (Sigma.desc i)) (hr : ∀ j, i j ≫ r j = 𝟙 _)
    (D : W ⟶ W) (hd : ∀ j, ∃ U : W ⟶ W, IsIso U ∧
      (r j ≫ i j) ≫ D = U ≫ r j ≫ i j ∧ (r j ≫ i j) ≫ D = (r j ≫ i j) ≫ U) :
    IsIso D := by
  choose U hu h k using hd
  let t := Sigma.desc i
  let b := inv t ≫ Sigma.desc (fun j => i j ≫ inv (U j))
  let P := fun j => r j ≫ i j
  have ext (f g : W ⟶ W) (he : ∀ j, P j ≫ f = P j ≫ g) : f = g := by
    apply (cancel_epi t).mp
    apply Sigma.hom_ext
    intro j
    unfold t
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc]
    simpa only [P, ← Category.assoc, hr, Category.id_comp] using congrArg (i j ≫ ·) (he j)
  have hb (j) : P j ≫ b = P j ≫ inv (U j) := by
    have eq : i j ≫ b = i j ≫ inv (U j) := by
      calc
        _ = Sigma.ι V j ≫ t ≫ b := by unfold t; rw [Sigma.ι_comp_desc_assoc]
        _ = _ := by unfold b; rw [IsIso.hom_inv_id_assoc, Sigma.ι_comp_desc]
    unfold P
    rw [Category.assoc, eq, Category.assoc]
  have m (j) : U j ≫ P j = P j ≫ U j := (h j).symm.trans (k j)
  refine ⟨b, ext _ _ (fun j => ?_), ext _ _ (fun j => ?_)⟩
  · rw [← Category.assoc, show P j ≫ D = U j ≫ P j from h j, Category.assoc,
      hb, ← Category.assoc, m, Category.assoc, IsIso.hom_inv_id]
  · apply (cancel_epi (U j)).mp
    rw [← Category.assoc (P j), hb, ← Category.assoc, ← Category.assoc, m,
      Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc, Category.comp_id]
    exact h j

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

/-- At a separating torus section the action minus identity is invertible
on the moving part, and adding the fixed projector makes it invertible everywhere. -/
theorem bigJFixed_point_inverse :
    let A := bigJFixed_pointAction Q hM W e σ c
    let E := derivedWeightProjector 1 Q hM W e 1
    (∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1), χ ≠ 1 →
      IsIso ((dmStackDerivedPullback σ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{0} (Fin 1))) (OnBase Q) hM) hM).map
        (derivedUnitAction (Z := ((groupSchemeActionProduct ((splitTorusOver S (ULift.{0} (Fin 1)))).X (OnBase Q)).X)) (splitTorusMonomialMultiplication (OnBase Q) χ) (((trivialActionDescentPullback 1 Q hM)).obj W)) -
        𝟙 _)) →
    E ≫ (A - 𝟙 _) = 0 ∧ (A - 𝟙 _) ≫ E = 0 ∧ IsIso ((A - 𝟙 _) + E) := by
  intro A E unit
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
  have fixed : E ≫ A = E := (bigJFixed_point_projector Q hM W e σ c).1
  have act : A = (c.app W).inv ≫ F.map a ≫ (c.app W).hom :=
    bigJFixed_pointAction_eq Q hM W e σ c
  have left (χ) : B χ ≫ A = (c.app W).inv ≫ F.map (m χ) ≫ (c.app W).hom ≫ B χ := by
    apply (cancel_epi (c.app W).hom).mp
    rw [act, ← Category.assoc, nat, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id_assoc, ← Category.assoc, ← F.map_comp, comm, F.map_comp,
      Category.assoc]
  have right (χ) : B χ ≫ A = B χ ≫ (c.app W).inv ≫ F.map (m χ) ≫ (c.app W).hom := by
    apply (cancel_epi (c.app W).hom).mp
    rw [act, ← Category.assoc, nat, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, ← F.map_comp, (mono χ).1, F.map_comp, Category.assoc,
      ← Category.assoc (c.app W).hom, nat, Category.assoc, Iso.hom_inv_id_assoc]
  have central : A ≫ E = E := by
    refine Eq.trans ?_ fixed
    change A ≫ B 1 = B 1 ≫ A
    apply (cancel_epi (c.app W).hom).mp
    rw [act, ← Category.assoc (c.app W).hom (B 1), nat, Category.assoc,
      Iso.hom_inv_id_assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      nat, ← Category.assoc, ← F.map_comp, (mono 1).2, (mono 1).1.symm, F.map_comp,
      Category.assoc]
  have zero : E ≫ (A - 𝟙 _) = 0 := by
    rw [Preadditive.comp_sub, fixed, Category.comp_id, sub_self]
  refine ⟨zero, by rw [Preadditive.sub_comp, central, Category.id_comp, sub_self], ?_⟩
  let R := mkSplitTorusWeightSummandsObjData 1 Q hM W e
  let := dmSmallHasCoproducts (OnBase Q).X
  refine isIsoSigmaDiagonalPoint (I := ULift.{1} (TauCeti.SplitTorus.characterGroup (Fin 1)))
    _ (fun j => (R.split j.down).i) (fun j => (R.split j.down).r) R.directSum_isIso
    (fun j => (R.split j.down).retract) _ ?_
  rintro ⟨χ⟩
  dsimp only
  rw [R.split_r_i]
  change ∃ U : W ⟶ W, IsIso U ∧ B χ ≫ _ = U ≫ B χ ∧ B χ ≫ _ = B χ ≫ U
  by_cases ne : χ = 1
  · subst χ
    have idem : E ≫ E = E := by simpa using orth 1 1
    refine ⟨𝟙 _, inferInstance, ?_, ?_⟩ <;>
      simp only [show B 1 = E from rfl, Preadditive.comp_add, zero, idem, zero_add,
        Category.id_comp, Category.comp_id]
  have vanish : B χ ≫ E = 0 := by simpa [Ne.symm ne] using orth χ 1
  have iso : IsIso (F.map (m χ) - 𝟙 _) := unit χ ne
  let p : F.obj ((trivialActionDescentPullback 1 Q hM).obj W) ≅ W := c.app W
  have eq : p.inv ≫ (F.map (m χ) - 𝟙 _) ≫ p.hom =
      (p.inv ≫ F.map (m χ) ≫ p.hom) - 𝟙 W :=
    bigJFixed_conj_sub_id p (F.map (m χ))
  refine ⟨p.inv ≫ (F.map (m χ) - 𝟙 _) ≫ p.hom, inferInstance, ?_, ?_⟩
  · rw [Preadditive.comp_add, vanish, add_zero, Preadditive.comp_sub, Category.comp_id,
      eq,
      Preadditive.sub_comp, Category.id_comp, Category.assoc, Category.assoc, left]
  · rw [Preadditive.comp_add, vanish, add_zero, Preadditive.comp_sub, Category.comp_id,
      eq,
      Preadditive.comp_sub, Category.comp_id, right]

end HodgeAtoms.Stack
