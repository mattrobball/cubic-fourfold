module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.def.chow.stack_point_of_scheme

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Common field-valued refinement for equal stack points. -/
@[blueprint "pointed_etale_chart_refinement_common_field_point"]
theorem pointedEtaleChartRefinementCommonFieldPoint {X : StackInGroupoids.{u}}
    {U V : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack U) X)
    (q : StackInGroupoids.Hom (schemeStack V) X)
    (x : U) (y : V) (hxy : StackPoints.ofScheme p x = StackPoints.ofScheme q y) :
    ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (iU : L ⟶ U) (jV : L ⟶ V),
      (∀ l : L, iU l = x) ∧ (∀ l : L, jV l = y) ∧
        Nonempty ((p.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk iU)) ≅
          (q.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk jV))) := by
  classical
  have fieldPoints : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
      Subsingleton.elim (e.hom a) (e.hom b)]
  have pullComp : ∀ {A B C : Scheme.{u}} (u : A ⟶ B) (v : B ⟶ C)
      (o : X.toSchPseudofunctor.obj ⟨op C⟩),
      (X.toSchPseudofunctor.map (u ≫ v).op.toLoc).toFunctor.obj o ≅
        (X.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
          ((X.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj o) := by
    intro A B C u v o
    let e := X.toSchPseudofunctor.mapComp v.op.toLoc u.op.toLoc
    refine {
      hom := e.hom.toNatTrans.app o
      inv := e.inv.toNatTrans.app o
      hom_inv_id := by simp
      inv_hom_id := by simp
    }
  have commonExt : ∀ (a b : StackFieldPoint X.toSchPseudofunctor),
      (Quot.mk _ a : StackPoints X) = Quot.mk _ b →
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
        Nonempty ((X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
          (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x) := by
    intro a b h
    have he := Quot.eqvGen_exact h
    clear h
    induction he with
    | rel a b h => exact h
    | refl a =>
      exact ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, ⟨Iso.refl _⟩⟩
    | symm a b _ ih =>
      obtain ⟨L, hL, i, j, ⟨e⟩⟩ := ih
      exact ⟨L, hL, j, i, ⟨e.symm⟩⟩
    | trans a b c _ _ ih₁ ih₂ =>
      obtain ⟨L, hL, i, j, ⟨e₁⟩⟩ := ih₁
      obtain ⟨M, hM, k, l, ⟨e₂⟩⟩ := ih₂
      obtain ⟨ptL⟩ := (fieldPoints hL).2
      obtain ⟨ptM⟩ := (fieldPoints hM).2
      obtain ⟨z, _, _⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := j) (g := k) ptL ptM ((fieldPoints b.isSpecOfField).1.elim _ _)
      let P : Scheme.{u} := Limits.pullback j k
      let f₁ : P ⟶ L := Limits.pullback.fst j k
      let f₂ : P ⟶ M := Limits.pullback.snd j k
      let n : Spec (P.residueField z) ⟶ P := P.fromSpecResidueField z
      let t : Spec (P.residueField z) ⟶ L := n ≫ f₁
      let s : Spec (P.residueField z) ⟶ M := n ≫ f₂
      have htj : t ≫ j = s ≫ k := by
        simp [t, s, f₁, f₂, Category.assoc, Limits.pullback.condition]
      refine ⟨Spec (P.residueField z), ⟨P.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        t ≫ i, s ≫ l, ⟨?_⟩⟩
      exact (pullComp t i a.x) ≪≫
        ((X.toSchPseudofunctor.map t.op.toLoc).toFunctor.mapIso e₁) ≪≫
        (pullComp t j b.x).symm ≪≫
        eqToIso (by rw [htj]) ≪≫
        (pullComp s k b.x) ≪≫
        ((X.toSchPseudofunctor.map s.op.toLoc).toFunctor.mapIso e₂) ≪≫
        (pullComp s l c.x).symm
  have natApp : ∀ {W L : Scheme.{u}} (r : StackInGroupoids.Hom (schemeStack W) X) (f : L ⟶ W),
      (r.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk f)) ≅
        (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          ((r.app ⟨op W⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 W)))) := by
    intro W L r f
    let x₀ : (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ := ULift.up (Discrete.mk (𝟙 W))
    have hmap : ((schemeStack W).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x₀ =
        ULift.up (Discrete.mk f) := by
      change ULift.up (Discrete.mk (f ≫ 𝟙 W)) = ULift.up (Discrete.mk f)
      simp
    let e := r.naturality f.op.toLoc
    have he : ((schemeStack W).toSchPseudofunctor.map f.op.toLoc ≫ r.app ⟨op L⟩).toFunctor.obj x₀ ≅
        (r.app ⟨op W⟩ ≫ X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x₀ := {
      hom := e.hom.toNatTrans.app x₀
      inv := e.inv.toNatTrans.app x₀
      hom_inv_id := by simp
      inv_hom_id := by simp
    }
    exact eqToIso (congrArg (r.app ⟨op L⟩).toFunctor.obj hmap.symm) ≪≫ he
  obtain ⟨L, hL, i, j, ⟨e⟩⟩ := commonExt _ _ hxy
  refine ⟨L, hL, i ≫ U.fromSpecResidueField x, j ≫ V.fromSpecResidueField y, ?_, ?_, ⟨?_⟩⟩
  · intro l
    rw [Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply x (i l)
  · intro l
    rw [Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply y (j l)
  · exact natApp p (i ≫ U.fromSpecResidueField x) ≪≫
      pullComp i (U.fromSpecResidueField x) _ ≪≫
      e ≪≫
      (pullComp j (V.fromSpecResidueField y) _).symm ≪≫
      (natApp q (j ≫ V.fromSpecResidueField y)).symm

end HodgeAtoms.Stack
