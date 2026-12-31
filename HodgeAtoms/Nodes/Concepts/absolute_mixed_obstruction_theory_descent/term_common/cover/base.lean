module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.cover.cell
public import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

/-- The common base of two stable pairs has a flat cover which is the pullback
of the first torsor and maps to the second torsor, compatibly with the
trivializations of both torsors over the classifying stack. -/
theorem goodPairCommonBaseCover {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (a c : EdidinGrahamStablePair (K := k) r v d)
    (hD : IsAlgebraicStack (a.common c (absoluteEdidinGrahamMixedSpaces q).baseAction).X) :
    let S := Spec (CommRingCat.of k)
    let B := (absoluteEdidinGrahamMixedSpaces q).baseAction
    let BT := (quotientStackOver (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))))
      (Over.mk (𝟙 S))).X
    let t₀ := fun b : EdidinGrahamStablePair (K := k) r v d =>
      schemeStackMap b.pair.torsorObject.E.hom
    let π₀ := fun b : EdidinGrahamStablePair (K := k) r v d =>
      schemeStackMap b.pair.torsorObject.π.left
    let s₁ : St (a.common c B).X ⟶ St (schemeStack a.pair.quotient.left) :=
      (a.commonFst c B).left ≫ (StackOver.twoFibreProductSnd B a.classifying).left
    let s₂ : St (a.common c B).X ⟶ St (schemeStack c.pair.quotient.left) :=
      (a.commonSnd c B).left ≫ (StackOver.twoFibreProductSnd B c.classifying).left
    ∀ (n : St (schemeStack S) ⟶ St BT)
      (triv₁ : (t₀ a ≫ n : St (schemeStack a.pair.torsorObject.E.left) ⟶ St BT) ≅
        π₀ a ≫ a.classifying.left)
      (triv₂ : (t₀ c ≫ n : St (schemeStack c.pair.torsorObject.E.left) ⟶ St BT) ≅
        π₀ c ≫ c.classifying.left),
      IsTwoCartesianWithCell (F := schemeStack S) (X := BT)
        (F' := schemeStack a.pair.torsorObject.E.left) (X' := schemeStack a.pair.quotient.left)
        n a.classifying.left (t₀ a) (π₀ a) triv₁ →
      IsTwoCartesianWithCell (F := schemeStack S) (X := BT)
        (F' := schemeStack c.pair.torsorObject.E.left) (X' := schemeStack c.pair.quotient.left)
        n c.classifying.left (t₀ c) (π₀ c) triv₂ →
      ∃ (V : StackInGroupoids.{0}) (_ : IsAlgebraicStack V)
        (b' : St V ⟶ St (a.common c B).X)
        (ρ₁ : St V ⟶ St (schemeStack a.pair.torsorObject.E.left))
        (ρ₂ : St V ⟶ St (schemeStack c.pair.torsorObject.E.left))
        (y₁ : b' ≫ s₁ ≅ ρ₁ ≫ π₀ a) (y₂ : b' ≫ s₂ ≅ ρ₂ ≫ π₀ c)
        (ζ : (ρ₂ ≫ t₀ c : St V ⟶ St (schemeStack S)) ≅ ρ₁ ≫ t₀ a),
        IsRepresentableWith (F := St V) (G := St (a.common c B).X) (HoldsViaSome @Flat) b' ∧
        IsTwoCartesianWithCell (F := (a.common c B).X) (X := schemeStack a.pair.quotient.left)
          (F' := V) (X' := schemeStack a.pair.torsorObject.E.left) s₁ (π₀ a) b' ρ₁ y₁ ∧
        ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : V.toSchPseudofunctor.obj T),
          (n.app T).toFunctor.map (cellAt ζ.hom T x) ≫
              cellAt triv₁.hom T ((ρ₁.app T).toFunctor.obj x) ≫
              (a.classifying.left.app T).toFunctor.map (cellAt y₁.inv T x) ≫
              cellAt (commonClassifyingCell B a c).hom T ((b'.app T).toFunctor.obj x) =
            cellAt triv₂.hom T ((ρ₂.app T).toFunctor.obj x) ≫
              (c.classifying.left.app T).toFunctor.map (cellAt y₂.inv T x) := by
  intro S B BT t₀ π₀ s₁ s₂ n triv₁ triv₂ _ cartc
  have gpd (Y : StackInGroupoids.{0}) : IsGroupoidValued Y.toSchPseudofunctor :=
    fun T => Y.isGroupoid T
  let V := twoFibreProductStack s₁ (π₀ a)
  let b' : St V ⟶ St (a.common c B).X := TauCeti.Stack.twoFiberProduct.fst.{1, 0} s₁ (π₀ a)
  let ρ₁ : St V ⟶ St (schemeStack a.pair.torsorObject.E.left) :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} s₁ (π₀ a)
  let y₁ : b' ≫ s₁ ≅ ρ₁ ≫ π₀ a := twoFibreProductComm.{0, 1} s₁ (π₀ a)
  have hV : IsAlgebraicStack V :=
    twoFibreProduct_isAlgebraicStack s₁ (π₀ a) hD
      (schemeStack_isAlgebraicStack _) (schemeStack_isAlgebraicStack _)
  have flatπ : AlgebraicGeometry.Flat a.pair.torsorObject.π.left :=
    IsFppfGTorsor.isFlat (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
      (π := a.pair.torsorObject.π)
  have flat : IsRepresentableWith (F := St V) (G := St (a.common c B).X)
      (HoldsViaSome @AlgebraicGeometry.Flat) b' :=
    twoFiberProductFst_isRepresentableWith_gen s₁ (π₀ a) (gpd _) (gpd _)
      (schemeStackMap_representableFlat a.pair.torsorObject.π.left)
  have cart : IsTwoCartesianWithCell (F := (a.common c B).X) (X := schemeStack a.pair.quotient.left)
      (F' := V) (X' := schemeStack a.pair.torsorObject.E.left) s₁ (π₀ a) b' ρ₁ y₁ := by
    refine isTwoCartesianWithCell_iff_points.2 ⟨?_, ?_, ?_⟩
    · intro W x y m m' h₁ h₂
      exact CategoryTheory.Limits.CategoricalPullback.hom_ext h₁ h₂
    · intro W x y α β h
      exact ⟨⟨α, β, h⟩, rfl, rfl⟩
    · intro W α β θ
      have : IsIso θ := by
        have := (schemeStack a.pair.quotient.left).isGroupoid W.as.unop
        exact IsGroupoid.all_isIso θ
      refine ⟨⟨α, β, asIso θ⟩, 𝟙 _, 𝟙 _, ?_⟩
      erw [(s₁.app W).toFunctor.map_id, ((π₀ a).app W).toFunctor.map_id, Category.id_comp,
        Category.comp_id]
      rfl
  let κ := commonClassifyingCell B a c
  let θ : (ρ₁ ≫ t₀ a) ≫ n ≅ (b' ≫ s₂) ≫ c.classifying.left :=
    Bicategory.associator ρ₁ (t₀ a) n ≪≫ Bicategory.whiskerLeftIso ρ₁ triv₁ ≪≫
      (Bicategory.associator ρ₁ (π₀ a) a.classifying.left).symm ≪≫
      Bicategory.whiskerRightIso y₁.symm a.classifying.left ≪≫
      Bicategory.associator b' s₁ a.classifying.left ≪≫ Bicategory.whiskerLeftIso b' κ ≪≫
      (Bicategory.associator b' s₂ c.classifying.left).symm
  have hθ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : V.toSchPseudofunctor.obj T) :
      cellAt θ.hom T x =
        cellAt triv₁.hom T ((ρ₁.app T).toFunctor.obj x) ≫
          (a.classifying.left.app T).toFunctor.map (cellAt y₁.inv T x) ≫
          cellAt κ.hom T ((b'.app T).toFunctor.obj x) := by
    have h : 𝟙 _ ≫ cellAt triv₁.hom T ((ρ₁.app T).toFunctor.obj x) ≫ 𝟙 _ ≫
        (a.classifying.left.app T).toFunctor.map (cellAt y₁.inv T x) ≫ 𝟙 _ ≫
        cellAt κ.hom T ((b'.app T).toFunctor.obj x) ≫ 𝟙 _ =
        cellAt triv₁.hom T ((ρ₁.app T).toFunctor.obj x) ≫
          (a.classifying.left.app T).toFunctor.map (cellAt y₁.inv T x) ≫
          cellAt κ.hom T ((b'.app T).toFunctor.obj x) := by
      simp only [Category.id_comp, Category.comp_id]
    exact h
  obtain ⟨ρ₂, ζ, β, hlift⟩ := exists_lift_of_withCell cartc (ρ₁ ≫ t₀ a) (b' ≫ s₂) θ
  refine ⟨V, hV, b', ρ₁, ρ₂, y₁, β.symm, ζ, flat, cart, fun T x => ?_⟩
  refine (congrArg (fun m => _ ≫ m) (hθ T x)).symm.trans ?_
  exact hlift T x

end HodgeAtoms
