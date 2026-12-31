module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_along
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_lift

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtensionTotalComparison
set_option cleanup.letToHave false

/-- Postcomposition by one vertical torsor arrow preserves the lift and works
simultaneously for every equivariant map between the two actions. -/
theorem mixedCanonicalTorsorMap_adjusted_vertical {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (X Y : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) X.val)
    (D : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) Y.val) :
    let S := Spec (CommRingCat.of k)
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let qX := stackActionQuotientForget G X A
    let qY := stackActionQuotientForget G Y D
    let PX := stackActionQuotientSlicePresentation G X A
    let PY := stackActionQuotientSlicePresentation G Y D
    let WX := Pseudofunctor.CoGrothendieck.map (a.toQuotient qX).left ⋙
      sliceExtensionTotalComparison PX.1 ⋙ PX.2.val.functor
    let WY := Pseudofunctor.CoGrothendieck.map (a.toQuotient qY).left ⋙
      sliceExtensionTotalComparison PY.1 ⋙ PY.2.val.functor
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    ∀ (δ : t ⟶ t), δ.base = 𝟙 t.base →
    ∃ σ : WX ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t,
      (∀ x, (totalProj H).IsHomLift
        (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (σ.app x)) ∧
      ∀ f : A.action ⟶ D.action,
    let ε := stackActionMixedQuotientMapAlong G X A a.classifying Y D f
    ∀ x : (a.mixed qX).X.toSchPseudofunctor.CoGrothendieck,
      ∃ e : WY.obj ((Pseudofunctor.CoGrothendieck.map ε.left).obj x) ≅
          (stackActionQuotientTotalMap G f).obj (WX.obj x),
        (totalProj H).IsHomLift (𝟙 x.base) e.hom.base ∧
        e.hom.base ≫ σ.app x =
          (mixedCanonicalTorsorMap a Y D).app ((Pseudofunctor.CoGrothendieck.map ε.left).obj x) ≫ δ := by
  intro S G qX qY PX PY WX WY H t δ hδ
  refine ⟨mixedCanonicalTorsorMap a X A ≫ (Functor.const _).map δ, ?_, ?_⟩
  · intro x
    have hd : (totalProj H).IsHomLift (𝟙 a.pair.quotient.left) δ := by
      refine IsHomLift.of_fac (p := totalProj H) _ _ rfl rfl ?_
      change 𝟙 a.pair.quotient.left = eqToHom _ ≫ δ.base.left ≫ eqToHom _
      rw [hδ]
      change 𝟙 a.pair.quotient.left = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      rw [Category.id_comp, Category.id_comp]
    have hx := mixedCanonicalTorsorMap_isHomLift a X A x
    have hh := IsHomLift.comp (p := totalProj H)
      (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as)
      (𝟙 a.pair.quotient.left) ((mixedCanonicalTorsorMap a X A).app x) δ
    rw [Category.comp_id] at hh
    exact hh
  · intro f ε x
    obtain ⟨e, hv, he⟩ := mixedCanonicalTorsorMap_along_vertical a X Y A D f x
    exact ⟨e, hv, (Category.assoc _ _ δ).symm.trans (congrArg (· ≫ δ) he)⟩

end HodgeAtoms.Stack
