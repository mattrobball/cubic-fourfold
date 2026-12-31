module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.chow_comp
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torus_chow
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.product_twist_lift
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.torus_product
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.product_projection
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.chow_transport
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.chow_lift
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.test_scheme_torsor
import HodgeAtoms.Nodes.def.chow.eg_triple_chow_pullbacks.linear_action_bundle_torus

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" m ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin m))

set_option backward.isDefEq.respectTransparency false

/-- The flat pullback of a split torus projection in the two ranks of the graph. -/
theorem torusPairProjection_chow_bijective (m : ℕ) (hm : m = 1 ∨ m = 2)
    (X : StackOver S) (hX : IsSeparatedDMFiniteType X) :
    let W := groupSchemeActionProduct (GT(m)).X X
    let p : StackOver.Hom W X := Over.homMk (groupSchemeActionProjectionPseudofunctor (GT(m)).X X) rfl
    ∃ (hW : IsSeparatedDMFiniteType W) (hp : IsFlatMorphismDMStacks p.left)
      (dp : IsPureRelativeDimensionDMStacks p.left m),
      ∀ k, Function.Bijective (rationalChowFlatPullback hW hX p hp m dp k) := by
  rcases hm with rfl | rfl
  · exact torusProjection_chow_bijective X hX
  intro W p
  let U := (GT(1)).X
  let Y := groupSchemeActionProduct U X
  let Z := groupSchemeActionProduct U Y
  let a : StackOver.Hom Y X := Over.homMk (groupSchemeActionProjectionPseudofunctor U X) rfl
  let b : StackOver.Hom Z Y := Over.homMk (groupSchemeActionProjectionPseudofunctor U Y) rfl
  let ba : StackOver.Hom Z X :=
    Over.homMk (b.left ≫ a.left) (by rw [Category.assoc, Over.w a, Over.w b])
  obtain ⟨hY, ha, da, ia⟩ := torusProjection_chow_bijective X hX
  obtain ⟨hZ, hb, db, ib⟩ := torusProjection_chow_bijective Y hY
  obtain ⟨h, d, j⟩ := rationalChowFlatPullback_bijective_comp hZ hY hX b a hb ha 1 1 db da ib ia
  obtain ⟨l,r,hl,sq⟩ := torusPairPullback
  obtain ⟨e,he,⟨i⟩⟩ := torusProductProjection_equiv (GT(1)).X (GT(2)).X l r sq hl X
  exact rationalChowFlatPullback_bijective_transport hZ hX ba p 2 h d j e he i

/-- Projection-preserving reparametrization does not affect Chow pullback. -/
theorem mixedProjectionTwist_chowLowRank (m : ℕ) (hm : m = 1 ∨ m = 2)
    {Q B : StackOver S}
    (q : StackOver.Hom Q (quotientStackOver (GT(m)).X (Over.mk (𝟙 S))))
    (c : StackOver.Hom B (quotientStackOver (GT(m)).X (Over.mk (𝟙 S))))
    (hM : IsSeparatedDMFiniteType (StackOver.twoFibreProduct q c))
    (τ : StackOver.Hom (StackOver.twoFibreProduct q c) (StackOver.twoFibreProduct q c))
    (hb : τ.left.vcomp (StackOver.twoFibreProductSnd q c).left =
      (StackOver.twoFibreProductSnd q c).left)
    (hq : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.twoFibreProduct q c).X.toSchPseudofunctor) (G := Q.X.toSchPseudofunctor))
        (τ.left.vcomp (StackOver.twoFibreProductFst q c).left)
        (StackOver.twoFibreProductFst q c).left))
    (heq : τ.left.IsFiberwiseEquiv)
    (flat : IsFlatMorphismDMStacks τ.left) (pure : IsPureRelativeDimensionDMStacks τ.left 0)
    (k : ℤ) (z : rationalChowGroup (StackOver.twoFibreProduct q c).X k) :
    rationalChowReindex (Int.add_zero k) (rationalChowFlatPullback hM hM τ flat 0 pure k z) = z := by
  let X := StackOver.twoFibreProduct q c
  let W := groupSchemeActionProduct (GT(m)).X X
  let p : StackOver.Hom W X := Over.homMk (groupSchemeActionProjectionPseudofunctor (GT(m)).X X) rfl
  have : IsCommMonObj (GT(m)).X := splitTorus_groupScheme_isCommMonObj m
  have : IsAffineHom (GT(m)).X.hom := splitTorus_isAffineHom m
  obtain ⟨A, u, e, hu, he, ⟨iu⟩, ⟨ip⟩, ⟨ia⟩⟩ :=
    twoFiberProduct_twist_product_lift GT(m) q c τ hb hq heq
  obtain ⟨hW, hp, dp, bij⟩ := torusPairProjection_chow_bijective m hm X hM
  obtain ⟨_, ha, da, sur⟩ :=
    rationalChowFlatPullback_bijective_transport hW hM p A m hp dp bij u hu iu
  exact rationalChowFlatPullback_eq_self_of_lift hW hM p A m hp dp ha da
    τ flat pure e he ip ia k (bij k).1 (sur k).2 z

end HodgeAtoms.Stack
