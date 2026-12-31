module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceProjectionChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceMateChange
public section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory Opposite Limits

universe w t s

set_option quotPrecheck false in
local notation "ŷ(" J ", " X ")" => (presheafToSheaf J (Type _)).obj (yoneda.obj X)

set_option quotPrecheck false in
local notation "δ(" J ", " X ")" =>
  ((sheafificationAdjunction J (Type _)).unit.app (yoneda.obj X)).app (op X) (𝟙 X)

/-- Evaluate a direct image mate by restricting the original section
along the flat arrow of tests. -/
theorem chartSliceSection_change {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {U U' : C} {V V' : D} (a : U' ⟶ U) (b : V' ⟶ V)
    [HasWeakSheafify (J.over U) (Type w)] [HasWeakSheafify (J.over U') (Type w)]
    [HasWeakSheafify (K.over V) (Type w)] [HasWeakSheafify (K.over V') (Type w)]
    (u : GeometricMorphism (J.over U) (K.over V))
    (v : GeometricMorphism (J.over U') (K.over V'))
    {B : Over U} {B' : Over U'} {W : Over V} {W' : Over V'}
    (g : (Over.map a).obj B' ⟶ B) (f : (Over.map b).obj W' ⟶ W)
    (ρ : u.L.obj ŷ(J.over U, B) ≅ ŷ(K.over V, W))
    (ρ' : v.L.obj ŷ(J.over U', B') ≅ ŷ(K.over V', W')) :
    let P := (Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U)
    let Q := (Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)
    ∀ (ν : P ⋙ v.L ⟶ u.L ⋙ Q)
      (k : ŷ(J.over U', B') ⟶ P.obj ŷ(J.over U, B))
      (l : ŷ(K.over V', W') ⟶ Q.obj ŷ(K.over V, W)),
    k.hom.app (op B') δ(J.over U', B') = (ŷ(J.over U, B)).obj.map g.op δ(J.over U, B) →
    l.hom.app (op W') δ(K.over V', W') = (ŷ(K.over V, W)).obj.map f.op δ(K.over V, W) →
    v.L.map k ≫ ν.app _ ≫ Q.map ρ.hom = ρ'.hom ≫ l →
    ∀ (M : Sheaf (K.over V) (Type w)) (x : (u.R.obj M).obj.obj (op B)),
    let z : P.obj (u.R.obj M) ⟶ v.R.obj (Q.obj M) := v.adj.homEquiv _ _ (ν.app (u.R.obj M) ≫ Q.map (u.adj.counit.app M))
    evaluateDirectImageSection v (F := Q.obj M) (ρ'.inv.hom.app (op W') δ(K.over V', W'))
        (z.hom.app (op B') ((u.R.obj M).obj.map g.op x)) =
      M.obj.map f.op (evaluateDirectImageSection u (F := M)
        (ρ.inv.hom.app (op W) δ(K.over V, W)) x) := by
  intro P Q ν k l hk hl h M x z
  let y := ((sheafificationAdjunction (J.over U) (Type w)).homEquiv _ _).symm
    (yonedaEquiv.symm x)
  have hy : y.hom.app (op B) δ(J.over U, B) = x := by
    change yonedaEquiv ((sheafificationAdjunction (J.over U) (Type w)).homEquiv _ _ y) = x
    exact (congrArg yonedaEquiv (Equiv.apply_symm_apply _ _)).trans (Equiv.apply_symm_apply _ _)
  have hy' : ((sheafificationAdjunction (J.over U') (Type w)).homEquiv _ _).symm
      (yonedaEquiv.symm (z.hom.app (op B') ((u.R.obj M).obj.map g.op x))) = k ≫ P.map y ≫ z := by
    apply (Equiv.symm_apply_eq _).mpr
    apply (Equiv.symm_apply_eq _).mpr
    change _ = z.hom.app (op B') (y.hom.app (op ((Over.map a).obj B')) (k.hom.app (op B') δ(J.over U', B')))
    rw [hk, NatTrans.naturality_apply, hy]
  have hm := chartSliceMate_change u.adj v.adj ν ρ ρ' k l h y
  unfold evaluateDirectImageSection
  rw [hy']
  let t := ρ.inv ≫ (u.adj.homEquiv _ _).symm y
  refine (congrArg (fun r => r.hom.app (op W') δ(K.over V', W')) hm).trans ?_
  change t.hom.app (op ((Over.map b).obj W')) (l.hom.app (op W') δ(K.over V', W')) =
    M.obj.map f.op (t.hom.app (op W) δ(K.over V, W))
  rw [hl, NatTrans.naturality_apply]

end HodgeAtoms.Stack.CotangentLocal
