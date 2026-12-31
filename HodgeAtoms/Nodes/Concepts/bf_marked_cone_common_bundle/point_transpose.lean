module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
public import Mathlib.CategoryTheory.Sites.Continuous
public section
open CategoryTheory CategoryTheory.Sheaf Opposite
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false in
/-- The chart identity, regarded as a point of a reindexed sheafified
representable, evaluates every transpose at the original section. -/
theorem markedPointTranspose {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K) (F : D ⥤ C) [F.IsContinuous K J]
    (e : g.L ≅ F.sheafPushforwardContinuous (Type w) K J) (V : D) :
    ∃ p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (F.obj V)))).obj.obj (op V),
      ∀ (X : Sheaf J (Type w)) (Y : Sheaf K (Type w)) (f : g.L.obj X ⟶ Y)
        (x : X.obj.obj (op (F.obj V))),
        evaluateDirectImageSection g p (((g.adj.homEquiv X Y) f).hom.app (op (F.obj V)) x) =
          f.hom.app (op V) ((e.inv.app X).hom.app (op V) x) := by
  let W := F.obj V
  let a := sheafificationAdjunction J (Type w)
  let T := (presheafToSheaf J (Type w)).obj (yoneda.obj W)
  let u := (a.unit.app (yoneda.obj W)).app (op W) (𝟙 W)
  refine ⟨(e.inv.app T).hom.app (op V) u, ?_⟩
  intro X Y f x
  rw [evaluateDirectImageSection_transpose]
  let b := (a.homEquiv (yoneda.obj W) X).symm (yonedaEquiv.symm x)
  have h := (a.homEquiv (yoneda.obj W) X).apply_symm_apply (yonedaEquiv.symm x)
  rw [Adjunction.homEquiv_unit] at h
  have hb : b.hom.app (op W) u = x :=
    (congrArg (fun k : yoneda.obj W ⟶ X.obj => k.app (op W) (𝟙 W)) h).trans
      (yonedaEquiv.apply_symm_apply x)
  apply congrArg (f.hom.app (op V))
  have hn := congrArg (fun k => k.hom.app (op V) u) (e.inv.naturality b)
  exact hn.symm.trans (congrArg ((e.inv.app X).hom.app (op V)) hb)

end HodgeAtoms.Stack
