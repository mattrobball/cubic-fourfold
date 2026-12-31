module
public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Sites.Point.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api

/-!
# Germs of an arbitrary sheaf under the stalk identification of a pulled-back point

If a point `q` of `(C, J)` has stalk functor identified with `g⁻¹ ⋙ p⁻¹` for a geometric
morphism `g` and a point `p` of `(D, K)`, and the identification is known on germs of
direct-image sections through the counit (as in `exists_point_counit_germ_geometricMorphism`),
then it is known on germs of every sheaf: the germ of `s ∈ F(V)` goes to the `p`-germ of the
image of `p₀` under `g⁻¹` of the map `h_V^# ⟶ F` given by `s`.
-/

public section

open CategoryTheory Opposite Limits

namespace HodgeAtoms.Stack

universe w

/-- From the counit germ law of a point `q` with `q⁻¹ ≅ g⁻¹ ⋙ p⁻¹`, the identification sends
the germ of `s ∈ F(V)` at `y` to the `p`-germ of `g⁻¹(s^#)(p₀)`, where `κ(y)` is the germ
of `p₀`. -/
theorem toPresheafFiber_inverseImage_of_counit_germ
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K) (p : K.Point.{w}) (q : J.Point.{w})
    (e : q.sheafFiber (A := Type w) ≅ g.L ⋙ p.sheafFiber (A := Type w))
    (κ : q.fiber ≅ (yoneda ⋙ presheafToSheaf J (Type w) ⋙ g.L) ⋙ p.sheafFiber (A := Type w))
    (hP : ∀ (F : Sheaf K (Type w)) (V : C) (y : q.fiber.obj V) (t : (g.R.obj F).obj.obj (op V))
        (U : D) (z : p.fiber.obj U)
        (p₀ : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)),
        κ.hom.app V y = p.toPresheafFiber U z
          (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj p₀ →
        (p.sheafFiber (A := Type w)).map (g.adj.counit.app F)
            (e.hom.app (g.R.obj F) (q.toPresheafFiber V y (g.R.obj F).obj t)) =
          p.toPresheafFiber U z F.obj (evaluateDirectImageSection g p₀ t))
    (F : Sheaf J (Type w)) (V : C) (y : q.fiber.obj V) (s : F.obj.obj (op V))
    (U : D) (z : p.fiber.obj U)
    (p₀ : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (hy : κ.hom.app V y = p.toPresheafFiber U z
      (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj p₀) :
    e.hom.app F (q.toPresheafFiber V y F.obj s) =
      p.toPresheafFiber U z (g.L.obj F).obj
        ((g.L.map (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V) F).symm
          (yonedaEquiv.symm s))).hom.app (op U) p₀) := by
  let ξ := q.toPresheafFiber V y F.obj s
  have h1 := hP (g.L.obj F) V y ((g.adj.unit.app F).hom.app (op V) s) U z p₀ hy
  have hu : (g.adj.homEquiv F (g.L.obj F)) (𝟙 _) = g.adj.unit.app F := by
    rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]; exact Category.comp_id _
  have hT := evaluateDirectImageSection_transpose g (𝟙 (g.L.obj F)) p₀ s
  rw [hu, Category.comp_id] at hT
  rw [hT] at h1
  have hg : q.toPresheafFiber V y (g.R.obj (g.L.obj F)).obj
      ((g.adj.unit.app F).hom.app (op V) s) =
      (q.sheafFiber (A := Type w)).map (g.adj.unit.app F) ξ :=
    (ConcreteCategory.congr_hom
      (q.toPresheafFiber_naturality (A := Type w) (g.adj.unit.app F).hom V y) s).symm
  have hn : e.hom.app (g.R.obj (g.L.obj F))
      ((q.sheafFiber (A := Type w)).map (g.adj.unit.app F) ξ) =
      (p.sheafFiber (A := Type w)).map (g.L.map (g.adj.unit.app F)) (e.hom.app F ξ) :=
    ConcreteCategory.congr_hom (e.hom.naturality (g.adj.unit.app F)) ξ
  have ht : (p.sheafFiber (A := Type w)).map (g.adj.counit.app (g.L.obj F))
      ((p.sheafFiber (A := Type w)).map (g.L.map (g.adj.unit.app F)) (e.hom.app F ξ)) =
      e.hom.app F ξ := by
    have h := ConcreteCategory.congr_hom
      (congrArg (p.sheafFiber (A := Type w)).map (g.adj.left_triangle_components F))
      (e.hom.app F ξ)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h
    exact h
  rw [hg, hn, ht] at h1
  exact h1

end HodgeAtoms.Stack
