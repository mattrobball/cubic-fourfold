module
public meta import HodgeAtoms.Blueprint.Attr

public import StacksFrontier.CategoryTheory.Sites.Point.OfToposPoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import StacksFrontier.CategoryTheory.Sites.Point.Topos

/-!
# Germs at the site point attached to a point of a topos

For a point `P` of the topos `Sh(C, J)` of an essentially small site, Stacks 00YA (2)
(`Stacks.PointOfTopos.sitePointOfEssentiallySmall`) gives a point of the site whose stalk
functor is identified with `P⁻¹`. We compute that identification on germs: the germ of a
section `s` of a sheaf `F` over `X` at `x ∈ P⁻¹(h_X^#)` goes to the image of `x` under the
sheaf map `h_X^# ⟶ F` attached to `s`.

For a geometric morphism `g` and a point `p` of the source site, the composite point gives a
point `q` of the target site with `q⁻¹ ≅ g⁻¹ ⋙ p⁻¹`; on germs of direct-image sections the
counit then acts by `evaluateDirectImageSection`.
-/

public section

open CategoryTheory Opposite Limits

namespace HodgeAtoms.Stack

universe w v' u'

/-- The identification `Φ⁻¹ ≅ P⁻¹` of Stacks 00YA (2) on germs: the germ of `s ∈ F(X)` at
`x ∈ P⁻¹(h_X^#)` goes to the image of `x` under the sheaf map `h_X^# ⟶ F` given by `s`. -/
theorem sheafFiberIsoInverseImageOfEssentiallySmall_hom_toPresheafFiber
    {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C} [LocallySmall.{w} C]
    [HasSheafify J (Type w)] (P : Stacks.PointOfTopos.{w, v', u'} J) [EssentiallySmall.{w} C]
    (F : Sheaf J (Type w)) (X : C) (x : P.sitePointOfEssentiallySmall.fiber.obj X)
    (s : F.obj.obj (op X)) :
    P.sheafFiberIsoInverseImageOfEssentiallySmall.hom.app F
        (P.sitePointOfEssentiallySmall.toPresheafFiber X x F.obj s) =
      P.inverseImage.map (((sheafificationAdjunction J (Type w)).homEquiv
        (shrinkYoneda.{w}.obj X) F).symm (shrinkYonedaEquiv.symm s)) x := by
  rw [Adjunction.homEquiv_counit, Functor.map_comp]
  have hcomp := P.presheafFiberComparisonAppOfEssentiallySmall_toPresheafFiber F.obj x s
  change P.inverseImage.map ((sheafificationAdjunction J (Type w)).counit.app F)
      (P.presheafFiberComparisonAppOfEssentiallySmall F.obj
        (P.sitePointOfEssentiallySmall.toPresheafFiber X x F.obj s)) = _
  rw [hcomp]
  rfl

/-- For a geometric morphism `g : Sh(D, K) → Sh(C, J)` and a point `p` of `(D, K)`, there is a
point `q` of `(C, J)` with `q⁻¹ ≅ g⁻¹ ⋙ p⁻¹` and fibre `V ↦ p⁻¹(g⁻¹(h_V^#))`, such that, on the
germ of a section `t` of `g_* F` at a point of the fibre that is the `p`-germ of `p₀`, the counit
of `g⁻¹ ⊣ g_*` gives the `p`-germ of the evaluation of `t` at `p₀`. -/
theorem exists_point_counit_germ_geometricMorphism
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K) (p : K.Point.{w}) :
    ∃ (q : J.Point.{w}) (e : q.sheafFiber (A := Type w) ≅ g.L ⋙ p.sheafFiber (A := Type w))
      (κ : q.fiber ≅ (yoneda ⋙ presheafToSheaf J (Type w) ⋙ g.L) ⋙ p.sheafFiber (A := Type w)),
      ∀ (F : Sheaf K (Type w)) (V : C) (y : q.fiber.obj V) (t : (g.R.obj F).obj.obj (op V))
        (U : D) (z : p.fiber.obj U)
        (p₀ : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)),
        κ.hom.app V y = p.toPresheafFiber U z
          (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj p₀ →
        (p.sheafFiber (A := Type w)).map (g.adj.counit.app F)
            (e.hom.app (g.R.obj F) (q.toPresheafFiber V y (g.R.obj F).obj t)) =
          p.toPresheafFiber U z F.obj (evaluateDirectImageSection g p₀ t) := by
  let gtop : Stacks.MorphismOfTopoi (Sheaf K (Type w)) (Sheaf J (Type w)) :=
    { pushforward := g.R
      inverseImage := g.L
      adj := g.adj
      preservesFiniteLimits := g.preservesFiniteLimits }
  let cp : Stacks.PointOfTopos.{w} J :=
    gtop.comp (Stacks.CategoryTheory.GrothendieckTopology.Point.pointOfTopos p)
  refine ⟨cp.sitePointOfEssentiallySmall, cp.sheafFiberIsoInverseImageOfEssentiallySmall,
    Functor.isoWhiskerRight
      (Functor.isoWhiskerRight shrinkYonedaIsoYoneda (presheafToSheaf J (Type w) ⋙ g.L))
      (p.sheafFiber (A := Type w)), ?_⟩
  intro F V y t U z p₀ hy
  have hy' : (p.sheafFiber (A := Type w)).map
      (g.L.map ((presheafToSheaf J (Type w)).map (shrinkYonedaIsoYoneda.hom.app V))) y =
      p.toPresheafFiber U z
        (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj p₀ := hy
  have h1 := sheafFiberIsoInverseImageOfEssentiallySmall_hom_toPresheafFiber cp
    (g.R.obj F) V y t
  have hsh : shrinkYonedaEquiv.symm t =
      shrinkYonedaIsoYoneda.hom.app V ≫ yonedaEquiv.symm t := by
    apply shrinkYonedaEquiv.injective
    rw [Equiv.apply_symm_apply, shrinkYonedaEquiv_comp, shrinkYonedaEquiv_apply]
    simp [shrinkYonedaIsoYoneda_hom_app, yonedaEquiv_symm_app_apply]
  have hs : ((sheafificationAdjunction J (Type w)).homEquiv
        (shrinkYoneda.{w}.obj V) (g.R.obj F)).symm (shrinkYonedaEquiv.symm t) =
      (presheafToSheaf J (Type w)).map (shrinkYonedaIsoYoneda.hom.app V) ≫
        ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V) (g.R.obj F)).symm
          (yonedaEquiv.symm t) := by
    rw [hsh, Adjunction.homEquiv_naturality_left_symm]
  have hmor : g.L.map (((sheafificationAdjunction J (Type w)).homEquiv
        (shrinkYoneda.{w}.obj V) (g.R.obj F)).symm (shrinkYonedaEquiv.symm t)) ≫
        g.adj.counit.app F =
      g.L.map ((presheafToSheaf J (Type w)).map (shrinkYonedaIsoYoneda.hom.app V)) ≫
        (g.adj.homEquiv _ F).symm
          (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V) (g.R.obj F)).symm
            (yonedaEquiv.symm t)) := by
    rw [hs, g.adj.homEquiv_counit, Functor.map_comp, Category.assoc]
  have key : (p.sheafFiber (A := Type w)).map (g.adj.counit.app F)
        ((p.sheafFiber (A := Type w)).map (g.L.map (((sheafificationAdjunction J (Type w)).homEquiv
          (shrinkYoneda.{w}.obj V) (g.R.obj F)).symm (shrinkYonedaEquiv.symm t))) y) =
      (p.sheafFiber (A := Type w)).map ((g.adj.homEquiv _ F).symm
          (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V) (g.R.obj F)).symm
            (yonedaEquiv.symm t)))
        ((p.sheafFiber (A := Type w)).map
          (g.L.map ((presheafToSheaf J (Type w)).map (shrinkYonedaIsoYoneda.hom.app V))) y) := by
    have h2 := congrArg (fun φ => (p.sheafFiber (A := Type w)).map φ y) hmor
    simp only [Functor.map_comp] at h2
    exact h2
  rw [hy'] at key
  refine (congrArg ((p.sheafFiber (A := Type w)).map (g.adj.counit.app F)) h1).trans
    (key.trans ?_)
  exact ConcreteCategory.congr_hom (p.toPresheafFiber_naturality (A := Type w)
    ((sheafToPresheaf K (Type w)).map ((g.adj.homEquiv _ F).symm
      (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V) (g.R.obj F)).symm
        (yonedaEquiv.symm t)))) U z) p₀

end HodgeAtoms.Stack
