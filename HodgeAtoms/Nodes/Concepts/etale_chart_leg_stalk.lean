module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.is_etale_chart_germ_at
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import TauCeti.RingTheory.StrictHenselization.Algebra
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_chart_pullback_phi_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_chart_pullback_germ_square
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_etale_stalk_iso_of_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_map_flat_at_geometric_point

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A lift of a geometric point to a chart induces a lift of its image to the chart of the target,
compatible with the 2-cell between the charts. -/
private theorem exists_chartLift_image {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (x : GeometricPoint X')
    {U V : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) X)
    (b : StackInGroupoids.Hom (schemeStack V) X') (f : V ⟶ U)
    (ηsq : Iso (C := (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (b ≫ g) (schemeStackMap f ≫ a))
    (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk t)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))) :
    ∃ ηS : (a.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (t ≫ f))) ≅
        (g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          ((x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))),
      ((g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map ηT.hom) ≫ ηS.inv =
        ((ηsq.hom.as.app ⟨op (Spec (CommRingCat.of x.K))⟩).toNatTrans.app
          (ULift.up (Discrete.mk t))) ≫
          (a.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map
            (eqToHom ((rfl : ((schemeStackMap f).app
              ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk t)) =
                ULift.up (Discrete.mk (t ≫ f))))) := by
  have := X.isGroupoid (Spec (CommRingCat.of x.K))
  let c := ((ηsq.hom.as.app ⟨op (Spec (CommRingCat.of x.K))⟩).toNatTrans.app
    (ULift.up (Discrete.mk t))) ≫ (a.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map
      (eqToHom ((rfl : ((schemeStackMap f).app
        ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk t)) =
          ULift.up (Discrete.mk (t ≫ f)))))
  have hc : IsIso c := IsGroupoid.all_isIso c
  let γ := (g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso ηT
  exact ⟨(asIso c).symm ≪≫ γ, γ.hom_inv_id_assoc c⟩

/-- Let `g : X' → X` be a morphism of Deligne–Mumford stacks covered by a morphism `f : V → U` of
étale charts, `p` the point of the small étale site of `X'` at a geometric point `x`, and `ιV` a
chart germ at a lift of `x` to `V`. There are a point `q` of the small étale site of `X` at the image
of `x`, an identification `E` of the stalk functor at `q` with the inverse image along `g` followed
by the stalk functor at `p`, and a chart germ `ιU` at the image of the lift in `U` which identifies
the stalk at `q` with the strict henselization, such that the stalk at `p` of the structure map of
`g` carries `ιU` to `ιV` along the map of local rings of `f`. -/
@[blueprint "etale_chart_leg_stalk"]
theorem exists_chartLeg_stalk {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {U V : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (b : StackInGroupoids.Hom (schemeStack V) X')
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b) (f : V ⟶ U)
    (ηsq : Iso (C := (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (b ≫ g) (schemeStackMap f ≫ a))
    (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj (ULift.up (Discrete.mk t)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (ξ : ↥(Spec (CommRingCat.of x.K))) (y : ↥V) (hy : t ξ = y)
    (ιV : ↥(V.presheaf.stalk y) →+* ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
      (structureSheafCommRing X'.toSchPseudofunctor)))
    (hgermV : IsEtaleChartGermAt p x e V b t ηT ξ y ιV) :
    ∃ (q : GrothendieckTopology.Point.{u + 1} (etaleTopology X.toSchPseudofunctor))
      (eq : q.fiber ≅ geometricPointEtaleFiber
        ({ K := x.K, point := x.point.vcomp g } : GeometricPoint X).point)
      (E : q.sheafFiber (A := CommRingCat.{u + 1}) ≅
        Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism g hX hX').geometric ⋙
          p.sheafFiber (A := CommRingCat.{u + 1}))
      (ηS : (a.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (t ≫ f))) ≅
        (g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          ((x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))))
      (ιU : ↥(U.presheaf.stalk (f y)) →+* ↥((q.sheafFiber (A := CommRingCat.{u + 1})).obj
        (structureSheafCommRing X.toSchPseudofunctor)))
      (i : ↥((q.sheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing X.toSchPseudofunctor)) ≃+*
        ↥(TauCeti.StrictHenselization.algebra ↥(U.presheaf.stalk (f y))
          (SeparableClosure (IsLocalRing.ResidueField ↥(U.presheaf.stalk (f y)))))),
      IsEtaleChartGermAt q ({ K := x.K, point := x.point.vcomp g } : GeometricPoint X)
        eq U a (t ≫ f) ηS ξ (f y) ιU ∧
      i.toRingHom.comp ιU = algebraMap ↥(U.presheaf.stalk (f y))
        ↥(TauCeti.StrictHenselization.algebra ↥(U.presheaf.stalk (f y))
          (SeparableClosure (IsLocalRing.ResidueField ↥(U.presheaf.stalk (f y))))) ∧
      (((p.sheafFiber (A := CommRingCat.{u + 1})).map
          (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom).comp
        ((E.hom.app (structureSheafCommRing X.toSchPseudofunctor)).hom.comp ιU) =
        ιV.comp (f.stalkMap y).hom := by
  have hφs : ∀ (T : Scheme.{u}) (w : T ⟶ V),
      ((schemeStackMap f).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk w)) =
        ULift.up (Discrete.mk (w ≫ f)) := fun T w => rfl
  obtain ⟨ηS, hηS⟩ := exists_chartLift_image g x a b f ηsq t ηT
  obtain ⟨q, eq, E, hq, hEqVal, hθE⟩ :=
    transportedPoint_sheafFiber_of_charts g hX hX' p x e a ha b hb f ηsq.symm (t ≫ f) t rfl ηT
  obtain ⟨ξ₁, y₁, hy₁, ιU, i, lam, hgermU, hi, -, -⟩ :=
    stackEtaleStalkIso_of_chart hX q
      ({ K := x.K, point := x.point.vcomp g } : GeometricPoint X) eq U a ha (t ≫ f) ηS
  obtain rfl : ξ₁ = ξ := Subsingleton.elim ξ₁ ξ
  obtain rfl : f y = y₁ := by rw [← hy, ← hy₁, Scheme.Hom.comp_apply]
  exact ⟨q, eq, E, ηS, ιU, i, hgermU, hi,
    etaleChartPullback_germ_square g hX hX' p x e U a ha V b hb f (schemeStackMap f) hφs
      (etaleChartPullback_phi_eq f _ hφs) ηsq (t ≫ f) t rfl ηT ηS hηS ξ₁ y hy ιV hgermV
      q eq E hq hEqVal hθE ιU hgermU⟩

end HodgeAtoms.Stack
