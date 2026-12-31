module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.RingTheory.RingHom.Flat
import HodgeAtoms.Nodes.Concepts.etale_chart_cube
import HodgeAtoms.Nodes.Concepts.etale_chart_leg_stalk
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.repEtale_to_repSmooth
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_etale_stalk_iso_of_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_map_flat_at_geometric_point

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped CategoryTheory.Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Let `ρ : U → V` be a morphism of Deligne–Mumford stacks and `p` the point of the small étale site
of `U` at a geometric point `x`. There are a point `q` of the small étale site of `V` at the image of
`x` and an identification of the stalk functor at `q` on sheaves of rings with the inverse image
along `ρ` followed by the stalk functor at `p`. -/
@[blueprint "dm_geometric_point_pushforward"]
theorem exists_geometricPoint_pushforward {V U : StackInGroupoids.{u}}
    (ρ : StackInGroupoids.Hom U V) (hV : IsDeligneMumford V) (hU : IsDeligneMumford U)
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology U.toSchPseudofunctor))
    (x : GeometricPoint U) (e : p.fiber ≅ geometricPointEtaleFiber x.point) :
    ∃ q : GrothendieckTopology.Point.{u + 1} (etaleTopology V.toSchPseudofunctor),
      Nonempty (q.fiber ≅ geometricPointEtaleFiber
        ({ K := x.K, point := x.point.vcomp ρ } : GeometricPoint V).point) ∧
      Nonempty (q.sheafFiber (A := CommRingCat.{u + 1}) ≅
        Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism ρ hV hU).geometric ⋙
          p.sheafFiber (A := CommRingCat.{u + 1})) := by
  obtain ⟨V₀, aV, hVE, hVS⟩ := hV.exists_etale_atlas
  obtain ⟨U₀, a, m, -, -, hm, hUE, hUS⟩ := exists_fibreProduct_chart ρ hU hV aV hVE
  obtain ⟨t, ⟨ηT⟩⟩ := SmoothAtlas.lift_geometricPoint
    (⟨U₀, _, repEtale_to_repSmooth _ hUE, hUS hVS⟩ : SmoothAtlas U.toSchPseudofunctor) x.K
    ((x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
      (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
  obtain ⟨ξ, z, hz, ιU, -, -, gU, -, -, -⟩ :=
    stackEtaleStalkIso_of_chart hU p x e U₀ _ hUE t ηT
  obtain ⟨q, eq, E, -⟩ := exists_chartLeg_stalk ρ hV hU p x e aV hVE _ hUE m
    (chartSquareIso ρ aV a ≪≫ Bicategory.whiskerRightIso (eqToIso hm) aV) t ηT ξ z hz ιU gU
  exact ⟨q, ⟨eq⟩, ⟨E⟩⟩

/-- For morphisms `ρ : U → V` and `v : V → S` of Deligne–Mumford stacks with `v` flat and
representable by algebraic spaces, the inverse image along `ρ` of the structure map of `v` is flat on
the stalks at geometric points of `U`. -/
@[blueprint "dm_inverse_image_stalk_flat"]
theorem inverseImage_structureMap_stalk_flat {S V U : StackInGroupoids.{u}}
    (v : StackInGroupoids.Hom V S) (ρ : StackInGroupoids.Hom U V) (hS : IsDeligneMumford S)
    (hV : IsDeligneMumford V) (hU : IsDeligneMumford U)
    (hv : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) v)
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology U.toSchPseudofunctor))
    (x : GeometricPoint U) (e : p.fiber ≅ geometricPointEtaleFiber x.point) :
    RingHom.Flat (((p.sheafFiber (A := CommRingCat.{u + 1})).map
      ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism ρ hV hU).geometric).map
        (inducedEtaleRingedToposMorphism v hS hV).structureMap)).hom) := by
  obtain ⟨q, ⟨eq⟩, ⟨E⟩⟩ := exists_geometricPoint_pushforward ρ hV hU p x e
  have hq := structureMap_stalk_flat v hS hV hv q _ eq
  have hE : (p.sheafFiber (A := CommRingCat.{u + 1})).map
      ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism ρ hV hU).geometric).map
        (inducedEtaleRingedToposMorphism v hS hV).structureMap) =
      E.inv.app _ ≫ (q.sheafFiber (A := CommRingCat.{u + 1})).map
        (inducedEtaleRingedToposMorphism v hS hV).structureMap ≫ E.hom.app _ := by
    exact ((E.app _).eq_inv_comp).mpr (E.hom.naturality _).symm
  rw [hE, CommRingCat.hom_comp, CommRingCat.hom_comp]
  exact ((RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (E.inv.app _))).comp
    hq).comp (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (E.hom.app _)))

end HodgeAtoms.Stack
