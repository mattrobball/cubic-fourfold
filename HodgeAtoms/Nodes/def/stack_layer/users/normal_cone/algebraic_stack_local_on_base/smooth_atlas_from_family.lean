module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.local_fiber_atlases_cover
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
import HodgeAtoms.Nodes.«change».«4dc3bda2fc2f17511ff14076».coproduct_smooth_atlas_of_summands
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Smooth atlases of a jointly covering family of local fibre stacks assemble to a smooth atlas
of the total stack. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.smooth_atlas_from_family"]
theorem smoothAtlas_from_local_fiber_atlases
    {X E' : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) {I : Type u}
    (V : I → Scheme.{u})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) X)
    (hv_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (hv_joint : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ (i : I) (R : SpaceRep (v i) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (π' : StackInGroupoids.Hom E' X)
    (A : ∀ i, SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} π' (v i))) :
    Nonempty (SmoothAtlas E'.toSchPseudofunctor) := by
  have hv_smooth (i : I) : IsRepresentableWith (HoldsViaSome @Smooth) (v i) := by
    obtain ⟨hV, hG, h⟩ := (isRepresentableWith_iff _).mp (hv_etale i)
    refine (isRepresentableWith_iff _).mpr ⟨hV, hG, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := h T t
    obtain ⟨p, hp⟩ := (holdsViaSome_iff_exists _).mp hR
    exact ⟨R, (holdsViaSome_iff_exists _).mpr ⟨p, by infer_instance⟩⟩
  have hCover := localFiberAtlases_giveSmoothCover E'.isGroupoid V v hv_smooth hv_joint π' A
  have hAtlas := coproduct_smoothAtlas_of_summands E'
    (fun i => (A i).U)
    (fun i => Pseudofunctor.StrongTrans.vcomp (A i).map
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π' (v i)))
    hCover.1 hCover.2
  rcases hAtlas with ⟨atlas, _⟩
  exact ⟨atlas⟩

end HodgeAtoms.Stack
