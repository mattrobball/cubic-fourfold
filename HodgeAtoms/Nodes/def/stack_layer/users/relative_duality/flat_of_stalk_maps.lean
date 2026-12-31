module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Mathlib.RingTheory.RingHom.Flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.flat_of_stalk_maps.flat_stalk_relation_factorization
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.flat_of_stalk_maps.equationalFlat_of_pointwise_local_factorization

@[expose] public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe w

/-- Flatness of the stalk ring maps at a conservative family of points implies flatness
of the target structure sheaf as a module over the source sheaf of rings.
Adapted from AxiomMath/Stacks, StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleFlatTopos.lean,
Apache-2.0. -/
@[blueprint "flat_of_conservative_ring_stalk_maps"]
theorem flat_of_stalkMap_flat {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    : letI : J.HasSheafCompose (forget₂ CommRingCat RingCat.{w}) := inferInstance
      letI : HasWeakSheafify J AddCommGrpCat.{w} := inferInstance
      letI : J.WEqualsLocallyBijective AddCommGrpCat.{w} := inferInstance
      ∀ {R S : Sheaf J CommRingCat.{w}} (α : R ⟶ S)
        {P : ObjectProperty (GrothendieckTopology.Point.{w} J)}
        (hP : P.IsConservativeFamilyOfPoints)
        (hflat : ∀ (p : GrothendieckTopology.Point.{w} J), P p →
          RingHom.Flat (((p.sheafFiber (A := CommRingCat.{w})).map α).hom)),
        _root_.Flat R
          ((SheafOfModules.pushforward
            ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map α ≫
              (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app (ringCatSheaf S))).obj
            (SheafOfModules.unit (ringCatSheaf S))) := by
  intro R S α P _hP _hflat
  let M := (SheafOfModules.pushforward
    ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map α ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app (ringCatSheaf S))).obj
    (SheafOfModules.unit (ringCatSheaf S))
  refine equationalFlat_of_pointwise_local_factorization (J := J) R M _hP ?_
  intro U n a s hrel p hp x
  obtain ⟨V, g, y, hxy, htri⟩ :=
    flat_stalk_relation_factorization α _hflat n a s hrel p hp x
  obtain ⟨m, b, t, hs, ha⟩ := htri
  exact ⟨V, g, y, m, b, t, hxy, hs, ha⟩

end HodgeAtoms
