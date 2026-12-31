module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso

@[expose] public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For every morphism of small ringed topoi φ : (Sh(D,K),S) → (Sh(C,J),R), construct the strong monoidal functor structure (modulePullback R S φ).Monoidal from the mate oplax monoidal structure of modulePullbackDirectImageAdjunction and moduleDirectImageLaxMonoidal together with the invertibility of its unit and tensor comparison maps. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3", instance_reducible]
noncomputable def modulePullbackMonoidal
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    (modulePullback R S φ).Monoidal := by
  letI := moduleDirectImageLaxMonoidal R S φ
  letI : (modulePullback R S φ).OplaxMonoidal :=
    (modulePullbackDirectImageAdjunction R S φ).leftAdjointOplaxMonoidal
  haveI : IsIso (Functor.OplaxMonoidal.η (modulePullback R S φ)) :=
    (modulePullbackOplaxMonoidalIsIso R S φ).1
  haveI : ∀ M N : SheafOfModules.{w} (ringCatSheaf R),
      IsIso (Functor.OplaxMonoidal.δ (modulePullback R S φ) M N) :=
    (modulePullbackOplaxMonoidalIsIso R S φ).2
  exact Functor.Monoidal.ofOplaxMonoidal (modulePullback R S φ)

end CategoryTheory.Sheaf
