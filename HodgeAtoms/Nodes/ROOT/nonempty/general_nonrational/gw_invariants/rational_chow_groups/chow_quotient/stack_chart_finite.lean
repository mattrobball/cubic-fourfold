module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_bijection
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points
public import Mathlib.AlgebraicGeometry.Artinian
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_representable_comp

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

open Classical in
/-- The composite of a normalization with the closed inclusion is finite
representable. -/
@[blueprint "stack_chart_finite"]
theorem stack_chart_finite {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack X)
    (ν : normalizationDatum X W) :
    let p : ν.source.toOver ⟶ X.toOver := ν.nu ≫ ClosedSubstack.inclusionOver X W.W
    IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (V : Scheme.{u}) (e : yoneda.obj V ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      p.left := by
  intro p
  let f := ν.nu.left
  let g := (ClosedSubstack.inclusionOver X W.W).left
  have hp : p.left = f.vcomp g := rfl
  rw [hp]
  have hf : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      f :=
    ⟨ν.finite.1, ν.finite.2.1, fun T t =>
      let ⟨R, hR⟩ := ν.finite.2.2 T t
      ⟨R, (finite_presheaf_iff R.toBase).mp hR⟩⟩
  have hg : IsClosedImmersion (X := W.W.toStack) (Y := X.X) g :=
    W.W.isClosedImmersion
  refine IsRepresentableWith.finite_comp f g hf ⟨hg.1, hg.2.1, ?_⟩
  intro T t
  obtain ⟨Rg, hRg⟩ := hg.2.2 T t
  have hZ : ∃ (Z : Scheme.{u}) (eg : yoneda.obj Z ≅ Rg.space),
      AlgebraicGeometry.IsClosedImmersion (yoneda.preimage (eg.hom ≫ Rg.toBase)) := by
    let Z := hRg.rep.pullback (𝟙 (yoneda.obj T))
    have pb : IsPullback (hRg.rep.fst (𝟙 (yoneda.obj T)))
        (yoneda.map (hRg.rep.snd (𝟙 (yoneda.obj T)))) Rg.toBase (𝟙 (yoneda.obj T)) :=
      hRg.rep.isPullback (𝟙 (yoneda.obj T))
    let eg : yoneda.obj Z ≅ Rg.space :=
      pb.isoIsPullback Rg.space (yoneda.obj T) (IsPullback.id_horiz Rg.toBase)
    have heg : eg.hom ≫ Rg.toBase = yoneda.map (hRg.rep.snd (𝟙 (yoneda.obj T))) :=
      pb.isoIsPullback_hom_snd Rg.space (yoneda.obj T) (IsPullback.id_horiz Rg.toBase)
    refine ⟨Z, eg, ?_⟩
    rw [heg, yoneda.preimage_map]
    exact hRg.property_snd (𝟙 (yoneda.obj T))
  obtain ⟨Z, eg, hcl⟩ := hZ
  have : AlgebraicGeometry.IsClosedImmersion (yoneda.preimage (eg.hom ≫ Rg.toBase)) := hcl
  have hfin : IsFinite (yoneda.preimage (eg.hom ≫ Rg.toBase)) := inferInstance
  exact ⟨Rg, Z, eg, hfin⟩

end HodgeAtoms.Stack
