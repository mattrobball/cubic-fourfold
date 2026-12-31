module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
import TauCeti.Topology.Irreducible
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- An isomorphism of Noetherian schemes restricts to an isomorphism between the reduced
irreducible-component subschemes over corresponding irreducible components, compatible with
the inclusions into the ambient schemes. -/
@[blueprint "irreducible_component_iso_of_scheme_iso"]
theorem irreducibleComponentIso_of_scheme_iso {N N' : Scheme.{0}} [AlgebraicGeometry.IsNoetherian N]
    [AlgebraicGeometry.IsNoetherian N'] (E : N ≅ N') (W : irreducibleComponents N)
    (W' : irreducibleComponents N')
    (hW' : (W' : Set N') = E.hom '' (W : Set N))
    (hred : AlgebraicGeometry.IsReduced (N.irreducibleComponent W.1 W.2))
    (hred' : AlgebraicGeometry.IsReduced (N'.irreducibleComponent W'.1 W'.2)) :
    ∃ j : N.irreducibleComponent W.1 W.2 ≅ N'.irreducibleComponent W'.1 W'.2,
      j.hom ≫ N'.irreducibleComponentι W'.1 W'.2 =
        N.irreducibleComponentι W.1 W.2 ≫ E.hom := by
  haveI : AlgebraicGeometry.IsReduced (N.irreducibleComponent W.1 W.2) := hred
  haveI : AlgebraicGeometry.IsReduced (N'.irreducibleComponent W'.1 W'.2) := hred'
  let ιW : N.irreducibleComponent W.1 W.2 ⟶ N := N.irreducibleComponentι W.1 W.2
  let ιW' : N'.irreducibleComponent W'.1 W'.2 ⟶ N' :=
    N'.irreducibleComponentι W'.1 W'.2
  have hr : Set.range ιW = (W : Set N) :=
    Stacks.AlgebraicGeometry.range_irreducibleComponentι N W.1 W.property
  have hr' : Set.range ιW' = (W' : Set N') :=
    Stacks.AlgebraicGeometry.range_irreducibleComponentι N' W'.1 W'.property
  have hrange : Set.range (ιW ≫ E.hom) ⊆ Set.range ιW' := by
    have hcomp : Set.range (ιW ≫ E.hom) = (W' : Set N') := by
      have h1 : Set.range (ιW ≫ E.hom) = E.hom '' (W : Set N) := by
        have hcc : (⇑(ιW ≫ E.hom)) = ⇑E.hom ∘ ⇑ιW := rfl
        rw [hcc, Set.range_comp, hr]
      rw [h1, ← hW']
    rw [hcomp, hr']
  have hrange' : Set.range (ιW' ≫ E.inv) ⊆ Set.range ιW := by
    have hcomp' : Set.range (ιW' ≫ E.inv) = (W : Set N) := by
      have h1 : Set.range (ιW' ≫ E.inv) = E.inv '' (W' : Set N') := by
        have hcc : (⇑(ιW' ≫ E.inv)) = ⇑E.inv ∘ ⇑ιW' := rfl
        rw [hcc, Set.range_comp, hr']
      rw [h1, hW', Set.image_image]
      have hid : ∀ x : N, E.inv (E.hom x) = x := by
        intro x
        simp
      rw [Set.image_congr (fun x _ => hid x), Set.image_id']
    rw [hcomp', hr]
  let jhom : N.irreducibleComponent W.1 W.2 ⟶
      N'.irreducibleComponent W'.1 W'.2 :=
    Stacks.AlgebraicGeometry.IsClosedImmersion.liftOfReduced ιW' (ιW ≫ E.hom) hrange
  have hjhom : jhom ≫ ιW' = ιW ≫ E.hom :=
    Stacks.AlgebraicGeometry.IsClosedImmersion.liftOfReduced_fac ιW' (ιW ≫ E.hom) hrange
  let jinv : N'.irreducibleComponent W'.1 W'.2 ⟶
      N.irreducibleComponent W.1 W.2 :=
    Stacks.AlgebraicGeometry.IsClosedImmersion.liftOfReduced ιW (ιW' ≫ E.inv) hrange'
  have hjinv : jinv ≫ ιW = ιW' ≫ E.inv :=
    Stacks.AlgebraicGeometry.IsClosedImmersion.liftOfReduced_fac ιW (ιW' ≫ E.inv) hrange'
  haveI : Mono ιW := inferInstance
  haveI : Mono ιW' := inferInstance
  let jS : N.irreducibleComponent W.1 W.2 ≅ N'.irreducibleComponent W'.1 W'.2 :=
    ⟨jhom, jinv, by
      refine (cancel_mono ιW).mp ?_
      calc (jhom ≫ jinv) ≫ ιW = jhom ≫ (jinv ≫ ιW) := Category.assoc ..
        _ = jhom ≫ (ιW' ≫ E.inv) := by rw [hjinv]
        _ = (jhom ≫ ιW') ≫ E.inv := (Category.assoc ..).symm
        _ = (ιW ≫ E.hom) ≫ E.inv := by rw [hjhom]
        _ = ιW := by rw [Category.assoc, E.hom_inv_id, Category.comp_id]
        _ = 𝟙 _ ≫ ιW := (Category.id_comp _).symm, by
      refine (cancel_mono ιW').mp ?_
      calc (jinv ≫ jhom) ≫ ιW' = jinv ≫ (jhom ≫ ιW') := Category.assoc ..
        _ = jinv ≫ (ιW ≫ E.hom) := by rw [hjhom]
        _ = (jinv ≫ ιW) ≫ E.hom := (Category.assoc ..).symm
        _ = (ιW' ≫ E.inv) ≫ E.hom := by rw [hjinv]
        _ = ιW' := by rw [Category.assoc, E.inv_hom_id, Category.comp_id]
        _ = 𝟙 _ ≫ ιW' := (Category.id_comp _).symm⟩
  exact ⟨jS, hjhom⟩

end HodgeAtoms
