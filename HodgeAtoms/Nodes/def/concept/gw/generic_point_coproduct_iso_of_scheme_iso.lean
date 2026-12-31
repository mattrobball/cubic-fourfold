module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.Topology.Sober
import TauCeti.Topology.Irreducible
import StacksFrontier.AlgebraicGeometry.Morphisms.ResidueFieldMapIsIso

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- An isomorphism of schemes induces an isomorphism of the coproducts of the spectra of the
residue fields at generic points of irreducible components, compatible with the canonical
morphisms to the schemes. -/
@[blueprint "generic_point_coproduct_iso_of_scheme_iso"]
theorem genericPointCoproductIso_of_iso {X Y : Scheme.{0}} (e : X ≅ Y) :
    let gX : (∐ fun (W : irreducibleComponents X) =>
        Spec (X.residueField W.property.1.genericPoint)) ⟶ X :=
      Limits.Sigma.desc (fun W => X.fromSpecResidueField W.property.1.genericPoint)
    let gY : (∐ fun (W : irreducibleComponents Y) =>
        Spec (Y.residueField W.property.1.genericPoint)) ⟶ Y :=
      Limits.Sigma.desc (fun W => Y.fromSpecResidueField W.property.1.genericPoint)
    ∃ A : (∐ fun (W : irreducibleComponents X) =>
        Spec (X.residueField W.property.1.genericPoint)) ≅
      (∐ fun (W : irreducibleComponents Y) =>
        Spec (Y.residueField W.property.1.genericPoint)),
      A.hom ≫ gY = gX ≫ e.hom := by
  intro gX gY
  let hX : X ≃ₜ Y := TopCat.homeoOfIso ((Scheme.forgetToTop).mapIso e)
  let σ : irreducibleComponents X ≃ irreducibleComponents Y :=
    hX.irreducibleComponentsEquiv
  have hgen : ∀ W : irreducibleComponents X,
      e.hom W.property.1.genericPoint = (σ W).property.1.genericPoint := by
    intro W
    have hx : IsGenericPoint W.property.1.genericPoint (W : Set X) :=
      W.property.1.isGenericPoint_genericPoint
        (isClosed_of_mem_irreducibleComponents _ W.property)
    have hy : IsGenericPoint (σ W).property.1.genericPoint (σ W : Set Y) :=
      (σ W).property.1.isGenericPoint_genericPoint
        (isClosed_of_mem_irreducibleComponents _ (σ W).property)
    have himg := hx.image hX.continuous
    have hset : closure (hX '' (W : Set X)) = (σ W : Set Y) := by
      show closure (hX '' (W : Set X)) =
        ((hX.irreducibleComponentsEquiv W) : Set Y)
      rw [Homeomorph.coe_irreducibleComponentsEquiv_apply]
      exact (hX.isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ W.property)).closure_eq
    rw [hset] at himg
    have hEq : hX W.property.1.genericPoint = (σ W).property.1.genericPoint :=
      himg.eq hy
    exact hEq
  haveI : ∀ W : irreducibleComponents X,
      IsIso (e.hom.residueFieldMap W.property.1.genericPoint) :=
    fun W => Stacks.AlgebraicGeometry.residueFieldMap_isIso_of_isIso e.hom _
  set A1 : (∐ fun (W : irreducibleComponents X) =>
        Spec (X.residueField W.property.1.genericPoint)) ≅
      (∐ fun (W : irreducibleComponents X) =>
        Spec (Y.residueField (e.hom W.property.1.genericPoint))) :=
    Sigma.mapIso (fun W => asIso (Spec.map (e.hom.residueFieldMap
      W.property.1.genericPoint))) with hA1
  set A2 : (∐ fun (W : irreducibleComponents X) =>
        Spec (Y.residueField (e.hom W.property.1.genericPoint))) ≅
      (∐ ((fun W' : irreducibleComponents Y =>
        Spec (Y.residueField W'.property.1.genericPoint)) ∘ σ)) :=
    Sigma.mapIso (fun W => asIso (Spec.map
      (Y.residueFieldCongr (hgen W)).inv)) with hA2
  set A3 : (∐ ((fun W' : irreducibleComponents Y =>
        Spec (Y.residueField W'.property.1.genericPoint)) ∘ σ)) ≅
      (∐ fun (W' : irreducibleComponents Y) =>
        Spec (Y.residueField W'.property.1.genericPoint)) :=
    Sigma.reindex σ _ with hA3
  refine ⟨A1 ≪≫ A2 ≪≫ A3, ?_⟩
  apply Sigma.hom_ext
  intro W
  have key : ∀ {x' : Y} (hh : e.hom W.property.1.genericPoint = x'),
      Spec.map (Y.residueFieldCongr hh).inv ≫ Y.fromSpecResidueField x' =
        Y.fromSpecResidueField (e.hom W.property.1.genericPoint) := by
    intro x' hh
    subst hh
    simp [Scheme.residueFieldCongr_refl]
  have hι' : Sigma.ι _ (σ W) ≫ gY =
      Y.fromSpecResidueField (σ W).property.1.genericPoint :=
    Sigma.ι_desc _ _
  have hι : Sigma.ι _ W ≫ gX =
      X.fromSpecResidueField W.property.1.genericPoint :=
    Sigma.ι_desc _ _
  simp only [hA1, hA2, hA3, Category.assoc, Iso.trans_hom, Sigma.ι_mapIso_hom_assoc,
    Sigma.ι_reindex_hom_assoc, asIso_hom]
  rw [hι', key (hgen W), Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Category.assoc (Sigma.ι _ W) gX e.hom, hι]

end HodgeAtoms
