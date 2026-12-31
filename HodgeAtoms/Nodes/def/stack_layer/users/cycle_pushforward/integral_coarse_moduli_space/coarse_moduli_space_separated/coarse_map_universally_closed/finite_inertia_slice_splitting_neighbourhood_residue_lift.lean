module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
public import Mathlib.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.Morphisms.ResidueFieldFactorization

/-!
# Lifting a field point through a residue-field isomorphism

Step of `finite_inertia_slice_splitting_neighbourhood`: if `Sy` is the spectrum of a
field, `uy : Sy ⟶ U`, `g : U' ⟶ U`, a point `u''` of `U'` lies over the point of `U`
determined by `uy` at some point of `Sy`, and the residue field map of `g` at `u''` is an
isomorphism, then `uy` lifts uniquely (pointwise) to a morphism `Sy ⟶ U'` over `u''`.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- A field point lifts through a morphism whose residue field map at the lifted point
is an isomorphism. -/
@[blueprint "finite_inertia_slice_splitting_neighbourhood_residue_lift"]
theorem finiteInertia_sliceSplittingNeighbourhood_residueLift
    (Sy U U' : Scheme.{u}) (hSy : IsSpecOfField Sy) (uy : Sy ⟶ U)
    (g : U' ⟶ U) (u'' : ↥U') (pt : ↥Sy)
    (hbase : g.base u'' = uy.base pt)
    (hres : IsIso (g.residueFieldMap u'')) :
    ∃ uy' : Sy ⟶ U', uy' ≫ g = uy ∧ ∀ pt' : ↥Sy, uy'.base pt' = u'' := by
  haveI : Subsingleton ↥Sy := (isSpecOfField_subsingleton hSy).1
  obtain ⟨K, hK, ⟨e⟩⟩ := hSy
  letI := hK.toField
  have hpt : ∀ a b : ↥Sy, a = b := fun a b => Subsingleton.elim a b
  let uyS : Spec K ⟶ U := e.inv ≫ uy
  have hconstS : ∀ q : ↥(Spec K), uyS.base q = uy.base pt := by
    intro q
    rw [Scheme.Hom.comp_apply]
    congr 1
    exact hpt _ _
  let jS : Spec K ⟶ Spec (U.residueField (uy.base pt)) :=
    uyS.toSpecResidueField hconstS
  let φiso : U.residueField (uy.base pt) ≅ U'.residueField u'' :=
    (U.residueFieldCongr hbase).symm ≪≫ asIso (g.residueFieldMap u'')
  refine ⟨e.hom ≫ jS ≫ Spec.map φiso.inv ≫ U'.fromSpecResidueField u'', ?_, ?_⟩
  · have hmid : Spec.map φiso.inv ≫ (U'.fromSpecResidueField u'' ≫ g) =
        U.fromSpecResidueField (uy.base pt) := by
      rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc,
        ← Spec.map_comp]
      have heq : g.residueFieldMap u'' ≫ φiso.inv =
          (U.residueFieldCongr hbase).hom := by
        have hinv : φiso.inv = (asIso (g.residueFieldMap u'')).inv ≫
            (U.residueFieldCongr hbase).hom := rfl
        rw [hinv, ← Category.assoc]
        have hid : g.residueFieldMap u'' ≫ (asIso (g.residueFieldMap u'')).inv =
            𝟙 (U.residueField (g.base u'')) := by
          show (asIso (g.residueFieldMap u'')).hom ≫ (asIso (g.residueFieldMap u'')).inv =
            𝟙 (U.residueField (g.base u''))
          exact Iso.hom_inv_id _
        rw [hid, Category.id_comp]
      rw [heq, AlgebraicGeometry.Scheme.residueFieldCongr_fromSpecResidueField]
    calc (e.hom ≫ jS ≫ Spec.map φiso.inv ≫ U'.fromSpecResidueField u'') ≫ g
        = e.hom ≫ (jS ≫ (Spec.map φiso.inv ≫
            (U'.fromSpecResidueField u'' ≫ g))) := by
          simp only [Category.assoc]
      _ = e.hom ≫ (jS ≫ U.fromSpecResidueField (uy.base pt)) := by rw [hmid]
      _ = e.hom ≫ uyS := by
          congr 1
          exact Scheme.Hom.toSpecResidueField_fromSpecResidueField uyS hconstS
      _ = uy := by
          show e.hom ≫ (e.inv ≫ uy) = uy
          simp
  · intro pt'
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact AlgebraicGeometry.Scheme.fromSpecResidueField_apply u'' _

end HodgeAtoms.Stack
