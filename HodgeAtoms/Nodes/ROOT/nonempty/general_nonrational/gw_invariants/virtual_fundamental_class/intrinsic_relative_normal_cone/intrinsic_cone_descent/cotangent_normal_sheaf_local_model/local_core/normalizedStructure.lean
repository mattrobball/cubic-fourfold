module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isNormalizedSliceRestriction.inverse_point_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_structure_map
public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite MonoidalCategory
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C : Type (u + 1)} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]

/-- A normalized module restriction forces the structure map on the slice
to identify with the restriction of the sheaf of rings. -/
theorem isNormalizedSliceRestriction_structure (R : Sheaf J CommRingCat.{u + 1}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify (J.over U) AddCommGrpCat.{u + 1}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (r : RingedToposMorphism R (R.over U)) (e : r.geometric.L ≅ J.overPullback (Type (u + 1)) U)
    (ρ : modulePullback R (R.over U) r ≅ SheafOfModules.overFunctor (ringCatSheaf R) U)
    (h : isNormalizedSliceRestriction R U r e ρ) :
    (RingedToposMorphism.underlyingInverseImageIdentification r.geometric).hom.app R ≫
      (sheafCompose (J.over U) (forget CommRingCat.{u+1})).map r.structureMap =
    e.hom.app ((sheafCompose J (forget CommRingCat.{u+1})).obj R) := by
  let X := (sheafCompose J (forget CommRingCat.{u+1})).obj R
  let κ : r.geometric.L.obj X ⟶ (J.overPullback (Type (u+1)) U).obj X := (sheafCompose (J.over U) (forget CommRingCat.{u+1})).map r.structureMap
  have hInv : (RingedToposMorphism.underlyingInverseImageIdentification r.geometric).hom.app R =
      𝟙 (r.geometric.L.obj X) := by
    apply InducedCategory.hom_ext
    ext V x
    dsimp [RingedToposMorphism.underlyingInverseImageIdentification,
      Sheaf.sheafCommRingEquivCommRingObj]
    rfl
  rw [hInv]
  change 𝟙 _ ≫ κ = e.hom.app X
  rw [Category.id_comp]
  apply (cancel_epi (e.inv.app X)).mp
  rw [Iso.inv_hom_id_app]
  apply InducedCategory.hom_ext
  ext W x
  obtain ⟨W⟩ := W
  let p := sliceIdentityPoint R U r e W
  let c := ((sheafificationAdjunction J (Type (u+1))).homEquiv (yoneda.obj W.left) X).symm
    (yonedaEquiv.symm x)
  have hv := pulledBackRingSections_sliceIdentityPoint R U r e ρ h W x
  have hv := (evaluateDirectImageSection_ring r.geometric r.structureMap p x).trans hv
  have hf := congrArg (fun z => z.hom.app (op W.left) x)
    (forget_ringedInverseDirect_homEquiv r.geometric r.structureMap)
  have he := (congrArg (evaluateDirectImageSection r.geometric p) hf).trans
    (evaluateDirectImageSection_transpose r.geometric κ p x)
  have h0 : c.hom.app (op W.left) ((toSheafify J (yoneda.obj W.left)).app (op W.left)
      (𝟙 W.left)) = x := by
    have hx := (sheafificationAdjunction J (Type (u+1))).homEquiv_unit (f := c)
    rw [Equiv.apply_symm_apply] at hx
    exact (congrArg yonedaEquiv hx).symm.trans (yonedaEquiv.apply_symm_apply x)
  have h1 := ConcreteCategory.congr_hom (CC := fun X => X)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (e.hom.naturality c)) (op W)) p
  have h2 := h1.trans ((congrArg (((J.overPullback (Type (u+1)) U).map c).hom.app (op W))
    (sliceIdentityPoint_spec R U r e W)).trans h0)
  have h3 := ConcreteCategory.congr_hom (CC := fun X => X)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (e.hom_inv_id_app X)) (op W))
    ((r.geometric.L.map c).hom.app (op W) p)
  have h4 := (congrArg ((e.inv.app X).hom.app (op W)) h2.symm).trans h3
  exact (congrArg (κ.hom.app (op W)) h4).trans (he.symm.trans hv)

end HodgeAtoms.Stack
