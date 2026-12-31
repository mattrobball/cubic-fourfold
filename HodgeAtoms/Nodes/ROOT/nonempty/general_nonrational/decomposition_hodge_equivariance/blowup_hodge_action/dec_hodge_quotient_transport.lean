module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Basic

public section

noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- The subgroup transport step of `dec_hodge_quotient`, in general form: for group
schemes `G` and `H` over a base scheme, an isomorphism `α : G ≅ H`, and closed
subgroups `P` of `G` and `Q` of `H` with `Q` the transport of `P` along `α`, there is a
unique isomorphism from the underlying group scheme of `P` to that of `Q` intertwining
the inclusions with `α`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.dec_hodge_quotient_transport"]
theorem dec_hodge_quotient_transport
    {S : AlgebraicGeometry.Scheme}
    {G H : CategoryTheory.Grp (CategoryTheory.Over S)}
    (α : G ≅ H)
    (P : TauCeti.ClosedSubgroupScheme G) (Q : TauCeti.ClosedSubgroupScheme H)
    (hQ : Q = TauCeti.ClosedSubgroupScheme.mapIso α P) :
    ∃! e : CategoryTheory.Subobject.underlying.obj P.1 ≅
        CategoryTheory.Subobject.underlying.obj Q.1,
      e.hom ≫ Q.1.arrow = P.1.arrow ≫ α.hom := by
  have hPmk : TauCeti.ClosedSubgroupScheme.mk P.1.arrow = P := by
    apply Subtype.ext
    simp only [TauCeti.ClosedSubgroupScheme.coe_mk]
    exact CategoryTheory.Subobject.mk_arrow P.1
  have hQmk : TauCeti.ClosedSubgroupScheme.mk (P.1.arrow ≫ α.hom) = Q := by
    rw [← TauCeti.ClosedSubgroupScheme.mapIso_mk, hPmk, ← hQ]
  have hsub :
      (TauCeti.ClosedSubgroupScheme.mk (P.1.arrow ≫ α.hom)).1 = Q.1 :=
    congrArg Subtype.val hQmk
  refine ⟨(TauCeti.ClosedSubgroupScheme.mkIso (P.1.arrow ≫ α.hom)).symm ≪≫
    CategoryTheory.Subobject.isoOfEq _ _ hsub, ?_, ?_⟩
  · simp only [CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom,
      CategoryTheory.Subobject.isoOfEq_hom, CategoryTheory.Category.assoc,
      CategoryTheory.Subobject.ofLE_arrow,
      TauCeti.ClosedSubgroupScheme.mkIso_inv_comp_arrow]
  · intro e' he'
    apply CategoryTheory.Iso.ext
    apply (CategoryTheory.cancel_mono Q.1.arrow).mp
    rw [he']
    simp only [CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom,
      CategoryTheory.Subobject.isoOfEq_hom, CategoryTheory.Category.assoc,
      CategoryTheory.Subobject.ofLE_arrow,
      TauCeti.ClosedSubgroupScheme.mkIso_inv_comp_arrow]

end HodgeAtoms

end
