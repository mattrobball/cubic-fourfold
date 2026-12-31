module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_class
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.test_scheme_torsor
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.standard_atlas_fibre
import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor_affine

public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory CategoryTheory.Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- For every scheme over the stack, the pullbacks of the frame atlas and of the classifying atlas are represented over this scheme by the same affine torsor. -/
theorem frameAtlasTestTorsor {S : Scheme.{0}} {M : StackOver S}
    {T : Over S} [GrpObj T] {a : DmStackGroupAction (G := T) M.X M.toBase}
    {p : SmoothAtlas M.X.toSchPseudofunctor}
    (fr : EquivariantFrameClassifyingMap (M := M) a p)
    {U : Scheme.{0}} (u : StackInGroupoids.Hom (schemeStack U) M.X) :
    letI := fr.aff
    letI := fr.sm
    ∃ (b : U ⟶ S) (Q : QuotientStackObj fr.D.X (Over.mk (𝟙 S)) (Over.mk b))
      (R : SpaceRep (quotientAtlasMap fr.D.X (Over.mk (𝟙 S))) (u.vcomp fr.g.left))
      (e : R.space ≅ yoneda.obj Q.E.left)
      (D : SpaceRep p.map u) (i : D.space ≅ yoneda.obj Q.E.left),
      e.inv ≫ R.toBase = yoneda.map Q.π.left ∧
      i.inv ≫ D.toBase = yoneda.map Q.π.left ∧ IsAffineHom Q.π.left := by
  have := fr.aff
  have := fr.sm
  let y := quotientAtlasMap fr.D.X (Over.mk (𝟙 S))
  let z := fr.g.left
  obtain ⟨Q, R, eR, hRbase'⟩ := quotientAtlasMap_exists_spaceRep_torsor
    fr.D.X (Over.mk (𝟙 S)) U (u.vcomp fr.g.left)
  have hcart := isTwoCartesian_swap fr.cart
  obtain ⟨cell, hlift⟩ := hcart.exists_lift_isEquivalence
  let L : (schemeStack p.U).toSchPseudofunctor ⟶
      (twoFibreProductStack z y).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{1, 0} z y p.map (p.map.vcomp M.toBase) cell
  have hlift' : ∀ a : LocallyDiscrete Scheme.{0}ᵒᵖ, (L.app a).toFunctor.IsEquivalence :=
    fun a => hlift a.as
  obtain ⟨Rfst, hRfstSpace, hRfstBase⟩ :=
    HodgeAtoms.Stack.spaceRep_twoFiberProduct_fst (f' := z) (w := y)
      (t := u) R
  obtain ⟨R'', e1, he1⟩ :=
    HodgeAtoms.Stack.exists_spaceRep_vcomp_of_isEquivalence
      (F := (schemeStack p.U)) (G := twoFibreProductStack z y) (H := M.X)
      L (TauCeti.Stack.twoFiberProduct.fst z y) hlift' Rfst
  let isoR'' : R''.space ≅ yoneda.obj Q.E.left :=
    e1 ≪≫ eqToIso hRfstSpace ≪≫ eR
  have htoBase : R''.toBase = e1.hom ≫ eqToHom hRfstSpace ≫ R.toBase := by
    exact Eq.trans he1 (congrArg (fun z => e1.hom ≫ z) hRfstBase)
  have hisoR'' : isoR''.inv ≫ R''.toBase = yoneda.map Q.π.left := by
    rw [htoBase]
    dsimp only [isoR'']
    simp only [Iso.trans_inv]
    rw [show eqToHom hRfstSpace = (eqToIso hRfstSpace).hom from rfl]
    simp only [Category.assoc]
    rw [← Category.assoc e1.inv e1.hom, e1.inv_hom_id, Category.id_comp]
    rw [← Category.assoc (eqToIso hRfstSpace).inv (eqToIso hRfstSpace).hom,
      (eqToIso hRfstSpace).inv_hom_id, Category.id_comp]
    exact hRbase'
  let liftCompFstIso : Iso (C := (schemeStack p.U).toSchPseudofunctor ⟶ M.X.toSchPseudofunctor)
      (L.vcomp (TauCeti.Stack.twoFiberProduct.fst z y)) p.map :=
    TauCeti.Stack.twoFiberProduct.liftCompFst z y p.map (p.map.vcomp M.toBase) cell
  let PropR : BaseHomProperty.{0} := fun {F T} q =>
    ∃ (hT : T = U) (iso : F ≅ yoneda.obj Q.E.left),
      iso.inv ≫ q ≫ eqToHom (congrArg (fun X : Scheme.{0} => yoneda.obj X) hT) =
        yoneda.map Q.π.left
  have hPropR : PropR R''.toBase := by
    refine ⟨rfl, isoR'', ?_⟩
    simpa using hisoR''
  obtain ⟨Rq, hTq, isoRq, hisoRq_raw⟩ :=
    SpaceRep.iso_congr (P := PropR) liftCompFstIso R'' hPropR
  have hisoRq : isoRq.inv ≫ Rq.toBase = yoneda.map Q.π.left := by
    simpa using hisoRq_raw
  have := Q.isTorsor
  exact ⟨_, Q, R, eR, Rq, isoRq, hRbase', hisoRq, fppfTorsor_isAffineHom (G := fr.D.X) Q.π⟩

end HodgeAtoms
