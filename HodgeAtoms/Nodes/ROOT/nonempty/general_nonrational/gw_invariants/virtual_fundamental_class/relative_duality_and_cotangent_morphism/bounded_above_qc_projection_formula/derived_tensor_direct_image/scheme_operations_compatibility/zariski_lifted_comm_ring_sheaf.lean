module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.comm_ring_sheaf_universe_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms.SchemeEtaleZariski

universe u w

/-- The commutative ring structure on the sectionwise universe lift of the Zariski
structure sheaf, with the identification to the existing sheaf of rings. -/
@[blueprint "zariski_lifted_comm_ring_sheaf"]
def zariskiLiftedCommRingSheaf (T : Scheme.{u}) :
    let e : T.Opens ≌ AsSmall.{w} T.Opens := AsSmall.equiv
    let J := e.inverse.inducedTopology (Opens.grothendieckTopology T)
    Σ R : Sheaf J CommRingCat.{max u w},
      (sheafCompose J (forget₂ CommRingCat RingCat.{max u w})).obj R ≅
        zariskiLiftedStructureSheaf.{u,w} T := by
  let e : T.Opens ≌ AsSmall.{w} T.Opens := AsSmall.equiv
  let J₀ := Opens.grothendieckTopology T
  let J := e.inverse.inducedTopology J₀
  let S : Sheaf J CommRingCat.{u} :=
    ⟨e.inverse.op ⋙ T.sheaf.obj,
      e.inverse.op_comp_isSheaf _ _ ⟨T.sheaf.obj, T.sheaf.property⟩⟩
  let R : Sheaf J CommRingCat.{max u w} := commRingSheafUniverseLift S
  let hR := ((sheafCompose J (forget₂ CommRingCat RingCat.{max u w})).obj R).property
  let liftRing : RingCat.{u} ⥤ RingCat.{max u w} :=
    { obj := fun A => RingCat.of (ULift.{w} A)
      map := fun f => RingCat.ofHom
        (ULift.ringEquiv.symm.toRingHom.comp
          (f.hom.comp ULift.ringEquiv.toRingHom))
      map_id := by intro A; ext x; rfl
      map_comp := by intro A B C f g; ext x; rfl }
  let Q := e.inverse.op ⋙ (T.sheaf.obj ⋙ forget₂ CommRingCat RingCat) ⋙ liftRing
  let comparison : (R.obj ⋙ forget₂ CommRingCat RingCat.{max u w}) ≅ Q :=
    NatIso.ofComponents (fun V => by
      let A := T.sheaf.obj.obj ((e.inverse.op).obj V)
      exact ((ULift.ringEquiv : ULift.{max u w} A ≃+* A).trans
        (ULift.ringEquiv : ULift.{w} A ≃+* A).symm).toRingCatIso) (by
      intro V W f
      ext x
      cases x
      rfl)
  exact ⟨R, ObjectProperty.isoMk _ (by
    change (R.obj ⋙ forget₂ CommRingCat RingCat.{max u w}) ≅
      (sheafToPresheaf J RingCat).obj ((presheafToSheaf J RingCat).obj Q)
    exact (sheafToPresheaf J RingCat).mapIso
      ((sheafificationIso ((sheafCompose J
        (forget₂ CommRingCat RingCat.{max u w})).obj R)).trans
        ((presheafToSheaf J RingCat).mapIso comparison)))⟩

end HodgeAtoms.SchemeEtaleZariski
