module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle
import HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle.api

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Very ampleness is unchanged when the invertible sheaf is replaced by an isomorphic one.
The equality of base structures allows the two predicates to use the same K-vector-space
structures on global sections. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.fiber_rank_and_very_ampleness.very_ample_iso"]
theorem isVeryAmple_of_iso
    {K : Type u} [Field K] {C : Scheme.{u}}
    (i₁ i₂ : C.Over (Spec (.of K)))
    {L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf C}
    (e : L₁ ≅ L₂) (hOver : i₁ = i₂)
    (hL₁ : @IsVeryAmple K _ C i₁ L₁) : @IsVeryAmple K _ C i₂ L₂ := by
  subst i₂
  let : C.Over (Spec (.of K)) := i₁
  let d : L₁.obj ≅ L₂.obj :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C).ι.mapIso e
  have cancel (V : C.Opens) (x : Γ(L₁.obj, V)) :
      d.inv.app V (d.hom.app V x) = x := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, d.hom_inv_id,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  let E : Γ(L₁.obj, ⊤) ≃ₗ[K] Γ(L₂.obj, ⊤) :=
    { toFun := d.hom.app ⊤
      invFun := d.inv.app ⊤
      left_inv := cancel ⊤
      right_inv := fun x => by
        rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, d.inv_hom_id,
          Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
      map_add' := map_add (d.hom.app ⊤).hom
      map_smul' := fun r x => by
        rw [RingHom.id_apply, Scheme.Modules.base_smul_globalSections K C L₁.obj,
          Scheme.Modules.base_smul_globalSections K C L₂.obj, Scheme.Modules.Hom.app_smul] }
  have transport {V : C.Opens}
      (t : SheafOfModules.free (R := C.ringCatSheaf.over V) PUnit ≅ L₁.obj.over V) :
      ∃ t' : SheafOfModules.free (R := C.ringCatSheaf.over V) PUnit ≅ L₂.obj.over V,
        d.hom.app V (Scheme.Modules.trivializationGenerator L₁.obj t) =
          Scheme.Modules.trivializationGenerator L₂.obj t' := by
    -- Use the old coordinate after applying the inverse of the restricted isomorphism.
    let c := Scheme.Modules.trivializationCoordinateIso L₁.obj t
    let f : L₁.obj.over V ≅ L₂.obj.over V :=
      (SheafOfModules.overFunctor C.ringCatSheaf V).mapIso d
    let t' := TauCeti.SheafOfModules.freePUnitIsoUnit (C.ringCatSheaf.over V) ≪≫
      (c.symm ≪≫ f)
    refine ⟨t', ?_⟩
    apply (Scheme.Modules.trivializationCoordinate L₂.obj t' (𝟙 V)).injective
    rw [Scheme.Modules.trivializationCoordinate_trivializationGenerator,
      Scheme.Modules.trivializationCoordinate_apply]
    dsimp only [t']
    rw [Scheme.Modules.trivializationCoordinateIso_freePUnitIsoUnit_trans]
    change c.hom.val.app (Opposite.op (Over.mk (𝟙 V)))
      (d.inv.app V (d.hom.app V (Scheme.Modules.trivializationGenerator L₁.obj t))) = _
    rw [cancel]
    exact (Scheme.Modules.trivializationCoordinate_apply L₁.obj t (𝟙 V) _).symm.trans
      (Scheme.Modules.trivializationCoordinate_trivializationGenerator L₁.obj t)
  rw [IsVeryAmple_iff] at hL₁ ⊢
  obtain ⟨r, s, j, hj, hbase, hcharts⟩ := hL₁
  refine ⟨r, s.map E, j, hj, hbase, ?_⟩
  have restrict (V : C.Opens) (a : Fin (r + 1)) :
      L₂.obj.presheaf.map V.leTop.op (s.map E a) =
        d.hom.app V (L₁.obj.presheaf.map V.leTop.op (s a)) := by
    rw [Module.Basis.map_apply]
    exact (d.hom.mapPresheaf.naturality_apply V.leTop.op (s a)).symm
  intro i
  obtain ⟨t, ht, hratio⟩ := hcharts i
  obtain ⟨t', ht'⟩ := transport t
  refine ⟨t', ?_, ?_⟩
  · rw [restrict, ht, ht']
  · intro a
    rw [restrict, restrict, hratio a, Scheme.Modules.Hom.app_smul]

end HodgeAtoms
