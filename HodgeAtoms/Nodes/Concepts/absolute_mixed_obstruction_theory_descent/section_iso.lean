module
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.section_naturality
public section
open CategoryTheory Opposite
namespace HodgeAtoms

/-- Comparison triangles for marked sections assemble their evaluations
into an isomorphism natural in the parameter. -/
theorem markedComparisonsNatIso {C D H : Type*} [Category* C] [Category* D] [Category* H]
    (Φ : Cᵒᵖ ⥤ H) (U : Dᵒᵖ ⥤ C) (N : D ⥤ H)
    (x : D → C) (i : ∀ z, x z ≅ U.obj (op z))
    (b : ∀ z, Φ.obj (op (x z)) ⟶ N.obj z) (hb : ∀ z, IsIso (b z))
    (h : ∀ {z w : D} (f : z ⟶ w), ∃ (t : C) (e : x z ⟶ t) (m : x w ⟶ t),
      IsIso e ∧ (i w).hom ≫ U.map f.op ≫ (i z).inv ≫ e = m ∧
        Φ.map m.op ≫ b w = Φ.map e.op ≫ b z ≫ N.map f) :
    ∃ c : U.rightOp ⋙ Φ ≅ N, ∀ z, c.hom.app z = Φ.map (i z).hom.op ≫ b z := by
  let l : ∀ z : D, (U.rightOp ⋙ Φ).obj z ≅ N.obj z :=
    fun z => asIso (Φ.map (i z).hom.op ≫ b z)
  refine ⟨NatIso.ofComponents l ?_, fun _ => rfl⟩
  intro z w f
  obtain ⟨t,e,m,he,hm,hf⟩ := h f
  exact markedSectionNaturality Φ (i z) (i w) (U.map f.op) e m (b z) (b w) _ (N.map f) hm hf rfl

/-- Transport an isomorphism of opposite section diagrams along a marked chart. -/
theorem rightOpWhiskerIso {C D H B : Type*} [Category* C] [Category* D] [Category* H] [Category* B]
    (Φ : Cᵒᵖ ⥤ H) (U : Dᵒᵖ ⥤ C) (N : D ⥤ H)
    (c : U.rightOp ⋙ Φ ≅ N) (a b : B ⥤ D) (δ : a.op ⋙ U ≅ b.op ⋙ U) :
    ∃ α : b ⋙ N ≅ a ⋙ N, ∀ z, α.hom.app z =
      c.inv.app (b.obj z) ≫ Φ.map (δ.hom.app (op z)).op ≫ c.hom.app (a.obj z) := by
  let middle : b ⋙ U.rightOp ⋙ Φ ≅ a ⋙ U.rightOp ⋙ Φ :=
    NatIso.ofComponents (fun z => Φ.mapIso (δ.app (op z)).op) (by
      intro x y f
      change Φ.map (U.map (b.map f).op).op ≫ Φ.map (δ.hom.app (op y)).op =
        Φ.map (δ.hom.app (op x)).op ≫ Φ.map (U.map (a.map f).op).op
      rw [← Φ.map_comp, ← Φ.map_comp, ← op_comp, ← op_comp]
      exact congrArg (fun t => Φ.map t.op) (δ.hom.naturality f.op).symm)
  exact ⟨(Functor.isoWhiskerLeft b c).symm ≪≫ middle ≪≫ Functor.isoWhiskerLeft a c, fun _ => rfl⟩
end HodgeAtoms
