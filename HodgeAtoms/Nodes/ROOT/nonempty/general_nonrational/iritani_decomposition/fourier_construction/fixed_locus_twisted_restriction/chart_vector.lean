module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_lift
public import HodgeAtoms.Nodes.Concepts.marked_curve_infinitesimal_lifts
public section
open CategoryTheory Opposite AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

/-- In pointed étale coordinates, every marked branch vector has a unique
coordinate lift. Its restriction to the base is the constant lift. -/
theorem bigJFixed_chart_vector {R : CommRingCat.{0}} {n k : ℕ}
    {X : MarkedCurveFamily (Spec R) n} {Z : MarkedCurveFamily (Spec R) k}
    {D : Scheme.{0}} (p : D ⟶ Spec R)
    (F : yoneda.obj D ≅ Z.space.left.obj)
    (hF : F.hom ≫ Z.space.hom.hom = yoneda.map p)
    (i : Fin n) (l : X.space.left.obj ⟶ Z.space.left.obj)
    (hl : l ≫ Z.space.hom.hom = X.space.hom.hom)
    {B : Type} [CommRing B] [Algebra R B] (g : Spec (.of B) ⟶ D) [Etale g]
    (hg : g ≫ p = Spec.algebraMap R B) (σ : B →+* R)
    (hσ : yoneda.map (Spec.map (CommRingCat.ofHom σ) ≫ g) ≫ F.hom = (X.marking i).hom ≫ l)
    (L : ModuleCat.{0} R) (u : markedCurveInfinitesimalLifts X i L) :
    letI : Module (MulOpposite R) L := Module.compHom L (RingEquiv.toOpposite R).symm.toRingHom
    letI : IsCentralScalar R L := ⟨fun _ _ => rfl⟩
    ∃! ρ : B →+* TrivSqZeroExt R L, (∀ z, (ρ z).fst = σ z) ∧
      (∀ r, ρ (algebraMap R B r) = TrivSqZeroExt.inl r) ∧
      (yoneda.map g ≫ F.hom).app _ (Spec.map (CommRingCat.ofHom ρ)) = l.app _ u.val := by
  let _ : Module (MulOpposite R) L := Module.compHom L (RingEquiv.toOpposite R).symm.toRingHom
  let _ : IsCentralScalar R L := ⟨fun _ _ => rfl⟩
  let T := Spec (.of (TrivSqZeroExt R L))
  let z := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R L).toRingHom)
  let b : T ⟶ D := F.inv.app (op T) (l.app (op T) u.val)
  have hb : z ≫ b = Spec.map (CommRingCat.ofHom σ) ≫ g := by
    apply (F.app (op (Spec R))).toEquiv.injective
    change F.hom.app _ ((yoneda.obj D).map z.op (F.inv.app _ (l.app _ u.val))) =
      F.hom.app _ (Spec.map (CommRingCat.ofHom σ) ≫ g)
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    erw [u.property.2]
    rw [Iso.inv_hom_id_app_apply]
    have H := congrArg (fun f => yonedaEquiv f) hσ
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_comp] at H
    exact H.symm
  obtain ⟨ρ,⟨hρ,he⟩,hu⟩ := bigJFixed_branch_lift g σ b hb
  have hp : b ≫ p = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R L)) := by
    have h := congrArg (fun f => f.app (op T) (F.inv.app (op T) (l.app (op T) u.val))) hF
    rw [NatTrans.comp_app_apply, Iso.inv_hom_id_app_apply, ← NatTrans.comp_app_apply, hl] at h
    exact h.symm.trans u.property.1
  refine ⟨ρ, ⟨hρ, ?_, ?_⟩, ?_⟩
  · rw [← he, Category.assoc, hg] at hp
    change Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map _ = _ at hp
    rw [← Spec.map_comp] at hp
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hp))
  · change F.hom.app _ (Spec.map (CommRingCat.ofHom ρ) ≫ g) = _
    rw [he]
    exact Iso.inv_hom_id_app_apply F _ _
  · rintro τ ⟨hτ,_,ht⟩
    refine hu τ ⟨hτ,?_⟩
    change F.hom.app _ (Spec.map (CommRingCat.ofHom τ) ≫ g) = _ at ht
    exact (Iso.hom_inv_id_app_apply F _ _).symm.trans (congrArg (F.inv.app (op T)) ht)
end HodgeAtoms
