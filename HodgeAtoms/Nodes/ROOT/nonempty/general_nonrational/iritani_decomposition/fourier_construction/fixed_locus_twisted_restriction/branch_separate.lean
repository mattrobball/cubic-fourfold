module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_intersection
public import HodgeAtoms.Nodes.Concepts.marked_curve_infinitesimal_lifts

public section
open CategoryTheory Opposite AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

variable {R : CommRingCat.{0}}
/-- Universal branch lifts separate all coefficient maps on the nodal chart.
The pullback of the two inclusions is precisely the marked section. -/
theorem bigJFixed_branch_separate {B : Type} [CommRing B] {m n k : ℕ}
    {i : Fin m} {j : Fin n} {e : OneNodeMarks i j ≃ Fin k}
    {X : MarkedCurveFamily (Spec R) m} {Y : MarkedCurveFamily (Spec R) n}
    {Z : MarkedCurveFamily (Spec R) k}
    (G : OneNodeCurveGlued i j e X Y Z)
    (b : yoneda.obj (Spec (.of B)) ⟶ Z.space.left.obj)
    (L M : ModuleCat.{0} R)
    (u : markedCurveInfinitesimalLifts X i L) (v : markedCurveInfinitesimalLifts Y j M)
    :
    letI (N : ModuleCat.{0} R) : Module (MulOpposite R) N :=
      Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
    letI (N : ModuleCat.{0} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
    ∀ (_hu : ∀ N : ModuleCat.{0} R, Function.Injective (fun φ : L ⟶ N =>
      X.space.left.obj.map (Spec.map (CommRingCat.ofHom
        (TrivSqZeroExt.map φ.hom).toRingHom)).op u.val))
    (_hv : ∀ N : ModuleCat.{0} R, Function.Injective (fun φ : M ⟶ N =>
      Y.space.left.obj.map (Spec.map (CommRingCat.ofHom
        (TrivSqZeroExt.map φ.hom).toRingHom)).op v.val))
    (ρ : B →+* TrivSqZeroExt R L) (τ : B →+* TrivSqZeroExt R M)
    (_hred : ∀ z, (ρ z).fst = (τ z).fst)
    (_hρ : b.app _ (Spec.map (CommRingCat.ofHom ρ)) = G.left.left.hom.app _ u.val)
    (_hτ : b.app _ (Spec.map (CommRingCat.ofHom τ)) = G.right.left.hom.app _ v.val)
    (N : ModuleCat.{0} R) (f : L ⟶ N) (g : M ⟶ N)
    (_h : (TrivSqZeroExt.map f.hom).toRingHom.comp ρ = (TrivSqZeroExt.map g.hom).toRingHom.comp τ),
    f = 0 ∧ g = 0 := by
  let (N : ModuleCat.{0} R) : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let (N : ModuleCat.{0} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  intro hu hv ρ τ hred hρ hτ N f g h
  let T := Spec (.of (TrivSqZeroExt R N))
  let q {P : ModuleCat.{0} R} (l : P ⟶ N) :=
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map l.hom).toRingHom)
  have eq (l : L ⟶ N) (r : M ⟶ N)
      (hr : (TrivSqZeroExt.map l.hom).toRingHom.comp ρ =
        (TrivSqZeroExt.map r.hom).toRingHom.comp τ) :
      G.left.left.hom.app (op T) (X.space.left.obj.map (q l).op u.val) =
        G.right.left.hom.app (op T) (Y.space.left.obj.map (q r).op v.val) := by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, ← hρ, ← hτ]
    refine (NatTrans.naturality_apply b (q l).op (Spec.map (CommRingCat.ofHom ρ))).symm.trans
      (Eq.trans ?_ (NatTrans.naturality_apply b (q r).op (Spec.map (CommRingCat.ofHom τ))))
    apply congrArg (b.app (op T))
    change q l ≫ Spec.map (CommRingCat.ofHom ρ) = q r ≫ Spec.map (CommRingCat.ofHom τ)
    unfold q
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun a => Spec.map (CommRingCat.ofHom a)) hr
  have h0 := eq 0 0 (by
    apply RingHom.ext
    intro z
    apply TrivSqZeroExt.ext
    · exact (TrivSqZeroExt.fst_map _ (ρ z)).trans
        ((hred z).trans (TrivSqZeroExt.fst_map _ (τ z)).symm)
    · simp)
  have proj (l : L ⟶ N) :
      X.space.hom.hom.app (op T) (X.space.left.obj.map (q l).op u.val) =
        Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R N)) := by
    rw [NatTrans.naturality_apply, u.property.1]
    change q l ≫ Spec.map _ = _
    unfold q
    rw [← Spec.map_comp]
    congr 1
    ext r : 2
    exact TrivSqZeroExt.map_inl l.hom r
  have H := bigJFixed_branch_intersection G (eq f g h) h0 ((proj f).trans (proj 0).symm)
  exact ⟨hu N H.1, hv N H.2⟩
end HodgeAtoms
