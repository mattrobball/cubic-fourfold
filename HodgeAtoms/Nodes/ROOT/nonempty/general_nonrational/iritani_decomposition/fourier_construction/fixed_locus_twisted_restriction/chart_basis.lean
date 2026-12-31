module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_separate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.vector_axis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_vector

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti TensorProduct
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

/-- The two universal marking vectors in a pointed nodal chart give a basis of
the product cotangent line via the mixed derivative. -/
theorem bigJFixed_chart_basis {R : CommRingCat.{0}} {m n k : ℕ}
    {i : Fin m} {j : Fin n} {e : OneNodeMarks i j ≃ Fin k}
    {X : MarkedCurveFamily (Spec R) m} {Y : MarkedCurveFamily (Spec R) n}
    {Z : MarkedCurveFamily (Spec R) k}
    (G : OneNodeCurveGlued i j e X Y Z)
    {D : Scheme.{0}} (p : D ⟶ Spec R)
    (F : yoneda.obj D ≅ Z.space.left.obj)
    (hF : F.hom ≫ Z.space.hom.hom = yoneda.map p)
    {B : Type} [CommRing B] [Algebra R B] (g : Spec (.of B) ⟶ D) [Etale g]
    (hg : g ≫ p = Spec.algebraMap R B) (σ : B →+* R)
    (hσ : yoneda.map (Spec.map (CommRingCat.ofHom σ) ≫ g) ≫ F.hom =
      (X.marking i).hom ≫ G.left.left.hom)
    (x y : B) (hxy : x * y = 0) (hx : σ x = 0) (hy : σ y = 0)
    (he : Etale (Spec.map (CommRingCat.ofHom (NodeAlgebra.lift (0 : R) x y
      (by rw [hxy,map_zero])).toRingHom)))
    (L M : ModuleCat.{0} R) [Module.Invertible R L] [Module.Invertible R M]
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
        (TrivSqZeroExt.map φ.hom).toRingHom)).op v.val)),
    ∃ (ρ : B →+* TrivSqZeroExt R L) (τ : B →+* TrivSqZeroExt R M),
      (∀ z, (ρ z).fst = σ z) ∧ (∀ z, (τ z).fst = σ z) ∧
      (yoneda.map g ≫ F.hom).app _ (Spec.map (CommRingCat.ofHom ρ)) = G.left.left.hom.app _ u.val ∧
      (yoneda.map g ≫ F.hom).app _ (Spec.map (CommRingCat.ofHom τ)) = G.right.left.hom.app _ v.val ∧
      ∃ E : R ≃ₗ[R] (L ⊗[R] M),
        E 1 = (ρ x).snd ⊗ₜ[R] (τ y).snd + (ρ y).snd ⊗ₜ[R] (τ x).snd := by
  let (N : ModuleCat.{0} R) : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let (N : ModuleCat.{0} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  intro hu hv
  obtain ⟨ρ,⟨hr,hrb,hrv⟩,-⟩ := bigJFixed_chart_vector (X := X) (Z := Z) p F hF i G.left.left.hom
    (congrArg InducedCategory.Hom.hom (Over.w G.left)) g hg σ hσ L u
  obtain ⟨τ,⟨ht,htb,htv⟩,-⟩ := bigJFixed_chart_vector (X := Y) (Z := Z) p F hF j G.right.left.hom
    (congrArg InducedCategory.Hom.hom (Over.w G.right)) g hg σ (hσ.trans G.intersection.w) M v
  have hred (z : B) := (hr z).trans (ht z).symm
  refine ⟨ρ,τ,hr,ht,hrv,htv,bigJFixed_branch_basis x y (by rw [hxy,map_zero]) he ρ τ
    hred hrb htb ?_ ?_⟩
  · intro N _ _ f f' heq
    obtain ⟨h₁,h₂⟩ := bigJFixed_branch_separate G (yoneda.map g ≫ F.hom) L M u v hu hv
      ρ τ hred hrv htv (ModuleCat.of R N) (ModuleCat.ofHom f) (ModuleCat.ofHom f') heq
    exact ⟨congrArg ModuleCat.Hom.hom h₁, congrArg ModuleCat.Hom.hom h₂⟩
  · apply bigJFixed_vector_axis X i (G.left.left.hom ≫ F.inv) g L u ρ _ x y hxy
      ((hr x).trans hx) ((hr y).trans hy)
    change F.hom.app _ (Spec.map (CommRingCat.ofHom ρ) ≫ g) = _ at hrv
    exact (Iso.hom_inv_id_app_apply F _ _).symm.trans (congrArg (F.inv.app _) hrv)
end HodgeAtoms
