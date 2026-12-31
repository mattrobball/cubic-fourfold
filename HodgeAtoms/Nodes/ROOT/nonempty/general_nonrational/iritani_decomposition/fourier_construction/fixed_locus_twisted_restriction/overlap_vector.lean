module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.overlap_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_lift

public section
open CategoryTheory Limits AlgebraicGeometry Opposite
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

local notation "sp(" l ")" => Spec.map (CommRingCat.ofHom l)

/-- The two restrictions of a marking vector come from one ring map
in the coordinates of the common pointed refinement. -/
theorem bigJFixed_overlap_vector {R : CommRingCat.{0}}
    {B B₁ B₂ L : Type} [CommRing B] [CommRing B₁] [CommRing B₂] [Algebra R B]
    [AddCommGroup L] [Module R L] [Module (MulOpposite R) L] [IsCentralScalar R L]
    {D₂ S₁ : Scheme.{0}} (l : B₁ →+* B) (m : B₂ →+* B)
    (k : Spec (.of B₂) ⟶ D₂) (f : Spec R ⟶ S₁) [Etale sp(l)] [Etale k] [Etale f]
    (σ : B →ₐ[R] R) (a : B₁ →+* TrivSqZeroExt R L) (b : B₂ →+* TrivSqZeroExt R L)
    (ha : ∀ x, (a x).fst = σ (l x)) (hb : ∀ x, (b x).fst = σ (m x))
    {Z Z₁ Z₂ : Schemeᵒᵖ ⥤ Type} (G : yoneda.obj (Spec (.of B)) ⟶ Z)
    (g : Z ⟶ yoneda.obj (Spec R)) (hg : G ≫ g = yoneda.map (Spec.algebraMap R B))
    (P : Z ⟶ Z₁) (Q : Z ⟶ Z₂) (p : Z₁ ⟶ yoneda.obj S₁)
    (hP : IsPullback P g p (yoneda.map f))
    (A : yoneda.obj (Spec (.of B₁)) ⟶ Z₁) (F : yoneda.obj D₂ ≅ Z₂)
    (hl : yoneda.map sp(l) ≫ A = G ≫ P) (hm : yoneda.map (sp(m) ≫ k) ≫ F.hom = G ≫ Q)
    (z : Z.obj (op (Spec (.of (TrivSqZeroExt R L)))))
    (hz : g.app _ z = sp(TrivSqZeroExt.inlHom R L))
    (h₁ : A.app _ sp(a) = P.app _ z) (h₂ : F.hom.app _ (sp(b) ≫ k) = Q.app _ z) :
    ∃ ρ : B →+* TrivSqZeroExt R L, (∀ x, (ρ x).fst = σ x) ∧
      (∀ x, ρ (l x) = a x) ∧ (∀ x, ρ (m x) = b x) := by
  let π := (TrivSqZeroExt.fstHom R R L).toRingHom
  let _ : TauCeti.AlgebraicGeometry.IsFirstOrderThickening sp(π) :=
    TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_fstHom
  obtain ⟨w,hw,hwl,hwm⟩ := bigJFixed_overlap_lift sp(π) sp(l) sp(m) k f sp(σ.toRingHom)
    sp(a) sp(b) sp(TrivSqZeroExt.inlHom R L) (Spec.algebraMap R B)
    (by rw [← Spec.map_comp,← Spec.map_comp]; congr 1; ext x; exact ha x)
    (by rw [← Spec.map_comp,← Spec.map_comp]; congr 1; ext x; exact hb x)
    (by
      change _ = _ ≫ Spec.map _
      rw [← Spec.map_comp,← Spec.map_comp]
      congr 1
      ext x
      exact (σ.commutes x).symm)
    G g hg P Q p hP A F hl hm (yonedaEquiv.symm z)
    (by apply yonedaEquiv.injective; rw [yonedaEquiv_comp,Equiv.apply_symm_apply,yonedaEquiv_yoneda_map]; exact hz)
    (by apply yonedaEquiv.injective; rw [yonedaEquiv_comp,yonedaEquiv_yoneda_map,yonedaEquiv_comp,Equiv.apply_symm_apply]; exact h₁)
    (by apply yonedaEquiv.injective; rw [yonedaEquiv_comp,yonedaEquiv_yoneda_map,yonedaEquiv_comp,Equiv.apply_symm_apply]; exact h₂)
  obtain ⟨φ,rfl⟩ := Spec.map_surjective w
  rw [← Spec.map_comp] at hw hwl hwm
  exact ⟨φ.hom, DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hw)),
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hwl)),
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hwm))⟩
end HodgeAtoms
