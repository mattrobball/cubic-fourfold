module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.affine_pullback

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms
universe u

set_option backward.isDefEq.respectTransparency false in
/-- On an affine pullback a linear map agrees with a transported sheaf map if they
agree on the pullbacks of global sections. -/
theorem affine_pullback_linear_ext {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (g : Y ⟶ X) {M N : X.Modules} [M.IsQuasicoherent] {P Q : Y.Modules}
    (e : (Scheme.Modules.pullback g).obj M ≅ P) (q : M ⟶ N)
    (b : (Scheme.Modules.pullback g).obj N ⟶ Q)
    (L : Γ(P, ⊤) →ₗ[Γ(Y, ⊤)] Γ(Q, ⊤))
    (h : ∀ z : Γ(M, ⊤), L (Scheme.Modules.Hom.app e.hom ⊤ (g.pullbackSections M ⊤ z)) =
      b.app ⊤ (g.pullbackSections N ⊤ (q.app ⊤ z))) (y : Γ(P, ⊤)) :
    L y = (e.inv ≫ (Scheme.Modules.pullback g).map q ≫ b).app ⊤ y := by
  let H := (Scheme.Modules.pullback g).map q ≫ b
  let A : Submodule Γ(Y, ⊤) Γ((Scheme.Modules.pullback g).obj M, ⊤) :=
    { carrier := {z | L (Scheme.Modules.Hom.app e.hom ⊤ z) = H.app ⊤ z}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at *
        rw [map_add, map_add, hx, hy, map_add]
      smul_mem' := by
        intro a x hx
        simp only [Set.mem_ofPred_eq] at *
        rw [Scheme.Modules.Hom.app_smul, map_smul, hx, Scheme.Modules.Hom.app_smul] }
  have htop : ⊤ ≤ A := by
    rw [← affine_pullback_span_of_span g M (fun x => x) (by simp)]
    apply Submodule.span_le.mpr
    rintro _ ⟨z, rfl⟩
    exact (h z).trans (congrArg (b.app ⊤) (Scheme.Hom.pullbackSections_naturality g _ ⊤ q z).symm)
  have hy : L (Scheme.Modules.Hom.app e.hom ⊤ (Scheme.Modules.Hom.app e.inv ⊤ y)) =
      H.app ⊤ (Scheme.Modules.Hom.app e.inv ⊤ y) := htop (Submodule.mem_top)
  exact (congrArg L (congrArg (fun k => Scheme.Modules.Hom.app k ⊤ y) e.inv_hom_id).symm).trans hy

end HodgeAtoms
