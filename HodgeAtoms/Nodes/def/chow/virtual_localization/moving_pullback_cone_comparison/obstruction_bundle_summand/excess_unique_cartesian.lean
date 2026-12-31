module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_map
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_base_change.isTwoCartesianWithCell_identity

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- A section of the first projection of a 2-Cartesian square, whose composite with the
second projection is the given section of the second projection, exhibits a 2-Cartesian
square over the base. -/
theorem isTwoCartesian_of_zero_components
    {W V U M : StackInGroupoids.{u}}
    {pr₁ : W.toSchPseudofunctor ⟶ V.toSchPseudofunctor}
    {pr₂ : W.toSchPseudofunctor ⟶ U.toSchPseudofunctor}
    {π : V.toSchPseudofunctor ⟶ M.toSchPseudofunctor}
    {πU : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor}
    (hsq : IsTwoCartesian pr₁ pr₂ π πU)
    {s₀ : M.toSchPseudofunctor ⟶ U.toSchPseudofunctor} (ε : s₀ ≫ πU ≅ 𝟙 M.toSchPseudofunctor)
    {zero : V.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    (ez₁ : Nonempty (zero ≫ pr₁ ≅ 𝟙 V.toSchPseudofunctor))
    (ez₂ : Nonempty (zero ≫ pr₂ ≅ π ≫ s₀)) :
    IsTwoCartesian π zero s₀ pr₂ := by
  obtain ⟨δ, hδ⟩ := exists_twoCartesianCell hsq
  obtain ⟨ez₁⟩ := ez₁
  obtain ⟨ez₂⟩ := ez₂
  let ρ : π ≫ 𝟙 M.toSchPseudofunctor ≅ 𝟙 V.toSchPseudofunctor ≫ π :=
    ((λ_ π) ≪≫ (ρ_ π).symm).symm
  let θ : (π ≫ s₀) ≫ πU ≅ 𝟙 V.toSchPseudofunctor ≫ π :=
    (α_ π s₀ πU) ≪≫ Bicategory.whiskerLeftIso π ε ≪≫ ρ
  let pathA : (zero ≫ pr₂) ≫ πU ≅ 𝟙 V.toSchPseudofunctor ≫ π :=
    Bicategory.whiskerRightIso ez₂ πU ≪≫ θ
  let pathB : (zero ≫ pr₂) ≫ πU ≅ 𝟙 V.toSchPseudofunctor ≫ π :=
    (α_ zero pr₂ πU) ≪≫ Bicategory.whiskerLeftIso zero δ.symm ≪≫
      (α_ zero pr₁ π).symm ≪≫ Bicategory.whiskerRightIso ez₁ π
  let Ψ : π ≅ π := (λ_ π).symm ≪≫ (pathA.symm ≪≫ pathB) ≪≫ (λ_ π)
  let ez₂adj : zero ≫ pr₂ ≅ π ≫ s₀ := ez₂ ≪≫ Bicategory.whiskerRightIso Ψ s₀
  have compat : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : V.toSchPseudofunctor.obj T),
      (πU.app T).toFunctor.map (cellAt ez₂adj.hom T x) ≫ cellAt θ.hom T x =
      cellAt δ.symm.hom T ((zero.app T).toFunctor.obj x) ≫
        (π.app T).toFunctor.map (cellAt ez₁.hom T x) := by
    intro T x
    have htθ : cellAt θ.hom T x =
        cellAt ε.hom T ((π.app T).toFunctor.obj x) ≫ cellAt ρ.hom T x := by
      change 𝟙 _ ≫ _ = _
      exact Category.id_comp _
    have hρc : cellAt ρ.hom T x = 𝟙 _ := by
      change 𝟙 _ ≫ 𝟙 _ = _
      exact Category.id_comp _
    have hθc : cellAt θ.hom T x =
        cellAt ε.hom T ((π.app T).toFunctor.obj x) := by
      rw [htθ, hρc]
      exact Category.comp_id _
    have hAc : cellAt pathA.hom T x =
        (πU.app T).toFunctor.map (cellAt ez₂.hom T x) ≫
          cellAt ε.hom T ((π.app T).toFunctor.obj x) := by
      have h1 : cellAt pathA.hom T x =
          (πU.app T).toFunctor.map (cellAt ez₂.hom T x) ≫ cellAt θ.hom T x := rfl
      rw [h1, hθc]
    have hBc : cellAt pathB.hom T x =
        cellAt δ.symm.hom T ((zero.app T).toFunctor.obj x) ≫
          (π.app T).toFunctor.map (cellAt ez₁.hom T x) := by
      change 𝟙 _ ≫ cellAt δ.symm.hom T ((zero.app T).toFunctor.obj x) ≫ 𝟙 _ ≫
        (π.app T).toFunctor.map (cellAt ez₁.hom T x) = _
      simp
    have hlaminv : cellAt (λ_ π).inv T x = 𝟙 _ := rfl
    have hlam : cellAt (λ_ π).hom T x = 𝟙 _ := rfl
    have hΨa : cellAt Ψ.hom T x =
        cellAt (λ_ π).inv T x ≫ (cellAt pathA.inv T x ≫ cellAt pathB.hom T x) ≫
          cellAt (λ_ π).hom T x := rfl
    have hΨc : cellAt Ψ.hom T x = cellAt pathA.inv T x ≫ cellAt pathB.hom T x := by
      rw [hΨa, hlaminv, hlam]
      simp
    have hAdjc : cellAt ez₂adj.hom T x =
        cellAt ez₂.hom T x ≫ (s₀.app T).toFunctor.map (cellAt Ψ.hom T x) := rfl
    have hinvA : cellAt pathA.hom T x ≫ cellAt pathA.inv T x = 𝟙 _ :=
      congrArg (fun m => cellAt m T x) pathA.hom_inv_id
    have hεnat : (πU.app T).toFunctor.map ((s₀.app T).toFunctor.map (cellAt Ψ.hom T x)) ≫
        cellAt ε.hom T ((π.app T).toFunctor.obj x) =
        cellAt ε.hom T ((π.app T).toFunctor.obj x) ≫ cellAt Ψ.hom T x :=
      (ε.hom.as.app T).toNatTrans.naturality (cellAt Ψ.hom T x)
    calc (πU.app T).toFunctor.map (cellAt ez₂adj.hom T x) ≫ cellAt θ.hom T x
        = (πU.app T).toFunctor.map (cellAt ez₂.hom T x) ≫
            (πU.app T).toFunctor.map ((s₀.app T).toFunctor.map (cellAt Ψ.hom T x)) ≫
            cellAt ε.hom T ((π.app T).toFunctor.obj x) := by
          rw [hAdjc, hθc, Functor.map_comp, Category.assoc]
      _ = (πU.app T).toFunctor.map (cellAt ez₂.hom T x) ≫
            cellAt ε.hom T ((π.app T).toFunctor.obj x) ≫ cellAt Ψ.hom T x := by
          simp only [hεnat]
      _ = cellAt pathB.hom T x := by
          rw [← Category.assoc, ← hAc, hΨc, ← Category.assoc, hinvA]
          exact Category.id_comp _
      _ = cellAt δ.symm.hom T ((zero.app T).toFunctor.obj x) ≫
            (π.app T).toFunctor.map (cellAt ez₁.hom T x) := hBc
  have hρ := withCell_symm (isTwoCartesianWithCell_identity (X := V) (S := M) π)
  apply isTwoCartesian_of_withCell
    (withCell_cancel (withCell_symm hδ) hρ (e := s₀) (e₁ := zero) ε.hom ez₁.hom
      ez₂adj.symm ?_)
  intro T x
  have hi : cellAt ez₂adj.inv T x ≫ cellAt ez₂adj.hom T x = 𝟙 _ :=
    congrArg (fun m => cellAt m T x) ez₂adj.inv_hom_id
  have ht : cellAt θ.hom T x =
      cellAt ε.hom T ((π.app T).toFunctor.obj x) ≫ cellAt ρ.hom T x := by
    change 𝟙 _ ≫ _ = _
    exact Category.id_comp _
  change (πU.app T).toFunctor.map (cellAt ez₂adj.inv T x) ≫ _ = _
  rw [← compat T x, ← Category.assoc, ← Functor.map_comp, hi, (πU.app T).toFunctor.map_id]
  exact (Category.id_comp _).trans ht

end HodgeAtoms.Stack
