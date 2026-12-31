module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.graph_vectors.api
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.power
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.descend
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_coordinates.cocharacter
public import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_eval_comparison
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import StacksFrontier.AlgebraicGeometry.Variety.RationalPointsHomExt

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "G₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))
local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

set_option backward.isDefEq.respectTransparency false in
/-- An identity coordinate of a lifted graph gives an algebraic retraction on
the quotient bases. The separated target makes this a closed immersion. -/
theorem powerGraph_isClosedImmersion (s : ℕ) (b : Bool)
    {U V B D : Over S} [ModObj (G₁).X U] [ModObj (G₂).X V]
    [AlgebraicGeometry.IsReduced ((G₂).X ⊗ V).left]
    [LocallyOfFiniteType ((G₂).X ⊗ V).hom]
    [LocallyOfFiniteType U.hom] [AlgebraicGeometry.IsReduced U.left] [LocallyOfFiniteType B.hom]
    [IsSeparated B.hom] [IsSeparated D.hom] [LocallyOfFiniteType V.hom]
    (π : U ⟶ B) (ρ : V ⟶ D)
    [Stack.IsFppfGTorsor (G := (G₁).X) π] [Stack.IsFppfGTorsor (G := (G₂).X) ρ]
    {IdxU IdxV : Type} (epsU : U ⟶ Over.mk (AffineSpace IdxU S ↘ S)) [IsOpenImmersion epsU.left]
    (epsV : V ⟶ Over.mk (AffineSpace IdxV S ↘ S))
    (x : IdxU ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s+1)))
    (y : IdxV ≃ ULift.{0} (Fin 2) × ULift.{0} (Fin (s+1)))
    (u : ComplexPoint U ≃ₜ 𝔼[s]) (v : ComplexPoint V ≃ₜ TorusVectors Bool s)
    (hu : ∀ (z : ComplexPoint U) k, (u z).val k = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((z ≫ epsU).left.appTop (AffineSpace.coord S (x.symm (⟨0⟩, ⟨k⟩)))))
    (hv : ∀ (z : ComplexPoint V) b k, (v z b).val k = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((z ≫ epsV).left.appTop (AffineSpace.coord S (y.symm (⟨finTwoEquiv.symm b⟩, ⟨k⟩)))))
    (av : ∀ (g : 𝟙_ (Over S) ⟶ (G₂).X) (z : ComplexPoint V), v (lift g z ≫ γ[(G₂).X,V]) =
      (fun b : Bool => TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
        (ClosedPointAction.baseIso.hom ≫ g) ⟨finTwoEquiv.symm b⟩) • v z)
    (E : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s)
    (hE : ∀ z : ComplexPoint U, E (z ≫ π) = TauCeti.BalancedProduct.mk ℂˣ (u z) PUnit.unit)
    (f : U ⟶ V) (g : B ⟶ D) (hfg : f ≫ ρ = π ≫ g)
    (hs : ∀ z : ComplexPoint U, v (z ≫ f) b = u z) :
    IsClosedImmersion g.left := by
  let σ := fun a : IdxU => y.symm (⟨finTwoEquiv.symm b⟩, (x a).2)
  obtain ⟨r, hr⟩ := positivePowerSection epsU epsV σ (fun _ => 1)
    (fun z => u.symm (v z b)) (by
      intro z a
      obtain ⟨⟨i,⟨k⟩⟩,rfl⟩ := x.symm.surjective a
      have hi : i = ⟨0⟩ := Subsingleton.elim _ _
      subst i
      simp only [σ, Equiv.apply_symm_apply, pow_one]
      rw [← hu, Homeomorph.apply_symm_apply, hv])
  have hr' (z : ComplexPoint V) : u (z ≫ r) = v z b := by
    rw [hr, Homeomorph.apply_symm_apply]
  have hInv : γ[(G₂).X,V] ≫ r ≫ π = snd (G₂).X V ≫ r ≫ π := by
    apply Stacks.Varieties.overHom_ext_of_points
    intro z
    have hz : lift (z ≫ fst _ _) (z ≫ snd _ _) = z := by
      rw [← comp_lift, lift_fst_snd]
      exact Category.comp_id z
    apply E.injective
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, hE, hE,
      hr', hr', ← hz, av]
    simp only [lift_snd, torusVectors_smul_apply]
    rw [TauCeti.BalancedProduct.mk_smul_left]
  obtain ⟨a, ha, _⟩ := Stack.IsFppfGTorsor.existsUnique_descend (G := (G₂).X) ρ (r ≫ π) hInv
  have fr : f ≫ r ≫ π = π := by
    apply Stacks.Varieties.overHom_ext_of_points
    intro z
    apply E.injective
    rw [← Category.assoc, ← Category.assoc, hE, hE, hr', hs]
  have hga : g ≫ a = 𝟙 B := by
    apply (Stack.IsFppfGTorsor.existsUnique_descend (G := (G₁).X) π π
      (Stack.IsFppfGTorsor.actOver (G := (G₁).X) (π := π))).unique
    · rw [← Category.assoc, ← hfg, Category.assoc, ha, fr]
    · exact Category.comp_id _
  have : IsSeparated (a.left ≫ B.hom) := by rw [a.w]; infer_instance
  have : IsSeparated a.left := IsSeparated.of_comp a.left B.hom
  have : IsClosedImmersion (g.left ≫ a.left) := by
    rw [← Over.comp_left, hga, Over.id_left]
    infer_instance
  exact IsClosedImmersion.of_comp g.left a.left

end HodgeAtoms
