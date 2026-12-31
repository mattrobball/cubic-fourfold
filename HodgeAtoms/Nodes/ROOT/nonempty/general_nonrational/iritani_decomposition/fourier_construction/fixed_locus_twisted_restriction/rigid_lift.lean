module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_tangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_root

public section
open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- Root the label before lifting it. The resulting power acts over the
original label, preserves each component and fixes any prescribed finite
set invariant under component-preserving lifts. -/
theorem bigJFixed_rigid_lift (Y : Over S) [ModObj (T).X Y]
    {n : ℕ} (ξ : MarkedMapObject Y.hom (𝟙 S) n) [IsNoetherian ξ.of.obj.curve.total]
    (W : Set ξ.of.obj.curve.total) (hW : W.Finite)
    (g : Over.mk (𝟙 S) ⟶ (T).X) (hg : IsOfFinOrder g) :
    let A := TargetPresheafAction.ofModObj T Y
    ∃ (h : Over.mk (𝟙 S) ⟶ (T).X) (N : ℕ), IsOfFinOrder h ∧ 0 < N ∧ h ^ N = g ∧
    ∀ φ : ξ.of.obj.curve ≅ ξ.of.obj.curve,
      φ.hom.hom ≫ ξ.of.obj.map = ξ.of.obj.map ≫ (A.act (Over.mk (𝟙 S)) h).hom →
    let ψ := (Aut.of φ ^ N).asIso
    ψ.hom.hom ≫ ξ.of.obj.map = ξ.of.obj.map ≫ (A.act (Over.mk (𝟙 S)) g).hom ∧
    (∀ Z ∈ irreducibleComponents ξ.of.obj.curve.total, ψ.hom.hom '' Z = Z) ∧
    ((∀ (k : ℕ), (∀ Z ∈ irreducibleComponents ξ.of.obj.curve.total,
        (Aut.of φ ^ k).asIso.hom.hom '' Z = Z) →
        Set.MapsTo (Aut.of φ ^ k).asIso.hom.hom W W) →
      ∀ x ∈ W, ψ.hom.hom x = x) := by
  intro A
  obtain ⟨r,hr,comp⟩ := bigJFixed_component_power (X := ξ.of.obj.curve.total)
  obtain ⟨s,hs,pts⟩ := bigJFixed_point_power W hW
  obtain ⟨h,hh,he⟩ := bigJFixed_torus_root g hg (r * s) (Nat.mul_pos hr hs)
  refine ⟨h,r * s,hh,Nat.mul_pos hr hs,he,?_⟩
  intro φ lift ψ
  let C := ξ.of.obj.curve
  let e : Aut C := Aut.of φ
  let P : Aut C →* Aut C.total := {
    toFun := fun a => Aut.of (asIso a.asIso.hom.hom)
    map_one' := by apply Aut.ext; apply Iso.ext; rfl
    map_mul' := by intro a b; apply Aut.ext; apply Iso.ext; rfl }
  have eq (k : ℕ) : (P e ^ k).asIso.hom = (e ^ k).asIso.hom.hom := by
    rw [← map_pow]
    rfl
  have hc (k : ℕ) := comp (P e) k
  simp only [eq] at hc
  refine ⟨?_,hc s,?_⟩
  · have power (l : ℕ) : (e ^ l).asIso.hom.hom ≫ ξ.of.obj.map =
        ξ.of.obj.map ≫ (A.act (Over.mk (𝟙 S)) (h ^ l)).hom := by
      induction l with
      | zero =>
        erw [pow_zero,pow_zero,A.act_one,Category.comp_id]
        exact Category.id_comp _
      | succ l ih =>
        rw [pow_succ' e,pow_succ' h,A.act_mul]
        change ((e ^ l).asIso.hom.hom ≫ φ.hom.hom) ≫ _ = _
        rw [Category.assoc,lift,← Category.assoc,ih,Category.assoc]
    rw [← he]
    exact power _
  · intro inv x hx
    have h1 := hc 1
    rw [Nat.mul_one] at h1
    have hm := inv r h1
    have hm' : Set.MapsTo (P e ^ r).asIso.hom W W := by rw [eq]; exact hm
    have hp := pts _ hm' x hx
    rw [← pow_mul, eq] at hp
    exact hp

end HodgeAtoms
