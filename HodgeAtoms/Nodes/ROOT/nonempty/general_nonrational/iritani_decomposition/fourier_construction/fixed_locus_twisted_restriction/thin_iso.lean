module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms



set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ

open CategoryTheory.Limits IsLocalRing Opposite
/-- Isolation in the inverse image of the fixed target is invariant
under a pointed isomorphism and gives an actual factorization of the marking. -/
theorem bigJFixed_thin_iso {Y F : Over S} (i : F ⟶ Y) [IsClosedImmersion i.left]
    {n : ℕ} {M N : MarkedMapObject Y.hom (𝟙 S) n}
    (p : M ⟶ N) (j : Fin n) :
    let l := M.of.obj.map ≫ pullback.fst _ _
    let k := N.of.obj.map ≫ pullback.fst _ _
    let x := M.of.obj.curve.marking j (closedPoint ℂ)
    let z := N.of.obj.curve.marking j (closedPoint ℂ)
    connectedComponentIn (l ⁻¹' Set.range i.left) x = {x} →
    connectedComponentIn (k ⁻¹' Set.range i.left) z = {z} ∧
      z ∈ k ⁻¹' Set.range i.left ∧
      ∃ a : S ⟶ F.left, a ≫ i.left = N.of.obj.curve.marking j ≫ k := by
  intro l k x z h
  let f := p.iso.hom.hom.curve.hom
  have : IsIso f := by
    refine ⟨p.iso.inv.hom.curve.hom,?_,?_⟩
    · exact congrArg (fun t => t.hom.curve.hom) p.iso.hom_inv_id
    · exact congrArg (fun t => t.hom.curve.hom) p.iso.inv_hom_id
  have map : f ≫ k = l := by
    unfold k
    rw [← Category.assoc,p.iso.hom.hom.hom_comp_map]
  have mark : f x = z := congrArg (fun t : S ⟶ N.of.obj.curve.total => t (closedPoint ℂ))
    (p.iso.hom.hom.curve.marking_comp_hom j)
  have eq : f '' connectedComponentIn (l ⁻¹' Set.range i.left) x =
      connectedComponentIn (k ⁻¹' Set.range i.left) z := by
    rw [← map,← mark]
    exact f.homeomorph.isInducing.image_connectedComponentIn_preimage
      (F := k ⁻¹' Set.range i.left) (y := x) (fun w _ => f.homeomorph.surjective w)
  rw [h,Set.image_singleton,mark] at eq
  have hz := connectedComponentIn_subset (k ⁻¹' Set.range i.left) z
  rw [← eq] at hz
  have hit := hz (Set.mem_singleton z)
  have sub : Set.range (N.of.obj.curve.marking j ≫ k) ⊆ Set.range i.left := by
    rintro _ ⟨y,rfl⟩
    rw [Subsingleton.elim y (closedPoint ℂ)]
    exact hit
  exact ⟨eq.symm,hit,_,Stacks.AlgebraicGeometry.IsClosedImmersion.liftOfReduced_fac i.left _ sub⟩
end HodgeAtoms
