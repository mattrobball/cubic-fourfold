module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_test
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option backward.isDefEq.respectTransparency false
open Stack
/-- An isomorphism of marked maps transports the integral tests through a marking. -/
theorem bigJFixed_germ_iso (Y : Over S) [ModObj (T').X Y] {n : ℕ}
    {G H : MarkedMapObject Y.hom (𝟙 S) n} (e : G ⟶ H) (a : Fin n) :
    let station := fun ξ : MarkedMapObject Y.hom (𝟙 S) n =>
      ∀ (Q : Over S) [IsIntegral Q.left] [UniversallyOpen Q.hom]
        (j : Q.left ⟶ ξ.of.obj.curve.total) (_ : j ≫ ξ.of.obj.curve.toBase = Q.hom)
        (_ : ξ.of.obj.curve.marking a (IsLocalRing.closedPoint ℂ) ∈ Set.range j)
        (f : Q ⟶ Y), j ≫ ξ.of.obj.map ≫ pullback.fst _ _ = f.left →
        f ∈ (fixedPointFunctor (T').X Y).obj (op Q)
    station H → station G := by
  intro station h Q _ _ j hj hit f hf
  let p := e.iso.hom.hom
  refine h Q (j ≫ p.curve.hom) ?_ ?_ f ?_
  · rw [Category.assoc,p.curve.hom_comp_toBase,hj]
  · obtain ⟨z,hz⟩ := hit
    refine ⟨z,?_⟩
    rw [Scheme.Hom.comp_apply,hz]
    exact congrArg (fun u : S ⟶ H.of.obj.curve.total => u (IsLocalRing.closedPoint ℂ))
      (p.curve.marking_comp_hom a)
  · rw [Category.assoc,← Category.assoc p.curve.hom,p.hom_comp_map,hf]
end HodgeAtoms
