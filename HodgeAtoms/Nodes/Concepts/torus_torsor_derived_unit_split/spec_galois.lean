module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.ComoduleAction
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois
import TauCeti.Algebra.HopfAlgebra.Antipode
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.galois_points

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti
open scoped TensorProduct MonObj

namespace HodgeAtoms.Stack

universe u

/-- A relative affine action whose point orbits are the fibres has
coinvariant base and injective canonical Galois map. -/
theorem spec_action_coinvariants_galois
    {R H A B : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra B A]
    [IsScalarTower R B A] [ComoduleAlgebra R H A] :
    let F := AlgebraicGeometry.algSpec (CommRingCat.of R)
    let G := ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))).X
    let X := F.obj (op (CommAlgCat.of R A))
    let act : ModObj G X := ComoduleAlgebra.specModObj R H A
    let π := F.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom R B A)).op
    (∀ (D : Over (Spec (CommRingCat.of R))) (x y : D ⟶ X),
      x ≫ π = y ≫ π ↔ ∃ g : D ⟶ G, g • x = y) →
    ∃ hB : ∀ b : B, algebraMap B A b ∈ ComoduleAlgebra.coinvariants R H A,
      Function.Injective (ComoduleAlgebra.galoisMap B hB) := by
  intro F G X act π horbit
  let _ : F.Faithful := AlgebraicGeometry.algSpec.instFaithful (R := CommRingCat.of R)
  let _ : F.Full := AlgebraicGeometry.algSpec.instFull (R := CommRingCat.of R)
  have base (T : Type u) [CommRing T] [Algebra R T] (x y : A →ₐ[R] T) :
      F.map (CommAlgCat.ofHom x).op ≫ π = F.map (CommAlgCat.ofHom y).op ≫ π ↔
        ∀ b : B, x (algebraMap B A b) = y (algebraMap B A b) := by
    dsimp only [π]
    rw [← Functor.map_comp, ← Functor.map_comp]
    constructor
    · intro h b
      exact congrArg (fun f : op (CommAlgCat.of R T) ⟶ op (CommAlgCat.of R B) =>
        f.unop.hom b) (F.map_injective h)
    · intro h
      apply congrArg F.map
      apply Quiver.Hom.unop_inj
      exact CommAlgCat.hom_ext (AlgHom.ext h)
  have hB (b : B) : algebraMap B A b ∈ ComoduleAlgebra.coinvariants R H A := by
    let x : A →ₐ[R] A ⊗[R] H := Algebra.TensorProduct.includeLeft
    let j : H →ₐ[R] A ⊗[R] H := Algebra.TensorProduct.includeRight
    let S := HopfAlgebra.antipodeAlgHom R H
    let g := j.comp S
    have hg : g.comp S = j :=
      AlgHom.ext fun a => congrArg j (TauCeti.HopfAlgebra.antipode_antipode (R := R) a)
    let g' : F.obj (op (CommAlgCat.of R (A ⊗[R] H))) ⟶ G := F.map (CommAlgCat.ofHom g).op
    have hsm : g' • F.map (CommAlgCat.ofHom x).op =
        F.map (CommAlgCat.ofHom (ComoduleAlgebra.coactAlgHom R H A)).op := by
      refine (ComoduleAlgebra.specModObj_smul_map R H A (A ⊗[R] H) g x).trans ?_
      have hl : Algebra.TensorProduct.lift x (g.comp S) (fun _ _ => Commute.all _ _) =
          AlgHom.id R (A ⊗[R] H) := by
        rw [hg]
        exact Algebra.TensorProduct.lift_includeLeft_includeRight
      rw [hl, AlgHom.id_comp]
    have he := (horbit _ _ _).2 ⟨_, hsm⟩
    apply ComoduleAlgebra.mem_coinvariants.mpr
    simpa only [x, Algebra.TensorProduct.includeLeft_apply, ComoduleAlgebra.coactAlgHom_apply] using
      ((base _ x (ComoduleAlgebra.coactAlgHom R H A)).1 he b).symm
  refine ⟨hB, galoisMap_injective_of_point_transitivity hB ?_⟩
  intro T _ _ x y hxy
  obtain ⟨g, hg⟩ := (horbit _ _ _).1 ((base T x y).2 hxy)
  let pointG : H →ₐ[R] T := (F.preimage g).unop.hom
  have hpointG : F.map (CommAlgCat.ofHom pointG).op = g := F.map_preimage g
  refine ⟨pointG.comp (HopfAlgebra.antipodeAlgHom R H), ?_⟩
  have he := (ComoduleAlgebra.specModObj_smul_map R H A T pointG x).symm.trans
    ((congrArg (fun k : F.obj (op (CommAlgCat.of R T)) ⟶ G =>
      k • F.map (CommAlgCat.ofHom x).op) hpointG).trans hg)
  exact congrArg (fun f : op (CommAlgCat.of R T) ⟶ op (CommAlgCat.of R A) =>
    f.unop.hom) (F.map_injective he)

end HodgeAtoms.Stack
