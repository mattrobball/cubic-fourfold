module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.twist_diagonal
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.twist_line_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.hyperplane_linearization_pullback
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.Effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
theorem descend_linearized_invertible {S X V : Scheme} {G : Over S} [GrpObj G]
    (p : X ⟶ S) [ModObj G (Over.mk p)] (f : X ⟶ V) [Smooth f] [Surjective f]
    (h : IsPullback γ[G,Over.mk p].left (snd G (Over.mk p)).left f f)
    (L : InvertibleSheaf X) (lin : CoherentLinearizationGeneral (G := G) p L.obj) :
    ∃ M : InvertibleSheaf V, Nonempty ((Scheme.Modules.pullback f).obj M.obj ≅ L.obj) := by
  have hf : Sieve.ofArrows (fun _ : Unit => X) (fun _ => f) ∈ Scheme.fpqcTopology V := by
    apply Stacks.Descent.sieve_ofArrows_mem_fpqcTopology
    apply Scheme.fppfPrecoverage_le_fpqcPrecoverage
    rw [Presieve.ofArrows_pUnit]
    exact Scheme.Hom.singleton_mem_fppfPrecoverage f
  rcases lin with ⟨i, -, -, hc⟩
  extract_lets a q m b r hma hbq hmq at hc
  have h' : IsPullback b r q a :=
    (action_composable_pairs G (Over.mk p) γ[G,Over.mk p]).map (Over.forget S)
  refine descend_invertible_of_relation (X := (Over.forget S).obj (Over.mk p))
    (R := (Over.forget S).obj (G ⊗ Over.mk p))
    (P := (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk p)) f hf a q m b r h h' hma hmq hbq L i ?_
  · as_aux_lemma => with_reducible exact hc

set_option backward.isDefEq.respectTransparency false in
theorem associatedBundle_descend_invertible {S : Scheme} {G U B Y : Over S}
    [GrpObj G] [ModObj G U] [aY : ModObj G Y] {π : U ⟶ B} [IsFppfGTorsor (G := G) π]
    {V : Over B.left} {q : U ⊗ Y ⟶ (Over.map B.hom).obj V}
    (h : IsAlgebraicAssociatedBundle γ[G, U] γ[G, Y] π V q)
    [IsLocallyNoetherian Y.left] [IsLocallyNoetherian (U ⊗ Y).left]
    [Smooth q.left] [Surjective q.left]
    (L : InvertibleSheaf Y.left) (lin : letI : ModObj G (Over.mk Y.hom) := aY
      CoherentLinearizationGeneral (G := G) Y.hom L.obj) :
    ∃ M : InvertibleSheaf V.left, Nonempty ((Scheme.Modules.pullback q.left).obj M.obj ≅
      (Scheme.Modules.pullback (snd U Y).left).obj L.obj) := by
  obtain ⟨A,hA⟩ := exists_diagonal_action G U Y
  letI := A
  have hp : IsPullback γ[G,U ⊗ Y] (snd G (U ⊗ Y)) q q := by
    change IsPullback A.smul _ _ _
    rw [hA]
    exact associatedBundle_kernelPair h
  let j := snd U Y
  have hj : γ[G,U ⊗ Y] ≫ j = G ◁ j ≫ γ[G,Y] := by
    change A.smul ≫ j = _
    rw [hA, lift_snd]
  have hi : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y.left L.obj := L.property
  let N : InvertibleSheaf (U ⊗ Y).left := ⟨_, TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback j.left L.obj⟩
  have hc := qc_finite_type_is_coherent_module (X := (U ⊗ Y).left) N.obj
  letI : ModObj G (Over.mk Y.hom) := aY
  letI : ModObj G (Over.mk (U ⊗ Y).hom) := A
  obtain ⟨lin', -⟩ := CoherentLinearizationGeneral.exists_ofEquivariant
    Y.hom (U ⊗ Y).hom L.obj lin j.left (Over.w j)
    hc (G ◁ j).left
    (congrArg Over.Hom.left hj) (congrArg Over.Hom.left (whiskerLeft_snd G j))
    (congrArg Over.Hom.left (whiskerLeft_fst G j))
  exact descend_linearized_invertible (G := G) (U ⊗ Y).hom q.left
    (hp.map (Over.forget S)) N lin'

end HodgeAtoms
