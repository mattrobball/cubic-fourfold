module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.split_curve.family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.singular_side
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.node_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.clopen_nodes

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
local notation "Fam(" p "," n ")" => Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor p n)

/-- A finite list of numberings suffices to split at a node, keeping a singularity on the
right whenever the initial curve has a second singular point. -/
theorem exists_split_of_family_oriented (k : ℕ) :
    ∃ (I : Type) (_ : Finite I) (n m : I → ℕ) (a : ∀ i, Fin (n i)) (b : ∀ i, Fin (m i))
      (e : ∀ i, OneNodeMarks (a i) (b i) ≃ Fin k),
    ∀ {S Y : Scheme.{0}} {sY : Y ⟶ S} [LocallyOfFiniteType sY] (D : Fam(sY,k))
      {K : Type} [Field K] [IsAlgClosed K] (_ : D.base.left = Spec (.of K))
      (_ : (stableMapObjectProperty sY k).prop ⟨op D.base⟩ D.fiber)
      (x y : D.fiber.of.obj.curve.total) (_ : x ∉ D.fiber.of.obj.curve.toBase.smoothLocus)
      (_ : y ∉ D.fiber.of.obj.curve.toBase.smoothLocus),
      ∃ (i : I) (P : Fam(sY,n i)) (Q : Fam(sY,m i)) (_ : OneNodeGlued (a i) (b i) (e i) P Q D),
        (stableMapObjectProperty sY (n i)).prop ⟨op P.base⟩ P.fiber ∧
        (stableMapObjectProperty sY (m i)).prop ⟨op Q.base⟩ Q.fiber ∧
        (x ≠ y → ∃ z, z ∉ Q.fiber.of.obj.curve.toBase.smoothLocus) := by
  classical
  choose n m a b e he using fun J : Set (Fin k) => exists_numbering J
  let I := Set (Fin k) × Bool
  let L : I → Σ n m : ℕ, Σ a : Fin n, Σ b : Fin m, OneNodeMarks a b ≃ Fin k
    | (J,false) => ⟨n J,m J,a J,b J,e J⟩
    | (J,true) => ⟨m J,n J,b J,a J,(Equiv.sumComm _ _).trans (e J)⟩
  refine ⟨I, inferInstance, fun i => (L i).1, fun i => (L i).2.1, fun i => (L i).2.2.1,
    fun i => (L i).2.2.2.1, fun i => (L i).2.2.2.2, ?_⟩
  intro S Y sY _ D K _ _ hD st x y hx hy
  obtain ⟨J, hJ⟩ := exists_split_of_family D hD st x hx
  obtain ⟨P,Q,g,hP,hQ,node⟩ := hJ J (.inl rfl) (a J) (b J) (e J) (he J).1 (he J).2
  by_cases h : x = y
  · exact ⟨(J,false),P,Q,g,hP,hQ,fun ne => False.elim (ne h)⟩
  obtain ⟨⟨_,_⟩,_,_⟩ := g.closed
  haveI : IsIso g.baseLeft.hom.left := ((Over.forget S).mapIso g.baseLeft).isIso_hom
  haveI : IsIso g.baseRight.hom.left := ((Over.forget S).mapIso g.baseRight).isIso_hom
  haveI : LocallyOfFinitePresentation (g.left ≫ D.fiber.of.obj.curve.toBase) := by
    rw [g.left_base]; infer_instance
  haveI : LocallyOfFinitePresentation (g.right ≫ D.fiber.of.obj.curve.toBase) := by
    rw [g.right_base]; infer_instance
  rcases exists_singular_of_pushout g.isPushout _ y hy
      (fun ⟨z,hz⟩ => h ((node z).symm.trans ((congrArg (fun f : D.base.left ⟶ D.fiber.of.obj.curve.total =>
        f z) (Category.assoc _ _ _)).symm.trans hz))) with ⟨z,hz⟩ | ⟨z,hz⟩
  · refine ⟨(J,true),Q,P,⟨g.baseRight,g.baseLeft,g.right,g.left,g.isPushout.flip,
      g.right_base,g.left_base,g.right_map,g.left_map,fun t => g.right_mark t,fun t => g.left_mark t⟩,
      hQ,hP, fun _ => ⟨z,?_⟩⟩
    simp only [g.left_base] at hz
    exact fun hm => hz ((mem_smoothLocus_comp_iso _ _ _).mpr hm)
  · refine ⟨(J,false),P,Q,g,hP,hQ,fun _ => ⟨z,?_⟩⟩
    simp only [g.right_base] at hz
    exact fun hm => hz ((mem_smoothLocus_comp_iso _ _ _).mpr hm)

end HodgeAtoms
