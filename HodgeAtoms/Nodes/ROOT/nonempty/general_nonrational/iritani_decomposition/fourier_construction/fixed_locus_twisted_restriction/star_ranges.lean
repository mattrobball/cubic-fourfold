module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutch_cover
public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- The closed pieces of a family star cover the domain. Distinct
branches are disjoint and each meets the centre precisely at its slot. -/
theorem bigJFixed_star_ranges {S : Scheme.{0}} {Y F : Over S} {i : F ⟶ Y}
    {B : Over S} {m : ℕ} {G : MarkedMapObject Y.hom B.hom (m+1)}
    (d : BigJFixedStarFamily i (B := B) G) :
    let sec := fun j => d.centre.of.obj.curve.marking (d.slot j).castSucc
    (∀ x : G.of.obj.curve.total, x ∈ Set.range d.left ∨ ∃ j, x ∈ Set.range (d.right j)) ∧
    (∀ j k, j ≠ k → Disjoint (Set.range (d.right j)) (Set.range (d.right k))) ∧
    (∀ j, Set.range (d.right j) ∩ Set.range d.left = Set.range (sec j ≫ d.left)) ∧
    ∃ r : G.of.obj.curve.total ⟶ d.centre.of.obj.curve.total,
      d.left ≫ r = 𝟙 _ ∧ ∀ j, d.right j ≫ r = (d.arm j).of.obj.curve.toBase ≫ sec j := by
  intro sec
  obtain ⟨r,⟨hl,hr⟩,_⟩ := d.glue _ (𝟙 _)
    (fun j => (d.arm j).of.obj.curve.toBase ≫ sec j) (by
      intro j
      rw [Category.comp_id,← Category.assoc,(d.arm j).of.obj.curve.marking_comp_toBase,
        Category.id_comp])
  have arm (j) {x} (hx : x ∈ Set.range (d.right j)) : r x ∈ Set.range (sec j) := by
    obtain ⟨z,rfl⟩ := hx
    change (d.right j ≫ r) z ∈ _
    rw [hr]
    exact ⟨_,rfl⟩
  refine ⟨?_,?_,?_,r,hl,hr⟩
  · have := d.finite
    let X : Option d.I → Scheme.{0} := fun j =>
      j.elim d.centre.of.obj.curve.total (fun u => (d.arm u).of.obj.curve.total)
    let u : ∀ j, X j ⟶ G.of.obj.curve.total := fun j => match j with
      | none => d.left
      | some k => d.right k
    have : ∀ j, IsClosedImmersion (u j) := by
      rintro (_|k)
      · exact d.closed
      · exact d.closedArm k
    intro x
    obtain ⟨_|k,h⟩ := bigJFixed_clutch_cover X u (fun _ : d.I => none) some sec
      (fun j => (d.arm j).of.obj.curve.marking (Fin.last _)) d.attach (by
        intro Z f eq
        obtain ⟨g,⟨a,b⟩,uniq⟩ := d.glue Z (f none) (fun j => f (some j)) eq
        refine ⟨g,?_,fun t ht => uniq t ⟨ht none,fun j => ht (some j)⟩⟩
        rintro (_|j)
        · exact a
        · exact b j) x
    · exact .inl h
    · exact .inr ⟨k,h⟩
  · intro j k ne
    exact Set.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (d.centre.of.obj.curve.pairwise_disjoint_range
        (fun h => ne (d.slot.injective (Fin.castSucc_injective _ h)))) (arm j hx) (arm k hy)
  · intro j
    ext x
    constructor
    · rintro ⟨hx,z,rfl⟩
      have h := arm j hx
      change (d.left ≫ r) z ∈ _ at h
      rw [hl] at h
      obtain ⟨y,hy⟩ := h
      exact ⟨y,congrArg d.left.base hy⟩
    · rintro ⟨y,rfl⟩
      exact ⟨⟨_,congrArg (fun t : B.left ⟶ G.of.obj.curve.total => t y) (d.attach j).symm⟩,
        ⟨_,rfl⟩⟩
end HodgeAtoms
