module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.isolate_section
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.Etale.LiftAcrossClosedImmersion

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- A smooth change of ambient inducing an etale change of closed
centres reduces locally to a smooth map fixing the centre, after
Cartesian etale refinements of both embeddings. -/
theorem regularSpecialization_etaleCentre {Z T X Y : Scheme.{0}}
    (i : T ⟶ Y) [IsClosedImmersion i] (j : Z ⟶ X) [IsClosedImmersion j]
    (p : X ⟶ Y) [Smooth p] (q : Z ⟶ T) [Etale q] (h : j ≫ p = q ≫ i) (z : Z) :
    ∃ (W A B : Scheme.{0}) (r : W ⟶ Z) (_ : IsOpenImmersion r) (_ : z ∈ Set.range r)
      (a : A ⟶ X) (b : B ⟶ Y) (m : W ⟶ A) (n : W ⟶ B) (g : A ⟶ B),
      Etale a ∧ Etale b ∧ Smooth g ∧ m ≫ g = n ∧ a ≫ p = g ≫ b ∧
      IsPullback m r a j ∧ IsPullback n (r ≫ q) b i := by
  obtain ⟨C, B, b, hb, hc⟩ :=
    Stacks.Etale.exists_etale_openCover_isomorphic_pullback_of_isClosedImmersion.{0, 0} i q
  let t := C.idx z
  let r := C.f t
  have hr : IsOpenImmersion r := inferInstanceAs (IsOpenImmersion (C.f t))
  obtain ⟨e, he⟩ := hc t
  let n := e.hom ≫ pullback.fst (b t) i
  have hn : IsPullback n (r ≫ q) (b t) i := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ e rfl he
    unfold n
    rw [Category.assoc, pullback.condition, ← Category.assoc, he]
  obtain ⟨O, ho, heq⟩ := j.isClosedEmbedding.isInducing.isOpen_iff.mp r.opensRange.isOpen
  let V : X.Opens := ⟨O, ho⟩
  have hv : j ⁻¹ᵁ V.ι.opensRange = r.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    exact TopologicalSpace.Opens.ext heq
  have sub : Set.range (r ≫ j) ⊆ Set.range V.ι := by
    rintro _ ⟨w, rfl⟩
    change r w ∈ j ⁻¹ᵁ V.ι.opensRange
    rw [hv]
    exact Set.mem_range_self w
  let l := IsOpenImmersion.lift V.ι (r ≫ j) sub
  have hl : l ≫ V.ι = r ≫ j := IsOpenImmersion.lift_fac _ _ _
  have sq := IsOpenImmersion.isPullback l r V.ι j hl.symm hv
  have : IsClosedImmersion l := MorphismProperty.of_isPullback sq.flip inferInstance
  let a := pullback.fst (V.ι ≫ p) (b t)
  let d := pullback.snd (V.ι ≫ p) (b t)
  have he' : Etale (b t) := hb t
  have comm : l ≫ V.ι ≫ p = n ≫ b t := by rw [← Category.assoc, hl, Category.assoc, h, hn.w, Category.assoc]
  let s := pullback.lift l n comm
  have sa : s ≫ a = l := pullback.lift_fst _ _ _
  have sd : s ≫ d = n := pullback.lift_snd _ _ _
  obtain ⟨U, k, hk, pb⟩ := regularSpecialization_isolateSection l s a sa
  refine ⟨_, _, _, r, hr, C.covers z, (U.ι ≫ a) ≫ V.ι, b t, k, n, U.ι ≫ d,
    inferInstance, he', inferInstance, ?_, ?_, ?_, hn⟩
  · rw [← Category.assoc, hk, sd]
  · have eq : a ≫ V.ι ≫ p = d ≫ b t := pullback.condition
    rw [Category.assoc, Category.assoc, eq, Category.assoc]
  · simpa only [Category.id_comp] using pb.paste_vert sq

end HodgeAtoms.Stack
