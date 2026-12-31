module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.EtaleLocalizationStabilizerMembership
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry (exists_lift_of_immersion_of_isReduced)
namespace HodgeAtoms

/-- Reducedness of prestable curves over fields allows comparison of the
marked pieces by their images, even when the ambient curve is reducible. -/
theorem bigJFixed_piece_iso {K : Type} [Field K] {T W V : Scheme.{0}}
    {π : Spec (.of K) ⟶ T} {n m : ℕ} {q : V ⟶ T} {r : W ⟶ T}
    (inc : W ⟶ V) [Mono inc]
    (G : PrestableMap (pullback.snd q π) n)
    (A B : PrestableMap (pullback.snd r π) m)
    (u : A.curve.total ⟶ G.curve.total) (v : B.curve.total ⟶ G.curve.total)
    [IsClosedImmersion u] [IsClosedImmersion v]
    (hu : u ≫ G.curve.toBase = A.curve.toBase) (hv : v ≫ G.curve.toBase = B.curve.toBase)
    (ha : u ≫ G.map ≫ pullback.fst _ _ = A.map ≫ pullback.fst _ _ ≫ inc)
    (hb : v ≫ G.map ≫ pullback.fst _ _ = B.map ≫ pullback.fst _ _ ≫ inc)
    (hr : Set.range u = Set.range v)
    (hm : ∀ i, (A.curve.marking i ≫ u) (IsLocalRing.closedPoint K) =
      (B.curve.marking i ≫ v) (IsLocalRing.closedPoint K)) :
    ∃ e : A ≅ B, e.hom.curve.hom ≫ v = u := by
  have := Stack.isReduced_of_prestableFamily_field K A.curve.toBase
  have := Stack.isReduced_of_prestableFamily_field K B.curve.toBase
  obtain ⟨f,hf⟩ := exists_lift_of_immersion_of_isReduced v u hr.le
  obtain ⟨g,hg⟩ := exists_lift_of_immersion_of_isReduced u v hr.ge
  let d : A.curve.total ≅ B.curve.total :=
    ⟨f,g,(cancel_mono u).mp (by rw [Category.assoc,hg,hf,Category.id_comp]),
      (cancel_mono v).mp (by rw [Category.assoc,hf,hg,Category.id_comp])⟩
  have base : f ≫ B.curve.toBase = A.curve.toBase := by
    rw [← hv,← Category.assoc,hf,hu]
  have map : f ≫ B.map = A.map := by
    apply pullback.hom_ext
    · apply (cancel_mono inc).mp
      simp only [Category.assoc]
      rw [← hb,← Category.assoc,hf,ha]
    · rw [Category.assoc,B.w,base,A.w]
  have mark (i) : A.curve.marking i ≫ f = B.curve.marking i := by
    have sub : Set.range (A.curve.marking i ≫ f) ⊆ Set.range (B.curve.marking i) := by
      rintro _ ⟨x,rfl⟩
      refine ⟨x,v.isClosedEmbedding.injective ?_⟩
      rw [Subsingleton.elim x (IsLocalRing.closedPoint K)]
      change (B.curve.marking i ≫ v) _ = ((A.curve.marking i ≫ f) ≫ v) _
      rw [Category.assoc,hf,hm]
    obtain ⟨t,ht⟩ := exists_lift_of_immersion_of_isReduced _ _ sub
    have he := congrArg (fun a => a ≫ B.curve.toBase) ht
    simp only [Category.assoc,base,PointedPrestableFamily.marking_comp_toBase,Category.comp_id] at he
    rw [← ht,he,Category.id_comp]
  let e := PointedPrestableFamily.isoMk d base mark
  refine ⟨PrestableMap.isoMk e (by unfold e; rw [PointedPrestableFamily.isoMk_hom_hom]; exact map),?_⟩
  simp only [PrestableMap.isoMk_hom_curve,e,PointedPrestableFamily.isoMk_hom_hom]
  exact hf
end HodgeAtoms
