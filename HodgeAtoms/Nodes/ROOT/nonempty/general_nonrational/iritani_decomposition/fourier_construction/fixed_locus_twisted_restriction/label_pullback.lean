module
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.BaseChange

public section
open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry (ConnectedAlongSection)
namespace HodgeAtoms

/-- A labelling of the components of a fibre by sections is preserved
by arbitrary base change at every point above that fibre. -/
theorem bigJFixed_label_pullback {D S X T : Scheme.{0}}
    {f : D ⟶ S} {q : X ⟶ T} {u : X ⟶ D} {g : T ⟶ S}
    (pb : IsPullback u q f g) {I : Type}
    (r : I → (S ⟶ D)) (hr : ∀ i, r i ≫ f = 𝟙 S)
    (s : I → (T ⟶ X)) (hs : ∀ i, s i ≫ q = 𝟙 T)
    (e : ∀ i, s i ≫ u = g ≫ r i) (y : T)
    (h : Function.Bijective (β := _root_.ConnectedComponents (f.fiber (g y))) fun i =>
      ((ConnectedAlongSection.mk D S f (r i) (hr i)).sectionPoint (g y) :
        _root_.ConnectedComponents (f.fiber (g y)))) :
    Function.Bijective (β := _root_.ConnectedComponents (q.fiber y)) fun i =>
      ((ConnectedAlongSection.mk X T q (s i) (hs i)).sectionPoint y :
        _root_.ConnectedComponents (q.fiber y)) := by
  rw [Function.bijective_iff_existsUnique] at h ⊢
  intro c
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  have hx : q (q.fiberι y x) = y :=
    show q.fiberι y x ∈ q ⁻¹' {y} by rw [← q.range_fiberι]; exact Set.mem_range_self _
  have hit : u (q.fiberι y x) ∈ Set.range (f.fiberι (g y)) := by
    rw [f.range_fiberι]
    change f (u (q.fiberι y x)) = g y
    rw [← Scheme.Hom.comp_apply,pb.w,Scheme.Hom.comp_apply,hx]
  obtain ⟨z,hz⟩ := hit
  let A (i : I) : ConnectedAlongSection := ⟨D,S,f,r i,hr i⟩
  let B (i : I) : ConnectedAlongSection := ⟨X,T,q,s i,hs i⟩
  have mem (i : I) : ((B i).sectionPoint y : _root_.ConnectedComponents (q.fiber y)) = x ↔
      ((A i).sectionPoint (g y) : _root_.ConnectedComponents (f.fiber (g y))) = z := by
    rw [eq_comm,ConnectedComponents.coe_eq_coe']
    conv_rhs => rw [eq_comm,ConnectedComponents.coe_eq_coe']
    change x ∈ (B i).fiberComponent y ↔ z ∈ (A i).fiberComponent (g y)
    rw [← (B i).fiberι_preimage_locus,← (A i).fiberι_preimage_locus,
      (A i).locus_eq_preimage_of_isPullback (B i) u g pb (e i)]
    change u (q.fiberι y x) ∈ (A i).locus ↔ f.fiberι (g y) z ∈ (A i).locus
    rw [hz]
  obtain ⟨i,hi,uniq⟩ := h z
  exact ⟨i,(mem i).mpr hi,fun l hl => uniq l ((mem l).mp hl)⟩

end HodgeAtoms
