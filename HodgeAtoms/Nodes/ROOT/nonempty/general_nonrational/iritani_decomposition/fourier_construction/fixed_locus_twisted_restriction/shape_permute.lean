module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape.api
import TauCeti.GroupTheory.Perm.Fin
import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling.degree_invariant
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.reindex_perm

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Every ordering of the central slots is realized on the same complex
stable map, preserving the output and all ordered branch markings. -/
theorem bigJFixed_shape_permute (Y F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) {m s : ℕ} (G : MarkedMapObject Y.over.hom (𝟙 S) (m+1))
    (e : effectiveNumericalCurveClasses F.over.hom)
    (σ : Fin m → Fin s) (d : Fin s → effectiveNumericalCurveClasses Y.over.hom)
    (h : IsBigJFixedShape Y F i G ⟨s,e,σ,d⟩) (π : Equiv.Perm (Fin s)) :
    IsBigJFixedShape Y F i G ⟨s,e,π ∘ σ,d ∘ π.symm⟩ := by
  rw [IsBigJFixedShape_iff] at h ⊢
  obtain ⟨A,a,hs,⟨β,hβ,ht⟩,ha,hp,hm,hl,hr,Z,hdis,hcov,hZ⟩ := h
  let ρ := Equiv.Perm.snocFin (Fin.last s) π.symm
  let A' : MarkedMapObject F.over.hom (𝟙 S) (s+1) :=
    ⟨⟨A.of.obj.reindex ρ.toEmbedding,A.of.property⟩⟩
  refine ⟨A',a,isStableMap_reindex_perm _ ρ hs,⟨β,hβ,
    markedMapDescendedDegreeOpen_reindex_perm_eq_top F.structureMap (s+1)
      (Over.mk (𝟙 S)) A ρ β ht⟩,ha,hp,hm,?_,hr,Z ∘ π.symm,?_,?_,?_⟩
  · change A.of.obj.curve.marking (ρ (Fin.last s)) ≫ a = _
    rw [Equiv.Perm.snocFin_last]
    exact hl
  · exact fun u v huv => hdis _ _ (π.symm.injective.ne huv)
  · rw [show (⋃ u, (Z ∘ π.symm) u) = ⋃ u, Z u from π.symm.surjective.iUnion_comp Z]
    exact hcov
  · intro u
    have he : A'.of.obj.curve.marking u.castSucc ≫ a =
        A.of.obj.curve.marking (π.symm u).castSucc ≫ a := by
      change A.of.obj.curve.marking (ρ u.castSucc) ≫ a = _
      simp [ρ]
    have hu : (Finset.univ.filter fun j => (π ∘ σ) j = u) =
        Finset.univ.filter fun j => σ j = π.symm u := by
      ext j
      simp [Equiv.eq_symm_apply]
    dsimp only [Function.comp_apply] at *
    have old := hZ (π.symm u)
    rw [he]
    split_ifs at old ⊢ with h₁ h₂
    · refine ⟨old.1,old.2.trans ?_⟩
      have same (L K : Finset (Fin m)) (h : L = K) (a : Fin L.card) (b : Fin K.card)
          (heq : a.val = b.val) : L.orderEmbOfFin rfl a = K.orderEmbOfFin rfl b := by
        subst K
        rw [Fin.ext heq]
      exact congrArg (fun j : Fin m => G.of.obj.curve.marking j.castSucc)
        (same _ _ hu.symm _ _ rfl)
    · exact (h₂ ⟨by rw [← hu]; exact h₁.1,h₁.2⟩).elim
    · rename_i hpos
      exact (h₁ ⟨by rw [hu]; exact hpos.1,hpos.2⟩).elim
    · rw [hu]
      exact old

end HodgeAtoms
