module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.scheme_gluing.restrict

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace HodgeAtoms

/-!
# Gluing modifications of a scheme from local pieces

Schemes `P i` over opens `V i` of `W`, separated and reduced, isomorphic to the base over a fixed
open `U` with dense preimage, have at most one morphism between them over the base. Hence pieces that
are isomorphic over `W` locally on `W` are isomorphic, and a family of pieces which are locally
isomorphic on overlaps glues to one scheme over `W`.
-/

/-- Two schemes over an open `V` of `W`, separated over `W` and reduced, isomorphic to the base over
`U` with dense preimages of `U`, are isomorphic over `W` as soon as they are so locally on `V`. -/
theorem exists_iso_of_locally_iso {W P Q : Scheme.{u}} {U : W.Opens} (V : W.Opens)
    (g : P ⟶ W) (h : Q ⟶ W) [IsSeparated g] [IsSeparated h] [IsReduced P] [IsReduced Q]
    (hgV : Set.range g ⊆ V) (hhV : Set.range h ⊆ V)
    (hgU : Mono (g ∣_ U)) (hhU : Mono (h ∣_ U))
    (hgd : Dense (g ⁻¹ᵁ U : Set P)) (hhd : Dense (h ⁻¹ᵁ U : Set Q))
    (hloc : ∀ x ∈ V, ∃ O : W.Opens, x ∈ O ∧
      ∃ e : (g ⁻¹ᵁ O).toScheme ≅ (h ⁻¹ᵁ O).toScheme, e.hom ≫ (h ∣_ O) = g ∣_ O) :
    ∃ e : P ≅ Q, e.hom ≫ h = g := by
  classical
  choose O hOmem e he using fun x : {x : W // x ∈ V} => hloc x.1 x.2
  have he_inv : ∀ x : {x : W // x ∈ V}, (e x).inv ≫ (g ∣_ O x) = h ∣_ O x := by
    intro x
    rw [← he x, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hφ : ∀ x : {x : W // x ∈ V},
      ((e x).hom ≫ (h ⁻¹ᵁ O x).ι) ≫ h = (g ⁻¹ᵁ O x).ι ≫ g := by
    intro x
    rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, he x, morphismRestrict_ι]
  have hψ : ∀ x : {x : W // x ∈ V},
      ((e x).inv ≫ (g ⁻¹ᵁ O x).ι) ≫ g = (h ⁻¹ᵁ O x).ι ≫ h := by
    intro x
    rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, he_inv x, morphismRestrict_ι]
  let 𝒰P : P.OpenCover :=
    { I₀ := {x : W // x ∈ V}
      X := fun x => (g ⁻¹ᵁ O x).toScheme
      f := fun x => (g ⁻¹ᵁ O x).ι
      mem₀ := by
        rw [AlgebraicGeometry.Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun p => ?_, fun x => inferInstance⟩
        exact ⟨⟨g p, hgV ⟨p, rfl⟩⟩, ⟨⟨p, hOmem _⟩, rfl⟩⟩ }
  let 𝒰Q : Q.OpenCover :=
    { I₀ := {x : W // x ∈ V}
      X := fun x => (h ⁻¹ᵁ O x).toScheme
      f := fun x => (h ⁻¹ᵁ O x).ι
      mem₀ := by
        rw [AlgebraicGeometry.Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun q => ?_, fun x => inferInstance⟩
        exact ⟨⟨h q, hhV ⟨q, rfl⟩⟩, ⟨⟨q, hOmem _⟩, rfl⟩⟩ }
  have hfP : ∀ x y : {x : W // x ∈ V},
      pullback.fst (g ⁻¹ᵁ O x).ι (g ⁻¹ᵁ O y).ι ≫ ((e x).hom ≫ (h ⁻¹ᵁ O x).ι) =
        pullback.snd (g ⁻¹ᵁ O x).ι (g ⁻¹ᵁ O y).ι ≫ ((e y).hom ≫ (h ⁻¹ᵁ O y).ι) := by
    intro x y
    haveI : IsReduced (pullback (g ⁻¹ᵁ O x).ι (g ⁻¹ᵁ O y).ι) :=
      isReduced_of_isOpenImmersion
        (pullback.fst (g ⁻¹ᵁ O x).ι (g ⁻¹ᵁ O y).ι ≫ (g ⁻¹ᵁ O x).ι)
    apply hom_ext_over h hhU
    · simp only [Category.assoc, hφ, pullback.condition_assoc]
    · have hm : (pullback.fst (g ⁻¹ᵁ O x).ι (g ⁻¹ᵁ O y).ι ≫
            ((e x).hom ≫ (h ⁻¹ᵁ O x).ι)) ≫ h =
          (pullback.fst (g ⁻¹ᵁ O x).ι (g ⁻¹ᵁ O y).ι ≫ (g ⁻¹ᵁ O x).ι) ≫ g := by
        simp only [Category.assoc, hφ]
      have hset : ((((pullback.fst (g ⁻¹ᵁ O x).ι (g ⁻¹ᵁ O y).ι ≫ (g ⁻¹ᵁ O x).ι) ≫ g)
            ⁻¹ᵁ U : (pullback (g ⁻¹ᵁ O x).ι (g ⁻¹ᵁ O y).ι).Opens) : Set _) =
          ⇑(pullback.fst (g ⁻¹ᵁ O x).ι (g ⁻¹ᵁ O y).ι ≫ (g ⁻¹ᵁ O x).ι) ⁻¹'
            ((g ⁻¹ᵁ U : P.Opens) : Set P) := by
        ext t
        simp only [Scheme.Hom.coe_preimage, Set.mem_preimage, Scheme.Hom.comp_apply]
      rw [hm, hset]
      exact hgd.preimage
        (pullback.fst (g ⁻¹ᵁ O x).ι (g ⁻¹ᵁ O y).ι ≫ (g ⁻¹ᵁ O x).ι).isOpenEmbedding.isOpenMap
  have hfQ : ∀ x y : {x : W // x ∈ V},
      pullback.fst (h ⁻¹ᵁ O x).ι (h ⁻¹ᵁ O y).ι ≫ ((e x).inv ≫ (g ⁻¹ᵁ O x).ι) =
        pullback.snd (h ⁻¹ᵁ O x).ι (h ⁻¹ᵁ O y).ι ≫ ((e y).inv ≫ (g ⁻¹ᵁ O y).ι) := by
    intro x y
    haveI : IsReduced (pullback (h ⁻¹ᵁ O x).ι (h ⁻¹ᵁ O y).ι) :=
      isReduced_of_isOpenImmersion
        (pullback.fst (h ⁻¹ᵁ O x).ι (h ⁻¹ᵁ O y).ι ≫ (h ⁻¹ᵁ O x).ι)
    apply hom_ext_over g hgU
    · simp only [Category.assoc, hψ, pullback.condition_assoc]
    · have hm : (pullback.fst (h ⁻¹ᵁ O x).ι (h ⁻¹ᵁ O y).ι ≫
            ((e x).inv ≫ (g ⁻¹ᵁ O x).ι)) ≫ g =
          (pullback.fst (h ⁻¹ᵁ O x).ι (h ⁻¹ᵁ O y).ι ≫ (h ⁻¹ᵁ O x).ι) ≫ h := by
        simp only [Category.assoc, hψ]
      have hset : ((((pullback.fst (h ⁻¹ᵁ O x).ι (h ⁻¹ᵁ O y).ι ≫ (h ⁻¹ᵁ O x).ι) ≫ h)
            ⁻¹ᵁ U : (pullback (h ⁻¹ᵁ O x).ι (h ⁻¹ᵁ O y).ι).Opens) : Set _) =
          ⇑(pullback.fst (h ⁻¹ᵁ O x).ι (h ⁻¹ᵁ O y).ι ≫ (h ⁻¹ᵁ O x).ι) ⁻¹'
            ((h ⁻¹ᵁ U : Q.Opens) : Set Q) := by
        ext t
        simp only [Scheme.Hom.coe_preimage, Set.mem_preimage, Scheme.Hom.comp_apply]
      rw [hm, hset]
      exact hhd.preimage
        (pullback.fst (h ⁻¹ᵁ O x).ι (h ⁻¹ᵁ O y).ι ≫ (h ⁻¹ᵁ O x).ι).isOpenEmbedding.isOpenMap
  have h𝒰Pf : ∀ x : {x : W // x ∈ V}, 𝒰P.f x = (g ⁻¹ᵁ O x).ι := fun x => rfl
  have h𝒰Qf : ∀ x : {x : W // x ∈ V}, 𝒰Q.f x = (h ⁻¹ᵁ O x).ι := fun x => rfl
  refine ⟨⟨𝒰P.glueMorphisms (fun x => (e x).hom ≫ (h ⁻¹ᵁ O x).ι) hfP,
    𝒰Q.glueMorphisms (fun x => (e x).inv ≫ (g ⁻¹ᵁ O x).ι) hfQ, ?_, ?_⟩, ?_⟩
  · apply 𝒰P.hom_ext
    intro x
    rw [← Category.assoc, 𝒰P.ι_glueMorphisms, Category.assoc]
    simp only [← h𝒰Qf]
    rw [𝒰Q.ι_glueMorphisms, ← Category.assoc, Iso.hom_inv_id, Category.id_comp,
      Category.comp_id]
  · apply 𝒰Q.hom_ext
    intro x
    rw [← Category.assoc, 𝒰Q.ι_glueMorphisms, Category.assoc]
    simp only [← h𝒰Pf]
    rw [𝒰P.ι_glueMorphisms, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
      Category.comp_id]
  · apply 𝒰P.hom_ext
    intro x
    rw [← Category.assoc, 𝒰P.ι_glueMorphisms]
    exact hφ x

end HodgeAtoms
