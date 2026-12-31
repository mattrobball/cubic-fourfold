module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_baseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_test

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti NodeAlgebra
open scoped AlgebraicGeometry
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- At an affine test with a section lifting to the origin of the smoothing
chart, there is a common pointed affine étale neighbourhood of the pulled
curve and the split node, respecting both coordinates. -/
theorem bigJFixed_smoothing_test {A R : Type} [CommRing A] [CommRing R]
    (t : A) (φ : A →+* R) (ht : φ t = 0)
    {C S T D : Scheme.{0}} [IsAffine T] (p : C ⟶ S)
    (b : Spec (.of A) ⟶ S) [Etale b] (g : T ⟶ C) [Etale g]
    (ψ : T ⟶ Spec (.of (NodeAlgebra A t))) [Etale ψ]
    (h : g ≫ p = (ψ ≫ Spec.algebraMap A (NodeAlgebra A t)) ≫ b)
    (d : D ⟶ C) (s : D ⟶ Spec (.of R)) (δ : Spec (.of R) ⟶ D)
    (hd : IsPullback d s p (Spec.map (CommRingCat.ofHom φ) ≫ b)) (hδ : δ ≫ s = 𝟙 _)
    (w : Spec (.of R) ⟶ T) (hw : w ≫ g = δ ≫ d) :
    let n := Spec.map (CommRingCat.ofHom (NodeAlgebra.mapRingHom φ ht))
    let o := Spec.map (CommRingCat.ofHom (NodeAlgebra.lift (0 : R) (0 : R) 0 (by simp)).toRingHom)
    w ≫ ψ = o ≫ n →
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (k : Spec (.of B) ⟶ D)
      (σ : B →ₐ[R] R) (x y : B) (hxy : x*y = 0) (u : Spec (.of B) ⟶ T),
      let j := Spec.map (CommRingCat.ofHom (NodeAlgebra.lift (0 : R) x y
        (by rw [hxy,map_zero])).toRingHom)
      let a := Spec.map (CommRingCat.ofHom σ.toRingHom)
      Etale k ∧ k ≫ s = Spec.algebraMap R B ∧ a ≫ k = δ ∧
      σ x = 0 ∧ σ y = 0 ∧ Etale j ∧ a ≫ u = w ∧ u ≫ g = k ≫ d ∧
      IsPullback u j ψ n := by
  intro n o ho
  let q := ψ ≫ Spec.algebraMap A (NodeAlgebra A t)
  let r := Spec.map (CommRingCat.ofHom φ)
  let U := pullback q r
  let B := Γ(U,⊤)
  let u := U.isoSpec.inv ≫ pullback.fst q r
  obtain ⟨v,hv⟩ := Spec.map_surjective (U.isoSpec.inv ≫ pullback.snd q r)
  let := v.hom.toAlgebra
  have hu : IsPullback u (Spec.algebraMap R B) q r := by
    change IsPullback u (Spec.map v) q r
    rw [hv]
    exact (IsPullback.of_hasPullback q r).of_iso U.isoSpec (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (by simp [u]) (by simp) (by simp) (by simp)
  obtain ⟨k,hk,hkd,hks⟩ := bigJFixed_etale_test p b g q h r d s hd u _ hu
  have hn := (bigJFixed_smoothing_baseChange φ ht).flip
  have hj := hu.of_bot' hn
  have he := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale) hj
    (inferInstance : Etale ψ)
  have hou : o ≫ Spec.algebraMap R (NodeAlgebra R 0) = 𝟙 _ := by
    unfold o Spec.algebraMap
    rw [← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    ext z
    exact (NodeAlgebra.lift (0 : R) (0 : R) 0 (by simp)).commutes z
  have ha : w ≫ q = 𝟙 _ ≫ r := by
    unfold q
    rw [← Category.assoc, ho, Category.assoc, hn.w, ← Category.assoc, hou]
  let a := hu.lift w (𝟙 _) ha
  have hau : a ≫ u = w := hu.lift_fst _ _ _
  have hav : a ≫ Spec.algebraMap R B = 𝟙 _ := hu.lift_snd _ _ _
  obtain ⟨σ,x,y,hxy,hσ,hx,hy,ej⟩ := bigJFixed_node_test _ a (hn.lift_snd (u ≫ ψ) _ (by rw [Category.assoc]; exact hu.w)) hav
    (hn.hom_ext (by rw [Category.assoc, hn.lift_fst, ← Category.assoc, hau, ho])
      (by rw [Category.assoc, hn.lift_snd, hav, hou]))
  refine ⟨B,_,_,k,σ,x,y,hxy,u,?_⟩
  dsimp only
  rw [hσ, ej]
  refine ⟨hk,hks,hd.hom_ext ?_ ?_,hx,hy,he,hau,hkd.symm,hj⟩
  · rw [Category.assoc,hkd,← Category.assoc,hau,hw]
  · rw [Category.assoc,hks,hav,hδ]

end HodgeAtoms
