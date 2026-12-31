module

public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.loop_matrices
public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.loop_algebra

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj Obj

universe u

namespace HodgeAtoms

/-- With a faithful matrix representation of loops, loops over affine test schemes are the ring
homomorphisms from a finite unramified algebra over the coordinate ring of the torus, and the
matrix of a loop is the value of one universal matrix. The points of the algebra on general test
schemes also give loops. -/
theorem exists_loopRing {K : Type u} [Field K] {T : Grp (Over (Spec (CommRingCat.of K)))}
    (X : FppfSliceStack (Spec (CommRingCat.of K)))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hSep : Stack.dmFiniteTypeProperStacks.IsSeparatedStack
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2))
    {A₀ I : Type u} [CommRing A₀] (b : Spec (CommRingCat.of A₀) ⟶ Spec (CommRingCat.of K))
    (Z : (Over (Spec (CommRingCat.of A₀)))ᵒᵖ ⥤ A.action.Grothendieck)
    (label : ∀ D : Over (Spec (CommRingCat.of A₀)), (D ⟶ (torusSpec A₀ I).X) →
      ((Z.obj (op D)).base ⟶ (Z.obj (op D)).base))
    (hbase : Z ⋙ Pseudofunctor.Grothendieck.forget A.action =
      (Over.map b).op ⋙ (yonedaGrp.obj T).singleObjSection.toFunctor)
    (hvert : ∀ D a, (label D a).base = 𝟙 _)
    (hnat : ∀ {D E : Over (Spec (CommRingCat.of A₀))} (f : E ⟶ D) (a : D ⟶ (torusSpec A₀ I).X),
      label D a ≫ (Z.map f.op).base = (Z.map f.op).base ≫ label E (f ≫ a))
    {n : ℕ} (ρ : LoopMatrices A Z n) :
    ∃ (C : Type u) (_ : CommRing C) (s : MonoidAlgebra A₀ (Multiplicative (I →₀ ℤ)) →+* C)
      (g : Matrix (Fin n) (Fin n) C), s.Finite ∧ s.FormallyUnramified ∧
      (∀ (R : Type u) [CommRing R] (φ ψ : C →+* R),
        φ.comp s = ψ.comp s → g.map φ = g.map ψ → φ = ψ) ∧
      ∃ Θ : ∀ (D : Over (Spec (CommRingCat.of A₀))) (a : D ⟶ (torusSpec A₀ I).X),
          {m : Z.obj (op D) ⟶ Z.obj (op D) // m.base = label D a} ≃
          {l : D.left ⟶ Spec (CommRingCat.of C) // l ≫ Spec.map (CommRingCat.ofHom s) = a.left},
        (∀ {D E : Over (Spec (CommRingCat.of A₀))} (f : E ⟶ D) (a : D ⟶ (torusSpec A₀ I).X)
          (a' : E ⟶ (torusSpec A₀ I).X) (_ : f ≫ a = a') m n,
          f.left ≫ (Θ D a m).val = (Θ E a' n).val ↔
            m.val ≫ Z.map f.op = Z.map f.op ≫ n.val) ∧
        ∀ (R : Type u) [CommRing R] (f : A₀ →+* R) (a) m (θ : C →+* R),
          (Θ (Over.mk (Spec.map (CommRingCat.ofHom f))) a m).val =
            Spec.map (CommRingCat.ofHom θ) → ρ.mat R f m.val = g.map θ := by
  obtain ⟨C, hC, s, hs, hu, Θ, hΘ⟩ :=
    exists_loopAlgebra X A hDM hSep b Z label hbase hvert hnat
  let c : A₀ →+* C := s.comp (algebraMap A₀ _)
  let D₀ : Over (Spec (CommRingCat.of A₀)) := Over.mk (Spec.map (CommRingCat.ofHom c))
  let a₀ : D₀ ⟶ (torusSpec A₀ I).X := torusPoint c s rfl
  let m₀ := (Θ D₀ a₀).symm ⟨𝟙 _, (Category.id_comp _).trans (torusPoint_left c s rfl).symm⟩
  let g := ρ.mat C c m₀.val
  have vert {D a} (m : {m : Z.obj (op D) ⟶ Z.obj (op D) // m.base = label D a}) :
      m.val.base.base = 𝟙 _ := by rw [m.property]; exact hvert D a
  have key (R : Type u) [CommRing R] (f : A₀ →+* R)
      (a : Over.mk (Spec.map (CommRingCat.ofHom f)) ⟶ (torusSpec A₀ I).X) m (θ : C →+* R)
      (hθ : (Θ (Over.mk (Spec.map (CommRingCat.ofHom f))) a m).val =
        Spec.map (CommRingCat.ofHom θ)) : ρ.mat R f m.val = g.map θ := by
    obtain ⟨χ, hχ, rfl⟩ := exists_torusPoint f a
    have h1 : θ.comp s = χ := by
      have h2 := (Θ _ _ m).property
      rw [hθ, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at h2
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective (h2.trans (torusPoint_left f χ hχ)))
    have hk : θ.comp c = f := by rw [← hχ, ← h1]; rfl
    refine ρ.nat C c R f θ hk m₀.val m.val (vert m₀) (vert m) ?_
    refine (hΘ (affineTestMap c f θ hk) a₀ _
      (affineTestMap_comp_torusPoint c f θ hk s rfl χ hχ h1) m₀ m).mp ?_
    rw [hθ]
    dsimp only [m₀]
    rw [Equiv.apply_symm_apply]
    exact (Category.comp_id _).trans (affineTestMap_left c f θ hk)
  refine ⟨C, hC, s, g, hs, hu, fun R _ φ ψ h1 h2 => ?_, Θ, hΘ, key⟩
  let f : A₀ →+* R := (φ.comp s).comp (algebraMap A₀ _)
  let D : Over (Spec (CommRingCat.of A₀)) := Over.mk (Spec.map (CommRingCat.ofHom f))
  let a : D ⟶ (torusSpec A₀ I).X := torusPoint f (φ.comp s) rfl
  have pt (θ : C →+* R) (hθ : θ.comp s = φ.comp s) :
      Spec.map (CommRingCat.ofHom θ) ≫ Spec.map (CommRingCat.ofHom s) = a.left := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hθ]
    exact (torusPoint_left f (φ.comp s) rfl).symm
  let m := (Θ D a).symm ⟨_, pt φ rfl⟩
  let m' := (Θ D a).symm ⟨_, pt ψ h1.symm⟩
  have hm : (Θ D a m).val = Spec.map (CommRingCat.ofHom φ) :=
    congrArg Subtype.val ((Θ D a).apply_symm_apply _)
  have hm' : (Θ D a m').val = Spec.map (CommRingCat.ofHom ψ) :=
    congrArg Subtype.val ((Θ D a).apply_symm_apply _)
  have he : m = m' := Subtype.ext (ρ.inj R f m.val m'.val (vert m)
    (m.property.trans m'.property.symm) ((key R f a m φ hm).trans (h2.trans
      (key R f a m' ψ hm').symm)))
  rw [he] at hm
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective (hm.symm.trans hm'))

end HodgeAtoms
